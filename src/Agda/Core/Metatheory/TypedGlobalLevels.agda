{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; from-context)
open import Agda.Core.Metatheory.CoreSubjectReduction using (CtxSubst; ctxSubst-apply)
import Agda.Core.Metatheory.OpenLevelRecovery as R
import Agda.Core.Metatheory.ComputedLevelType as C
open import Agda.Core.Rules.WellFormed using (WfDef; MkWfFunDef; MkWfAxiomDef)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.LevelTermination using
  (Kind; Local; Program; Ground; LocalTerm; Lookup; arrow; here; there; nil; push; lvl; base; up; maximum; global; constant; ref; ann; var; lam; app; let-in)
open import Agda.Core.Metatheory.LevelCalls using (Refs; Calls; module Extract)
open import Agda.Core.Metatheory.CallAccessibility using (Access; enter; Link; accessible)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-weaken-gen; substTerm-id)
import Agda.Core.Metatheory.LevelTreeSearch as Search
open import Agda.Core.Metatheory.ReductionReplay using (Connected; prefix)
open import Agda.Core.Metatheory.ResumedConversion using (next; done)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (agree; context; shape; module Recognize)
open import Agda.Core.Metatheory.TypedOpenLevels using (Levels; identity-env; Application; module From; module In)
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.GlobalLevels as G
import Agda.Core.Metatheory.ProductionCorrectness as PC

module Agda.Core.Metatheory.TypedGlobalLevels (raw : RawSignature) where

open SC.Scoped raw
private
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 Names = Globals ig

module Check {{@0 sig : Signature}} where
  private variable
    @0 α : Scope Name
    @0 Γ : Context α
    @0 u v : Term α

  -- A single delta step reads a closed body back in the caller's scope.
  opaque
    unfolding ScopeThings
    @0 delta : ∀ {f b} → getDefinition sig f ≡ FunctionDef b →
      Connected Γ (TDef f) (substTerm SNil b)
    delta {Γ = Γ} {f} {b} eq =
      transport (Connected Γ (TDef f))
        (substTerm-weaken-gen {p = subEmpty} {σ = idSubst (singScope Γ)} {τ = SNil}
          (λ where _ (_ ⟨ () ⟩)) b)
        (prefix {t = makeState (weakenTerm subEmpty b)}
          (next (cong (stepDefBody EnvNil []) (cong defBody eq)) done))

  -- A substitution is checked once at the simple shapes used by the
  -- interpretation. Its images need not come with evaluation proofs.
  data Images (Δ : Context α) : ∀ {@0 β} → Local β → (β ⇒ α) → Set where
    empty : Images Δ nil SNil
    keep : Images Δ (context Δ) (idSubst (singScope Δ))
    bind-image : ∀ {@0 β x} {L : Local β} {σ u a} → Images Δ L σ → Δ ⊢ u ∶ a →
      Images Δ (push {x = x} L (shape a)) (σ ▹ x ↦ u)

  -- Turn pointwise partial evidence into one environment. The recursive
  -- call changes the name embedding, leaving the target scope untouched.
  private
    record AllSlots {@0 β : Scope Name} (L : Local β) (P : NameIn β → Kind → Set) : Set where
      constructor all-slots
      field @0 at-slot : ∀ {i A} → Lookup L i A → P i A

    @0 gather : ∀ {@0 β} (L : Local β) (P : NameIn β → Kind → Set) →
      (∀ i A → Maybe (P i A)) → Maybe (AllSlots L P)
    gather nil P get = Just (all-slots (λ ()))
    gather (push {x = x} L A) P get = do
      top ← get (⟨ x ⟩ inHere) A
      all-slots rest ← gather L (λ i → P (older i)) (λ i → get (older i))
      Just (all-slots λ where
        here → top
        (there j) → rest j)
      where
      @0 older : NameIn _ → NameIn _
      older i = ⟨ proj₁ i ⟩ inThere {y = x} (proj₂ i)

  module At (@0 Δ : Context α) where
    private
      @0 Value : NameIn defScope → Set
      Value f = In.Red Δ lvl (TDef f)
      module @0 Run = In.Interpret Δ Value (λ _ h → h)
      module @0 Parse = Recognize (λ _ → ⊤) (λ _ → Just tt)

    -- Only demand a graph edge at a computational occurrence. Annotations
    -- are traversed at their term, never at their type.
    module Decorate (P : NameIn defScope → Set)
      (@0 resolve : ∀ f → P f → Maybe (Value f)) where
      @0 visit : ∀ {@0 β} {L : Local β} {t A} →
        LocalTerm (λ _ → ⊤) L t A → Refs P t → Maybe (LocalTerm Value L t A)
      visit base _ = Just base
      visit (up p) h = up <$> visit p h
      visit (maximum p q) (h , k) = maximum <$> visit p h <*> visit q k
      visit (global {f = f} (constant _)) h = (λ v → ref v) <$> resolve f h
      visit (ann p) h = ann <$> visit p h
      visit (var j) _ = Just (var j)
      visit (lam p) h = lam <$> visit p h
      visit (app p q) (h , k) = app <$> visit p h <*> visit q k
      visit (let-in p q) (h , k) = let-in <$> visit p h <*> visit q k

    module Graph (g : List CallEdge)
      (@0 defs : ∀ f → WfDef f)
      (@0 coverage : ∀ f → DefCallsCovered g f) where

      -- A positive-arity function is outside the level-constant fragment.
      -- In particular we cannot assume that every call witnesses a Link.
      @0 follow : ∀ {x} → (∀ f → Link g x (nameInNat f) → Maybe (Value f)) →
        ∀ f → Calls g x f → Maybe (Value f)
      follow go f edge with coverage f
      ... | DCCAxiom _ _ = Nothing
      ... | DCCFun _ b eq _ with funArity b in ar
      ...   | Zero = go f (edge b eq ar)
      ...   | Suc _ = Nothing

      @0 run-body : ∀ f → (∀ h → Calls g (nameInNat f) h → Maybe (Value h)) →
        WfDef f → DefCallsCovered g f → Maybe (Value f)
      run-body f go (MkWfAxiomDef _ _ _) _ = Nothing
      run-body f go (MkWfFunDef _ _ _ _ _) (DCCAxiom _ _) = Nothing
      run-body f go (MkWfFunDef _ b eq _ d) (DCCFun _ c e calls) with trans (sym eq) e
      ... | refl = do
        p ← Parse.derive d >>= Parse.move lvl
        r ← Decorate.visit (Calls g (nameInNat f)) go p (Extract.peel g (nameInNat f) calls)
        Just (In.expand Δ {A = lvl} (delta eq) (Run.fundamental {ρ = SNil} r (λ ())))

      @0 unfold : ∀ f → Access (Link g) (nameInNat f) → Maybe (Value f)
      unfold f (enter rec) =
        run-body f (follow (λ h edge → unfold h (rec _ edge))) (defs f) (coverage f)

    @0 resolve : WfFullSignature sig → ∀ f → Maybe (Value f)
    resolve wf@(MkWfFullSignature _ _ _ _ _ _ (MkWfTermination g tab cl tr)) f =
      Graph.unfold g (PC.WithRawSig.wfFullSig-defs raw wf) (G.lookup-calls raw tab)
        f (accessible cl tr (nameInNat f))

    @0 interpret : ∀ {t a} → WfFullSignature sig → Levels Δ →
      Δ ⊢ t ∶ a → Maybe (In.Red Δ (shape a) t)
    interpret wf h d = do
      p ← Recognize.derive Value (resolve wf) d
      Just (From.run Δ Value (λ _ v → v) h p)

    @0 evaluate : ∀ {t} → WfFullSignature sig → Levels Δ →
      Δ ⊢ t ∶ levelType → Maybe (In.Red Δ lvl t)
    evaluate = interpret

    record Ready {@0 β : Scope Name} (L : Local β) (σ : β ⇒ α) : Set where
      constructor ready
      field @0 images : In.Env Δ L σ

    @0 environment : ∀ {@0 β} {L : Local β} {σ} → WfFullSignature sig → Levels Δ →
      Images Δ L σ → Maybe (Ready L σ)
    environment wf h empty = Just (ready (λ ()))
    environment wf h keep = Just (ready (identity-env {Γ = Δ} h))
    environment wf h (bind-image {σ = σ} {u} {a} rest d) = do
      ready ρ ← environment wf h rest
      r ← interpret wf h d
      Just (ready (In.extend Δ {ρ = σ} {A = shape a} {f = u} ρ r))

    -- The total route uses the existing context certificate. The mixed
    -- route probes the type of each free variable only when it is needed.
    @0 Target : Set
    Target = Either (Levels Δ) Fuel

    @0 atom : (fuel : Fuel) (i : NameIn α) (A : Kind) → Maybe (In.Red Δ A (TVar i))
    atom fuel i (arrow _ _) = Nothing
    atom fuel i lvl = do
      _ ← C.inspect (sing sig) fuel Δ (lookupVar Δ i)
      Search.search Δ fuel fuel (TVar i)

    -- Share target lookup across constant-only and higher-order globals.
    module Execute (P : NameIn defScope → Kind → Set)
      (@0 supply : ∀ f K → P f K → In.Red Δ K (TDef f)) where
      private module @0 Eval = In.Indexed Δ P supply

      @0 run : ∀ {t A} → Target → Program P (context Δ) t A → Maybe (In.Red Δ A t)
      run {t} {A} (Left h) p = Just (transport (In.Red Δ A) (substTerm-id (singScope Δ) t)
        (Eval.fundamental {ρ = idSubst (singScope Δ)} p (identity-env {Γ = Δ} h)))
      run {t} {A} (Right fuel) p = do
        v ← Eval.attempt {ρ = idSubst (singScope Δ)} obtain p
        Just (transport (In.Red Δ A) (substTerm-id (singScope Δ) t) v)
        where
        @0 obtain : ∀ {i K} → Lookup (context Δ) i K →
          Maybe (In.Red Δ K (substTerm (idSubst (singScope Δ)) (TVar i)))
        obtain {i} {K} _ =
          transport (In.Red Δ K) (sym (substTerm-id (singScope Δ) (TVar i))) <$> atom fuel i K

    @0 run-in : ∀ {t A} → Target → LocalTerm Value (context Δ) t A → Maybe (In.Red Δ A t)
    run-in = Execute.run (Ground Value) (λ where _ _ (constant v) → v)

    @0 image-in : ∀ {@0 β} {Γ : Context β} {σ} →
      WfFullSignature sig → Target → CtxSubst σ Γ Δ → (i : NameIn β) (A : Kind) →
      Maybe (In.Red Δ A (lookupSubst σ (proj₁ i) (proj₂ i)))
    image-in {Γ = Γ} {σ} wf target cs i A = do
      refl ← agree (shape (substType σ (lookupVar Γ i))) A
      p ← Recognize.derive Value (resolve wf) (ctxSubst-apply cs (proj₂ i))
      run-in target p

    @0 check-image : ∀ {@0 β} {Γ : Context β} {σ} →
      WfFullSignature sig → Levels Δ → CtxSubst σ Γ Δ → (i : NameIn β) (A : Kind) →
      Maybe (In.Red Δ A (lookupSubst σ (proj₁ i) (proj₂ i)))
    check-image wf h = image-in wf (Left h)

    @0 from-typing : ∀ {@0 β} {Γ : Context β} {σ} →
      WfFullSignature sig → Levels Δ → CtxSubst σ Γ Δ → Maybe (Ready (context Γ) σ)
    from-typing {Γ = Γ} {σ} wf h cs = do
      all-slots env ← gather (context Γ)
        (λ i A → In.Red Δ A (lookupSubst σ (proj₁ i) (proj₂ i))) (check-image wf h cs)
      Just (ready env)

    -- A computed result type may have a different syntactic head.
    -- Check the program shape separately from the type's reduction.
    @0 ground : ∀ {@0 β} {Γ : Context β} {t a} → WfFullSignature sig →
      Γ ⊢ t ∶ a → Maybe (LocalTerm Value (context Γ) t lvl)
    ground wf d = Recognize.derive Value (resolve wf) d >>= Recognize.move Value (resolve wf) lvl

    @0 substituted : ∀ {@0 β} {Γ : Context β} {σ f u a} → WfFullSignature sig →
      In.Env Δ (context Γ) σ → Γ ⊢ TApp f u ∶ a →
      Maybe (Application Δ (substTerm σ f) (substTerm σ u))
    substituted {σ = σ} wf env d = do
      p ← ground wf d
      Just (From.substituted Δ Value (λ _ v → v) {σ = σ} env p)

    -- A variable bound inside the source program is discharged by
    -- Interpret.run. Only free computational occurrences reach check-image.
    @0 used-in : ∀ {@0 β} {Γ : Context β} {σ f u a} → WfFullSignature sig →
      Target → CtxSubst σ Γ Δ → Γ ⊢ TApp f u ∶ a →
      Maybe (Application Δ (substTerm σ f) (substTerm σ u))
    used-in {Γ = Γ} {σ} wf target cs d = do
      app p q ← ground wf d
      head-run , k ← Run.attempt {ρ = σ} obtain p
      r ← Run.attempt {ρ = σ} obtain q
      Just (head-run , k r)
      where
      @0 obtain : ∀ {i A} → Lookup (context Γ) i A →
        Maybe (In.Red Δ A (lookupSubst σ (proj₁ i) (proj₂ i)))
      obtain {i} {A} _ = image-in wf target cs i A

    @0 used : ∀ {@0 β} {Γ : Context β} {σ f u a} → WfFullSignature sig →
      Levels Δ → CtxSubst σ Γ Δ → Γ ⊢ TApp f u ∶ a →
      Maybe (Application Δ (substTerm σ f) (substTerm σ u))
    used wf h = used-in wf (Left h)

    @0 application : ∀ {f t a} → WfFullSignature sig → Levels Δ →
      Δ ⊢ TApp f t ∶ a → Maybe (Application Δ f t)
    application wf h d = do
      p ← ground wf d
      Just (From.call Δ Value (λ _ v → v) h p)

    @0 tree : ∀ {t a} → WfFullSignature sig → Levels Δ →
      Δ ⊢ t ∶ a → Maybe (In.Red Δ lvl t)
    tree wf h d = From.run Δ Value (λ _ v → v) h <$> ground wf d

  @0 classify-in : ∀ {a} (rs : Singleton sig) → Fuel → WfFullSignature sig → At.Target Γ →
    Γ ⊢ u ∶ a → Γ ⊢ v ∶ a →
    Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a))
      (Γ ⊢ u ≅ v ∶ a → ⊥))
  classify-in {Γ = Γ} {a = a} rs fuel wf target d e = do
    exposed ← C.inspect rs fuel Γ a
    p ← At.ground Γ wf d
    q ← At.ground Γ wf e
    _ , l ← At.run-in Γ target p
    _ , r ← At.run-in Γ target q
    Just (C.compare-at rs exposed l r)

  @0 classify-computed : ∀ {a} (rs : Singleton sig) → Fuel → WfFullSignature sig → Levels Γ →
    Γ ⊢ u ∶ a → Γ ⊢ v ∶ a →
    Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a))
      (Γ ⊢ u ≅ v ∶ a → ⊥))
  classify-computed rs fuel wf h = classify-in rs fuel wf (Left h)

  @0 classify-mixed : ∀ {a} (rs : Singleton sig) → Fuel → WfFullSignature sig →
    Γ ⊢ u ∶ a → Γ ⊢ v ∶ a →
    Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a))
      (Γ ⊢ u ≅ v ∶ a → ⊥))
  classify-mixed rs fuel wf = classify-in rs fuel wf (Right fuel)

  @0 classify : (rs : Singleton sig) → WfFullSignature sig → Levels Γ →
    Γ ⊢ u ∶ levelType → Γ ⊢ v ∶ levelType →
    Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v levelType))
      (Γ ⊢ u ≅ v ∶ levelType → ⊥))
  classify {Γ = Γ} rs wf h d e = do
    _ , a ← At.evaluate Γ wf h d
    _ , b ← At.evaluate Γ wf h e
    Just (T.decide rs a b)

  -- Use the same graph traversal for endpoints of a substituted neutral
  -- comparison. Unsupported images remain distinct from refutations.
  module Recovery {@0 β γ : Scope Name} {@0 σ : β ⇒ γ} {@0 Γ Δ}
    (@0 eq : Equations σ Γ Δ) where
    @0 recover : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
      substType σ a ≡ levelType → WfFullSignature sig → Levels Δ →
      Δ ⊢ substTerm σ (TApp f x) ∶ levelType →
      Δ ⊢ substTerm σ (TApp g y) ∶ levelType → Maybe (R.At.Outcome eq rs n)
    recover rs n same wf h d e = do
      l ← At.application Δ wf h d
      r ← At.application Δ wf h e
      Just (R.At.recover eq rs n same l r)

    @0 under-at : ∀ {f g x y a b} (rs : Singleton sig)
      (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) → C.LevelAt Δ (substType σ a) →
      WfFullSignature sig → Maybe (At.Ready Δ (context Γ) σ) →
      Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b → Maybe (R.At.Outcome eq rs n)
    under-at rs n exposed wf input d e = do
      At.ready ρ ← input
      l ← At.substituted Δ {σ = σ} wf ρ d
      r ← At.substituted Δ {σ = σ} wf ρ e
      Just (R.At.computed eq rs n exposed l r)

    @0 under : ∀ {f g x y} (rs : Singleton sig)
      (n : Γ ⊢ TApp f x ~ TApp g y ∶ levelType) →
      WfFullSignature sig → Maybe (At.Ready Δ (context Γ) σ) →
      Γ ⊢ TApp f x ∶ levelType → Γ ⊢ TApp g y ∶ levelType → Maybe (R.At.Outcome eq rs n)
    under rs n = under-at rs n C.exact

    @0 from-source : ∀ {f g x y} (rs : Singleton sig)
      (n : Γ ⊢ TApp f x ~ TApp g y ∶ levelType) →
      WfFullSignature sig → Levels Δ → Images Δ (context Γ) σ →
      Γ ⊢ TApp f x ∶ levelType → Γ ⊢ TApp g y ∶ levelType → Maybe (R.At.Outcome eq rs n)
    from-source rs n wf h images = under rs n wf (At.environment Δ wf h images)

  @0 recover-in : ∀ {@0 β γ} {σ : β ⇒ γ} {Γ Δ f g x y a b}
    (cs : CtxSubst σ Γ Δ) (rs : Singleton sig)
    (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    C.LevelAt Δ (substType σ a) → WfFullSignature sig → At.Target Δ →
    Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b →
    Maybe (R.At.Outcome (equations (from-context cs)) rs n)
  recover-in {Δ = Δ} cs rs n h wf levels d e = do
    l ← At.used-in Δ wf levels cs d
    r ← At.used-in Δ wf levels cs e
    Just (R.At.computed (equations (from-context cs)) rs n h l r)

  @0 recover-at : ∀ {@0 β γ} {σ : β ⇒ γ} {Γ Δ f g x y a b}
    (cs : CtxSubst σ Γ Δ) (rs : Singleton sig)
    (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    C.LevelAt Δ (substType σ a) → WfFullSignature sig → Levels Δ →
    Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b →
    Maybe (R.At.Outcome (equations (from-context cs)) rs n)
  recover-at cs rs n h wf levels = recover-in cs rs n h wf (Left levels)

  @0 recover-typed : ∀ {@0 β γ} {σ : β ⇒ γ} {Γ Δ f g x y}
    (cs : CtxSubst σ Γ Δ) (rs : Singleton sig)
    (n : Γ ⊢ TApp f x ~ TApp g y ∶ levelType) →
    WfFullSignature sig → Levels Δ →
    Γ ⊢ TApp f x ∶ levelType → Γ ⊢ TApp g y ∶ levelType →
    Maybe (R.At.Outcome (equations (from-context cs)) rs n)
  recover-typed cs rs n = recover-at cs rs n C.exact

  @0 recover-computed : ∀ {@0 β γ} {σ : β ⇒ γ} {Γ Δ f g x y a b}
    (cs : CtxSubst σ Γ Δ) (rs : Singleton sig)
    (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    Fuel → WfFullSignature sig → Levels Δ →
    Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b →
    Maybe (R.At.Outcome (equations (from-context cs)) rs n)
  recover-computed {σ = σ} {Δ = Δ} {a = a} cs rs n fuel wf h d e = do
    exposed ← C.inspect rs fuel Δ (substType σ a)
    recover-at cs rs n exposed wf h d e

  @0 recover-mixed : ∀ {@0 β γ} {σ : β ⇒ γ} {Γ Δ f g x y a b}
    (cs : CtxSubst σ Γ Δ) (rs : Singleton sig)
    (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    Fuel → WfFullSignature sig →
    Γ ⊢ TApp f x ∶ a → Γ ⊢ TApp g y ∶ b →
    Maybe (R.At.Outcome (equations (from-context cs)) rs n)
  recover-mixed {σ = σ} {Δ = Δ} {a = a} cs rs n fuel wf d e = do
    exposed ← C.inspect rs fuel Δ (substType σ a)
    recover-in cs rs n exposed wf (Right fuel) d e
