{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; enter)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (z≤n)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDefSome; EvCDefNone)
open import Agda.Core.Metatheory.SpineReplay using (apps; beta; under; Same; both; original)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.FiniteCases as FC
import Agda.Core.Metatheory.FamilyShapes as Shapes
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.SpineReplay using (annotation; local-let; open-case)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)

import Agda.Core.Metatheory.UnaryTermination as U

module Agda.Core.Metatheory.MixedTermination (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  one : Index
  one = Suc Zero


open module Shared = U rs public using (Listed; first; later; find)

module Group {{@0 sig : Signature}} (fs : List (NameIn defScope)) where
  module D = Shapes {{ig}} {{sig}}
  private variable
    @0 α : Scope Name
    @0 β : RScope Name

  @0 arity : NameIn defScope → Index
  arity f with getBody sig f
  ... | Just b = funArity b
  ... | Nothing = Zero

  -- Saturation is exact, including at the public entry point.
  data Inputs (f : NameIn defScope) : Index → Index → List (Term mempty) → Set where
    nil : ∀ {i} → Inputs f i Zero []
    cons : ∀ {i k t ts} → D.Value (D.slot f i) t → Inputs f (Suc i) k ts → Inputs f i (Suc k) (t ∷ ts)

  @0 read : ∀ {f j k ts} → Inputs f j k ts → Index → Nat
  read nil _ = zero
  read (cons a _) Zero = fst a
  read (cons _ as) (Suc j) = read as j

  @0 vector : ∀ {f j k ts} → Inputs f j k ts → Index → Nat
  vector as Zero = zero
  vector as (Suc j) = read as j

  module @0 R = ST.Run rs {{sig}} natural {NameIn defScope × (Index → Nat)}
    (λ s → nameInNat (fst s)) snd

  -- After i binders the remaining arguments start at column 1 + i.
  @0 Aligned : ∀ {f j k ts} → (Index → Nat) → Index → Inputs f j k ts → Set
  Aligned v i as = ∀ j → H.P.A.atColumn v (Suc i) j ≡ read as j

  @0 column : ∀ v j → H.P.A.atColumn v one j ≡ v (Suc j)
  column v Zero = refl
  column v (Suc j) = trans (shift v one j) (column (λ k → v (Suc k)) j)
    where
      shift : ∀ w i j → H.P.A.atColumn w (Suc i) j ≡ H.P.A.atColumn (λ k → w (Suc k)) i j
      shift w i Zero = refl
      shift w i (Suc j) = shift w (Suc i) j


  data Args {@0 α : Scope Name} (δ : D.Env α) (h : NameIn defScope) : Index → Index → List (Term α) → Set where
    end : ∀ {i} → Args δ h i Zero []
    next : ∀ {i k e es} → D.Expr δ (D.slot h i) e → Args δ h (Suc i) k es →
      Args δ h i (Suc k) (e ∷ es)

  @0 arguments : (δ : D.Env α) → ∀ h i k (es : List (Term α)) → Maybe (Args δ h i k es)
  arguments δ h i Zero [] = Just end
  arguments δ h i (Suc k) (e ∷ es) =
    next <$> D.inspect δ (D.slot h i) e <*> arguments δ h (Suc i) k es
  arguments _ _ _ _ _ = Nothing

  @0 close : ∀ {δ h i k es} (θ : Subst α mempty) → D.Inputs δ θ → Args δ h i k es →
    Inputs h i k (map (substTerm θ) es)
  close θ ρ end = nil
  close θ ρ (next p ps) = cons (p θ ρ) (close θ ρ ps)

  module Observe (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
      (θ : Subst α mempty) (v : Index → Nat) (F : H.Frame env ps θ v) where
    module A = H.At ar env ps θ v F

    @0 observe : ∀ {k es h j} (as : Inputs h j k (map (substTerm θ) es)) w i →
      Aligned w i as → A.S.Observations w (Suc i) k es
    observe {Zero} {[]} nil w i eq = tt
    observe {Suc k} {e ∷ es} (cons a as) w i eq =
      transport (H.Finite (substTerm θ e)) (sym (eq Zero)) (D.finite (snd a)) ,
      observe {es = es} as w (Suc i) (λ j → eq (Suc j))
    observe {Zero} {_ ∷ _} () w i eq
    observe {Suc k} {[]} () w i eq

  -- Only a bare variable supplies a reconstruction equation. Computed
  -- scrutinees still contribute their size row and the finite fields.
  data Source {@0 α : Scope Name} : Term α → Maybe (NameIn α) → Set where
    named : ∀ i → Source (TVar i) (Just i)
    computed : ∀ {e} → Source e Nothing

  module In (g : List CallEdge) (f : NameIn defScope) (ar : Index) where
    @0 linked : NameIn defScope → SizeEnv α → List (PatEq α) → List (Term α) → Bool
    linked h env ps es = edgeInBool (MkCallEdge (nameInNat f) (Suc ar) (nameInNat h)
      (buildCallMat OLe ar (arity h) env ps es)) g

    data Call {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) : Set where
      recur : ∀ {h es} → unAppSpine e ≡ (TDef h , es) → Listed h fs →
        Args δ h Zero (arity h) es → linked h env ps es ≡ True → Call δ env ps e

    @0 inspect-call : (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Call δ env ps e)
    inspect-call δ env ps e with unAppSpine e in spine
    ... | TDef h , es = recur spine <$> find h fs <*> arguments δ h Zero (arity h) es <*> yes? (linked h env ps es)
      where
        yes? : (b : Bool) → Maybe (b ≡ True)
        yes? True = Just refl
        yes? False = Nothing
    ... | _ = Nothing


    mutual
      data Body {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) : Term α → Set where
        result : ∀ {a e} → D.Expr δ a e → Body δ env ps e
        jump : ∀ {e} → Call δ env ps e → Body δ env ps e
        build : ∀ {d} {c : NameDataCon d} {ts} → Children δ env ps ts →
          Body δ env ps (TDataCon {d = d} c ts)
        cast : ∀ {e A} → Body δ env ps e → Body δ env ps (TAnn e A)
        local-bind : ∀ {a x e b} → D.Expr δ a e →
          Body (D.add a δ) (SEExtend (termSizeRow ar env ps e) env)
            (weakenPatEqs (subBindDrop subRefl) ps) b → Body δ env ps (TLet x e b)
        split : ∀ {x d r m e i} {bs : Branches α d (AllNameCon d)} →
          Source e i → D.Expr δ (Just d) e → Arms δ env ps e i bs → Body δ env ps (TCase {x = x} d r e bs m)

      data Children {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) :
        ∀ {@0 β} → TermS α β → Set where
        nil : Children δ env ps TSNil
        cons : ∀ {@0 x β} {e} {ts : TermS α β} → Body δ env ps e → Children δ env ps ts →
          Children δ env ps (TSCons {x = x} e ts)

      data Arms {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) (i : Maybe (NameIn α)) :
        ∀ {d} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set where
        end : ∀ {d} → Arms δ env ps e i {d} BsNil
        arm : ∀ {d} {c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
          {r : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
          Body (D.push δ (D.fields c)) (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
            (branchPatEqs d c r i ps) b →
          Arms δ env ps e i bs → Arms δ env ps e i (BsCons (BBranch (sing c) r b) bs)

    mutual
      @0 inspect : (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Body δ env ps e)
      inspect δ env ps (TDataCon c ts) = build <$> inspect-children δ env ps ts
      inspect δ env ps (TAnn e A) = cast <$> inspect δ env ps e
      inspect δ env ps (TLet x e b) = do
        a , p ← D.infer δ e
        local-bind {a = a} p <$> inspect (D.add a δ) (SEExtend (termSizeRow ar env ps e) env)
          (weakenPatEqs (subBindDrop subRefl) ps) b
      inspect δ env ps (TCase d r (TVar i) bs m) =
        split (named i) <$> D.inspect δ (Just d) (TVar i) <*> inspect-arms δ env ps (TVar i) (Just i) bs
      inspect δ env ps (TCase d r e bs m) =
        split computed <$> D.inspect δ (Just d) e <*> inspect-arms δ env ps e Nothing bs
      inspect δ env ps e with D.infer δ e
      ... | Just (a , p) = Just (result {a = a} p)
      ... | Nothing = jump <$> inspect-call δ env ps e

      @0 inspect-children : (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (ts : TermS α β) →
        Maybe (Children δ env ps ts)
      inspect-children δ env ps TSNil = Just nil
      inspect-children δ env ps (TSCons e ts) = cons <$> inspect δ env ps e <*> inspect-children δ env ps ts

      @0 inspect-arms : ∀ {d} {cs : RScope (NameDataCon d)} (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α))
        (e : Term α) (i : Maybe (NameIn α)) (bs : Branches α d cs) → Maybe (Arms δ env ps e i bs)
      inspect-arms δ env ps e i BsNil = Just end
      inspect-arms δ env ps e i (BsCons (BAbsurd _ _) _) = Nothing
      inspect-arms δ env ps e i (BsCons (BBranch (sing c) r b) bs) =
        arm <$> inspect (D.push δ (D.fields c)) (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
          (branchPatEqs _ c r i ps) b <*> inspect-arms δ env ps e i bs

    data Peel {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (i : Index) : Index → Term α → Set where
      done : ∀ {b} → Body δ env [] b → Peel δ env i Zero b
      binder : ∀ {k x b} → Peel (D.add (D.slot f i) δ) (SEExtend (unitRow i ar) env) (Suc i) k b →
        Peel δ env i (Suc k) (TLam x b)

    @0 peel : (δ : D.Env α) (env : SizeEnv α) (i k : Index) (b : Term α) → Maybe (Peel δ env i k b)
    peel δ env i Zero b = done <$> inspect δ env [] b
    peel δ env i (Suc k) (TLam x b) = do
      _ ← D.slot f i
      binder <$> peel (D.add (D.slot f i) δ) (SEExtend (unitRow i ar) env) (Suc i) k b
    peel δ env i (Suc k) _ = Nothing
    module Step (@0 v : Index → Nat)
        (@0 descend : ∀ h → Listed h fs → ∀ ts (as : Inputs h Zero (arity h) ts) →
          R.G.Related g (f , v) (h , vector as) → FI.Data (apps (TDef h) ts)) where
      @0 resume : ∀ {env : SizeEnv α} {ps δ} (θ : Subst α mempty) →
        H.Frame env ps θ v → D.Inputs δ θ → ∀ e → Call δ env ps e → FI.Data (substTerm θ e)
      resume {env = env} {ps} θ F ρ e (recur {h} {es} spine member p hit) =
        let as = close θ ρ p
            w = vector as
            obs = Observe.observe ar env ps θ v F {es = es} as w Zero (column w)
            edge = R.G.realize (Suc ar) (buildCallMat OLe ar (arity h) env ps es) hit
              (H.At.matrix ar env ps θ v F w OLe (arity h) es z≤n obs)
        in transport FI.Data (original θ e {TDef h} {es} spine)
          (descend h member (map (substTerm θ) es) as edge)

      @0 branch-frame : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
        H.Frame env ps θ v → ∀ {d} (c : NameDataCon d) r ts {e i a} → Source e i →
        EvalC (substTerm θ e) (TDataCon {d = d} c ts) → H.Forest ts a →
        H.Frame (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
          (branchPatEqs d c r i ps) (extSubst θ ts) v
      branch-frame {env = env} {ps} θ F {d} c r ts (named i) =
        H.At.split ar env ps θ v F d c r ts i
      branch-frame {env = env} {ps} θ F {d} c r ts {e} computed =
        H.At.split-term ar env ps θ v F d c r ts e

      mutual
        @0 run : ∀ {env : SizeEnv α} {ps δ} (θ : Subst α mempty) →
          H.Frame env ps θ v → D.Inputs δ θ →
          ∀ e → Body δ env ps e → FI.Data (substTerm θ e)
        run θ F ρ e (result p) with p θ ρ
        ... | k , t = k , D.finite t
        run θ F ρ e (jump p) = resume θ F ρ e p
        run θ F ρ (TDataCon c ts) (build cs) with children θ F ρ ts cs
        ... | k , kids = k , H.node EvCDataCon kids
        run θ F ρ (TAnn e A) (cast p) = FI.rewind annotation (run θ F ρ e p)
        run {env = env} {ps} θ F ρ (TLet x e b) (local-bind p q) with p θ ρ
        ... | k , t = FI.rewind (local-let θ e b)
          (run (θ ▹ x ↦ substTerm θ e) (H.At.let-body ar env ps θ v F e (D.finite t))
            (D.extend {θ = θ} {x = x} ρ (k , t)) b q)
        run θ F ρ (TCase {x = x} d r e bs m) (split src p arms) with p θ ρ
        ... | k , D.node {c = c} {ts} ev kids =
          choose θ F ρ src c ts ev kids bs arms (FC.present c)
            (λ rf b hit → FI.rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ e c ev hit))

        @0 children : ∀ {env : SizeEnv α} {ps δ} (θ : Subst α mempty) →
          H.Frame env ps θ v → D.Inputs δ θ →
          (ts : TermS α β) → Children δ env ps ts → Σ[ k ∈ Nat ] H.Forest (substTermS θ ts) k
        children θ F ρ TSNil nil = zero , H.nil
        children θ F ρ (TSCons e es) (cons p ps) with run θ F ρ e p | children θ F ρ es ps
        ... | m , q | k , qs = maxNat (suc m) k , H.cons q qs

        @0 choose : ∀ {A : Set} {env : SizeEnv α} {ps k δ d} {cs : RScope (NameDataCon d)}
          (θ : Subst α mempty) → H.Frame env ps θ v → D.Inputs δ θ →
          ∀ {e i} → Source e i → (c : NameDataCon d) (ts : TermS mempty (dataFieldScope c)) →
          EvalC (substTerm θ e) (TDataCon {d = d} c ts) → D.Trees (D.fields c) ts k →
          (bs : Branches α d cs) → Arms δ env ps e i bs → FC.Member c cs →
          (∀ rf b → lookupBranch bs c ≡ Just (rf , b) → FI.Data (substTerm (extSubst θ ts) b) → A) → A
        choose θ F ρ src c ts ev kids BsNil end member k = ⊥-elim (FC.Family.absent _ member)
        choose {env = env} {ps} {d = d} θ F ρ src c ts ev kids (BsCons (BBranch (sing h) r b) bs)
          (arm p rest) member k with decNamesInR h c
        ... | False ⟨ neq ⟩ = choose θ F ρ src c ts ev kids bs rest (FC.Family.skip _ neq member) k
        ... | True ⟨ refl ⟩ = k r b refl (run (extSubst θ ts)
          (branch-frame θ F c r ts src ev (D.forest kids))
          (D.enter {θ = θ} (D.fields c) ts ρ kids) b p)


      @0 apply : ∀ {env : SizeEnv α} {i k b ts δ} (θ : Subst α mempty) →
        H.Frame env [] θ v → D.Inputs δ θ → Peel δ env i k b →
        (as : Inputs f i k ts) → Aligned v i as → FI.Data (apps (substTerm θ b) ts)
      apply θ F ρ (done {b} p) nil eq = run θ F ρ b p
      apply {env = env} {i} θ F ρ (binder {x = x} {b} p) (cons {t = t} {ts} a as) eq =
        FI.rewind (under ts (beta θ b t))
          (apply (θ ▹ x ↦ t)
            (H.At.parameter ar env [] θ v F i t
              (transport (H.Finite t) (trans (sym (eq Zero)) (sym (column v i))) (D.finite (snd a))))
            (D.extend {θ = θ} {x = x} ρ a) p as (λ j → eq (Suc j)))

  @0 unfold-def : ∀ {f b} → getBody sig f ≡ Just b → Same (TDef f) b
  unfold-def {f} {b} def = both forward (EvCDefSome def)
    where
      forward : ∀ {z} → EvalC (TDef f) z → EvalC b z
      forward {z} (EvCDefSome eq ev) =
        transport (λ t → EvalC t z) (just-inj (trans (sym eq) def)) ev
      forward (EvCDefNone eq) with trans (sym eq) def
      ... | ()

  -- Each interpreter supplies a body proof and chooses what a
  -- successful invocation means. The call graph alone drives recursion.
  module Induction (g : List CallEdge)
    (@0 Entry : NameIn defScope → Set)
    (@0 Post : NameIn defScope → List (Term mempty) → Set) where

    @0 Step : Set
    Step = ∀ f → Entry f → ∀ ts (as : Inputs f Zero (arity f) ts) →
      (∀ h → Entry h → ∀ us (bs : Inputs h Zero (arity h) us) →
         R.G.Related g (f , vector as) (h , vector bs) → Post h us) → Post f ts

    @0 run : Step → ∀ f → Entry f → ∀ ts (as : Inputs f Zero (arity f) ts) →
      Access (R.G.Related g) (f , vector as) → Post f ts
    run step f entry ts as (enter rec) =
      step f entry ts as (λ h other us bs edge →
        run step h other us bs (rec (h , vector bs) edge))

  module Table (g : List CallEdge) where
    @0 Stored : NameIn defScope → Set
    Stored f = Σ[ b ∈ Term mempty ] (getBody sig f ≡ Just b) ×
      In.Peel g f (arity f) D.none SEEmpty Zero (arity f) b

    @0 fetch : ∀ f → Maybe (Stored f)
    fetch f with getBody sig f
    ... | Nothing = Nothing
    ... | Just b = (λ p → b , refl , p) <$> In.peel g f (funArity b) D.none SEEmpty Zero (funArity b) b

    @0 Entries : List (NameIn defScope) → Set
    Entries names = ∀ h → Listed h names → Stored h

    @0 collect : ∀ names → Maybe (Entries names)
    collect [] = Just (λ h ())
    collect (h ∷ rest) = do
      p ← fetch h
      ps ← collect rest
      Just (λ where .h first → p ; k (later i) → ps k i)

    module Calls = Induction g Stored (λ f ts → FI.Data (apps (TDef f) ts))

    @0 step : Entries fs → Calls.Step
    step table f (b , def , p) ts as descend =
      let v = vector as
          out = In.Step.apply g f (arity f) v
            (λ h i us bs edge → descend h (table h i) us bs edge)
            SNil (H.empty v) D.empty p as (column v)
      in FI.rewind (under ts (unfold-def def))
           (transport (λ t → FI.Data (apps t ts)) (substTerm-SNil-id b) out)

    @0 execute : Entries fs → ∀ f → Stored f → ∀ ts (as : Inputs f Zero (arity f) ts) →
      Access (R.G.Related g) (f , vector as) → FI.Data (apps (TDef f) ts)
    execute table = Calls.run (step table)

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    @0 graph : List CallEdge
    graph = R.graph (R.certificate s)
    module @0 T = Table graph

    @0 Total : Set
    Total = ∀ f → Listed f fs → ∀ ts → Inputs f Zero (arity f) ts → FI.Data (apps (TDef f) ts)

    @0 total : T.Entries fs → Total
    total table f i ts as = T.execute table f (table f i) ts as
      (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) (f , vector as))

    @0 certify : Maybe Total
    certify = total <$> T.collect fs


    @0 inputs : ∀ f i k ts → Maybe (Inputs f i k ts)
    inputs f i Zero [] = Just nil
    inputs f i (Suc k) (t ∷ ts) = do
      p ← D.inspect D.none (D.slot f i) t
      cons (transport (D.Value (D.slot f i)) (substTerm-SNil-id t) (p SNil D.empty)) <$> inputs f (Suc i) k ts
    inputs _ _ _ _ = Nothing

    @0 invoke : Total → ∀ f ts → Maybe (FI.Data (apps (TDef f) ts))
    invoke all f ts = (λ i → all f i ts) <$> find f fs <*> inputs f Zero (arity f) ts

-- A successful whole-signature check needs no hand-written list of
-- functions. The termination table enumerates the real scope, including
-- zero-argument entries. Any missing body fails the entire inspection.
module Whole {{@0 sig : Signature}} (fl : Fuel)
    (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  open SC.Scoped rs using (WfTermTab; WTTNil; WTTCons; MkWfTermination; MkWfFullSignature)

  @0 names : ∀ {g} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope} →
    WfTermTab sig g α f → List (NameIn defScope)
  names WTTNil = []
  names (WTTCons {x = x} {f} _ r) = f (⟨ x ⟩ inHere) ∷ names r

  opaque
    unfolding ScopeThings
    @0 covers : ∀ {g} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
      (tab : WfTermTab sig g α f) (x : NameIn α) → Listed (f x) (names tab)
    covers WTTNil (⟨ _ ⟩ (_ ⟨ () ⟩))
    covers (WTTCons _ r) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = first
    covers (WTTCons _ r) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) = later (covers r (⟨ _ ⟩ (n ⟨ p ⟩)))

  @0 enumerate : SC.Scoped.WfFullSignature rs sig →
    Σ[ fs ∈ List (NameIn defScope) ] (∀ f → Listed f fs)
  enumerate (MkWfFullSignature _ _ _ _ _ _ (MkWfTermination _ tab _ _)) = names tab , covers tab

  module @0 B = Group {{sig}} (fst (enumerate s))
  module @0 C = B.Checked fl s ok

  @0 Total : Set
  Total = ∀ f ts → B.Inputs f Zero (B.arity f) ts → FI.Data (apps (TDef f) ts)

  @0 certify : Maybe Total
  certify = (λ p f → p f (snd (enumerate s) f)) <$> C.certify

  @0 invoke : Total → ∀ f ts → Maybe (FI.Data (apps (TDef f) ts))
  invoke all f ts = all f ts <$> C.inputs f Zero (B.arity f) ts
