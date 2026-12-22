{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.LevelTermination using (Kind; lvl; arrow; Lookup; Program)
open import Agda.Core.Metatheory.TypedLevelEvaluation using (context; shape; module Indexed)
open import Agda.Core.Metatheory.TypedOpenLevels using (module In)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; weakenTerm-id)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionReplay using (prefix; Connected)
open import Agda.Core.Metatheory.ResumedConversion using (next) renaming (done to end-path)
open import Agda.Core.Metatheory.LambdaTransport using (finish)
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.LevelTreeSearch as S
import Agda.Core.Metatheory.LevelSearchRecovery as B
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.TypedGlobalLevels as GL
import Agda.Core.Metatheory.GlobalLevelFunctions as F
import Agda.Core.Metatheory.LevelLookupBudget as L

module Agda.Core.Metatheory.MixedLevelBudget (raw : RawSignature) where

open SC.Scoped raw
private
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 Names = Globals ig

module At {{@0 sig : Signature}} {@0 α} (@0 Δ : Context α) (@0 wf : WfFullSignature sig) where
  private
    @0 Value : NameIn defScope → Kind → Set
    Value f K = In.Red Δ K (TDef f)
    module @0 Defs = F.Check.Definitions raw Δ wf
    module @0 Parse = Indexed Value Defs.definition
    module @0 G = GL.Check.At raw Δ
    module @0 Eval = G.Execute Value (λ _ _ p → p)
    module @0 Run = In.Indexed Δ Value (λ _ _ p → p)
    module @0 Budget = L.For Δ Value (λ _ _ p → p)
    module @0 Mixed = F.Check.Mixed raw Δ wf

  -- A used slot needs a relevant level declaration and a finite tree
  -- whose own free variables are declared levels. No fuel is supplied.
  @0 Slot : NameIn α → Kind → Set
  Slot x lvl = C.LevelAt Δ (lookupVar Δ x) ×
    (Σ[ n ∈ Term α ] T.Tree Δ (TVar x) n × S.Declared Δ n)
  Slot x (arrow _ _) = ⊥

  @0 required : In.Policy Δ (context Δ)
  required {x} {K} _ = Slot x K

  @0 atom-ok : ∀ x K → Slot x K → B.Found (λ i → G.atom i x K)
  atom-ok x lvl (ty , _ , t , d)
    with S.both (C.inspect-ok {Γ = Δ} {a = lookupVar Δ x} (sing sig) ty) (B.find-tree t d)
  ... | k , run = k , done
    where
    @0 done : ∀ i → k ≤F i → Σ[ v ∈ _ ] G.atom i x lvl ≡ Just v
    done i e with run i e
    ... | (_ , h) , (v , r) rewrite h = v , r
  atom-ok x (arrow _ _) ()

  @0 obtain-ok : ∀ {x K} (j : Lookup (context Δ) x K) → required j →
    B.Found (λ i → Eval.obtain i j)
  obtain-ok {x} {K} j h = L.map-ok (λ i → G.atom i x K)
    (transport (In.Red Δ K) (sym (substTerm-id (singScope Δ) (TVar x)))) (atom-ok x K h)

  @0 run-ok : ∀ {t A} (p : Program Value (context Δ) t A) → Run.Needs required p →
    B.Found (λ i → Eval.run (Right i) p)
  run-ok p h with Budget.attempt-ok {ρ = idSubst (singScope Δ)} required Eval.obtain obtain-ok p h
  ... | k , run = k , done
    where
    @0 done : ∀ i → k ≤F i → Σ[ v ∈ _ ] Eval.run (Right i) p ≡ Just v
    done i e with run i e
    ... | _ , hit rewrite hit = _ , refl

  @0 Demand : ∀ {t a} → Δ ⊢ t ∶ a → Set
  Demand d with Parse.derive d
  ... | Nothing = ⊥
  ... | Just p = Run.Needs required p

  @0 spine-ok : ∀ {t a} (d : Δ ⊢ t ∶ a) → Demand d →
    B.Found (λ i → Mixed.spine i d)
  spine-ok d with Parse.derive d
  ... | Nothing = λ ()
  ... | Just p = run-ok p

  @0 free : ∀ x → C.LevelAt Δ (lookupVar Δ x) → lookupLet Δ (proj₂ x) ≡ Nothing → Slot x lvl
  free x ty no = ty , _ , T.atom (neutral (CNVar no)) no , ty

  @0 alias : ∀ x {u n} → C.LevelAt Δ (lookupVar Δ x) → lookupLet Δ (proj₂ x) ≡ Just u →
    T.Tree Δ u n → S.Declared Δ n → Slot x lvl
  alias x {u} ty eq t d = ty , _ , T.map-run (finish unfold-let) t , d
    where
    @0 unfold-let : Connected Δ (TVar x) u
    unfold-let = transport (Connected Δ (TVar x)) (substTerm-id (singScope Δ) u)
      (prefix {t = makeState u} (next
        (trans (cong (stepVarLet EnvNil []) eq) (cong (λ v → Just (makeState v)) (weakenTerm-id u))) end-path))

  @0 Answer : Singleton sig → Term α → Term α → Set
  Answer rs u v = Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Δ u v levelType))
    (Δ ⊢ u ≅ v ∶ levelType → ⊥)

  -- The decision needs only the two evaluated trees. A separate check
  -- of residual leaf declarations is useful for direct-search recovery.
  @0 compare-levels : ∀ {u v} (rs : Singleton sig) → Δ ⊢ u ∶ levelType → Δ ⊢ v ∶ levelType →
    Fuel → Maybe (Answer rs u v)
  compare-levels rs p q i = do
    _ , l ← Mixed.spine i p
    _ , r ← Mixed.spine i q
    Just (T.decide rs l r)

  @0 compare-levels-ok : ∀ {u v} (rs : Singleton sig) (p : Δ ⊢ u ∶ levelType) (q : Δ ⊢ v ∶ levelType) →
    Demand p → Demand q → B.Found (compare-levels rs p q)
  compare-levels-ok rs p q a b with S.both (spine-ok p a) (spine-ok q b)
  ... | k , run = k , hit
    where
    @0 hit : ∀ i → k ≤F i → Σ[ v ∈ _ ] compare-levels rs p q i ≡ Just v
    hit i e with run i e
    ... | ((_ , _) , l) , ((_ , _) , r) rewrite l | r = _ , refl

  -- Evaluate with the supplied trees directly. The search threshold
  -- remains available without unfolding its proof to compute an answer.
  private
    @0 image : In.Partial Δ (context Δ) required (idSubst (singScope Δ))
    image {i} {lvl} _ (_ , n , t , _) =
      transport (In.Red Δ lvl) (sym (substTerm-id (singScope Δ) (TVar i))) (n , t)
    image {_} {arrow _ _} _ ()

  @0 evaluate : ∀ {t a} (d : Δ ⊢ t ∶ a) → Demand d → In.Red Δ (shape a) t
  evaluate {t} {a} d with Parse.derive d
  ... | Nothing = λ ()
  ... | Just p = λ h → transport (In.Red Δ (shape a)) (substTerm-id (singScope Δ) t)
    (Run.run {ρ = idSubst (singScope Δ)} required p h image)

  @0 decide : ∀ {u v} (rs : Singleton sig) (p : Δ ⊢ u ∶ levelType) (q : Δ ⊢ v ∶ levelType) →
    Demand p → Demand q → Answer rs u v
  decide rs p q a b = T.decide rs (snd (evaluate p a)) (snd (evaluate q b))

  private
    @0 literal : (a : Type α) → Maybe (C.LevelAt Δ a)
    literal (El (STyp TLZero) TLevel) = Just C.exact
    literal _ = Nothing

    @0 TreeAt : Term α → Set
    TreeAt u = Σ[ n ∈ Term α ] T.Tree Δ u n × S.Declared Δ n

    -- The variable handler spends one context entry when following a
    -- reference. Constructor depth is handled by structural recursion.
    @0 symbolic : (∀ x → Maybe (Slot x lvl)) → ∀ u → Maybe (TreeAt u)
    symbolic get (TVar x) = snd <$> get x
    symbolic get TLZero = Just (_ , T.base ReducesTo-refl-LZero , tt)
    symbolic get (TLSuc u) = do
      _ , t , d ← symbolic get u
      Just (_ , T.rise ReducesTo-refl-LSuc t , d)
    symbolic get (TLMax u v) = do
      _ , l , a ← symbolic get u
      _ , r , b ← symbolic get v
      Just (_ , T.join ReducesTo-refl-LMax l r , a , b)
    symbolic get _ = Nothing

    @0 read-slot : (∀ x → Maybe (Slot x lvl)) → ∀ x → Maybe (Slot x lvl)
    read-slot get x with lookupLet Δ (proj₂ x) in eq
    ... | Nothing = do
      ty ← literal (lookupVar Δ x)
      Just (free x ty eq)
    ... | Just u = do
      ty ← literal (lookupVar Δ x)
      _ , t , d ← symbolic get u
      Just (alias x ty eq t d)

    @0 follow : ∀ {@0 β} → Context β → ∀ x → Maybe (Slot x lvl)
    follow CtxEmpty x = Nothing
    follow (CtxExtend Γ _ _) x = read-slot (follow Γ) x
    follow (CtxLet Γ _ _ _) x = read-slot (follow Γ) x

    @0 automatic : ∀ {x K} (j : Lookup (context Δ) x K) → Maybe (required j)
    automatic {x} {lvl} _ = follow Δ x
    automatic {_} {arrow _ _} _ = Nothing

  @0 infer : ∀ {t a} (d : Δ ⊢ t ∶ a) → Maybe (Demand d)
  infer d with Parse.derive d
  ... | Nothing = Nothing
  ... | Just p = Run.ask required automatic p

  @0 certify : ∀ {u v} (rs : Singleton sig) (p : Δ ⊢ u ∶ levelType) (q : Δ ⊢ v ∶ levelType) →
    Maybe (Answer rs u v × B.Found (compare-levels rs p q))
  certify rs p q = do
    a ← infer p
    b ← infer q
    Just (decide rs p q a b , compare-levels-ok rs p q a b)
