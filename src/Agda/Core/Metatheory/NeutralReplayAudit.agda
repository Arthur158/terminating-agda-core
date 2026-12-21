{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.TypeCheck using (checkType)
import Agda.Core.Metatheory.TypedReplay as T
import Agda.Core.Metatheory.ReplayInference as Search
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv; TCEnv; TCM; tcFuel)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ReverseDomain as R
import Agda.Core.Metatheory.ReplaySuccess as S
open import Agda.Core.Checkers.Converter using (convertType)

module Agda.Core.Metatheory.NeutralReplayAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
  @0 family : Type mempty
  family = El (SInf 0) (TPi QOmega "l" levelType
    (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))

  @0 Γ : Context (mempty ▸ "F")
  Γ = CtxExtend CtxEmpty "F" family

  @0 z : ∀ {@0 α} → Term α
  z = TLMax TLZero TLZero

  @0 app : (x : Name) → Term (mempty ▸ x) → Term (mempty ▸ x)
  app x = TApp (TVar (⟨ x ⟩ inHere))

  @0 spine : Γ ⊢ app "F" TLZero ~ app "F" z ∶ sortType levelSort
  spine = CNApp (CNVar refl) ReducesTo-refl-Pi (CLevel LLZero (LLMaxL LLZero LLZero))

  @0 env : TCEnv
  env = MkTCEnv (sing sig) (fuel 0)

  -- Check the index before CTNeu hides it.
  @0 index : Γ ⊢ app "F" z ~ app "F" TLZero ∶ sortType (STyp z)
  index = snd (extract (runTCM (R.Target.rebuild
    (equations (R.unit-law Γ) , N.unit Γ) spine) env) tt)

  @0 productAt : (x : Name) → Term (mempty ▸ x) → Type mempty
  productAt x l = El (SInf 0) (TPi QOmega x family (El (STyp l) (app x l)))

  @0 source : CtxEmpty ⊢ productAt "F" TLZero ≅ᵀ productAt "G" z
  source = CType CSortRefl (CTPi CTypeRefl
    (CType (CSortTyp LLZero (LLMaxL LLZero LLZero)) (CTNeu spine)))

  @0 reversed : CtxEmpty ⊢ productAt "G" z ≅ᵀ productAt "F" TLZero
  reversed = extract (runTCM (R.backward source) env) tt

  -- The target formation derivation determines the entire application
  -- spine. No lookup equations or dependent result indices are supplied.
  @0 formed : CtxEmpty ⊢ unType (productAt "G" z) ∶ sortType (SInf 0)
  formed = extract (runTCM (checkType CtxEmpty (unType (productAt "G" z))
    (sortType (SInf 0))) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 from-just : ∀ {A : Set} (m : Maybe A) → S.Found m → A
  from-just (Just a) _ = a
  from-just Nothing ()

  @0 forward : CtxEmpty ⊢ productAt "F" TLZero ≅ᵀ productAt "G" z
  forward = extract (runTCM (convertType CtxEmpty (productAt "F" TLZero)
    (productAt "G" z)) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 inferred-under-binder : S.Found (Search.Budget.prepare (fuel 0) forward)
  inferred-under-binder = tt

  @0 all-budgets : (ρ : TCEnv) →
    Σ[ q ∈ (CtxEmpty ⊢ productAt "G" z ≅ᵀ productAt "F" TLZero) ]
      runTCM (R.backward forward) ρ ≡ Right q
  all-budgets ρ = S.backward-ok ρ forward (from-just (T.prepare forward formed) tt)

  -- An annotation hides the product. This conversion is legal, but
  -- treating it as an exact prefix cast would give a false guarantee.
  @0 hidden : Γ ⊢ TVar (⟨ "F" ⟩ inHere) ∶ El (SInf 0)
    (TAnn (TPi QOmega "l" levelType (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))
      (sortType (SInf 0)))
  hidden = TyConv TyTVar
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))

  @0 prefix-rejected : S.Found (T.inspect hidden) → ⊥
  prefix-rejected ()

  -- The very same cast is harmless at the outermost endpoint.
  @0 outer-accepted : S.Found (T.endpoint hidden)
  outer-accepted = tt

  -- The function itself is free, but its declared type must reduce
  -- before replay can instantiate its dependent codomain.
  @0 Θ : Context (mempty ▸ "F")
  Θ = CtxExtend CtxEmpty "F" (El (SInf 0) (TAnn (unType family) (sortType (SInf 0))))

  @0 applied : Term (mempty ▸ "F") → Type (mempty ▸ "F")
  applied l = El (STyp l) (app "F" l)

  -- The function cast changes the domain, binder and dependent result.
  -- Its final application has a different syntactic index from the one
  -- obtained by replay from the original variable declaration.
  @0 marked : ∀ {@0 α} → Type α
  marked = El levelSort (TAnn TLevel (sortType levelSort))

  @0 shifted : ∀ {@0 α} → Type (α ▸ "k")
  shifted = sortType (STyp (TLMax (TVar (⟨ "k" ⟩ inHere)) TLZero))

  @0 cast-type : Type (mempty ▸ "F")
  cast-type = El (SInf 0) (TPi QOmega "k" marked shifted)

  @0 cast-formed : Γ ⊢ unType cast-type ∶ sortType (SInf 0)
  cast-formed = extract (runTCM (checkType Γ (unType cast-type) (sortType (SInf 0)))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 cast-function : Γ ⊢ TVar (⟨ "F" ⟩ inHere) ∶ cast-type
  cast-function = TyConv TyTVar (extract (runTCM (convertType Γ
    (lookupVar Γ (⟨ "F" ⟩ inHere)) cast-type) (MkTCEnv (sing sig) (fuel 32))) tt)

  @0 cast-argument : Γ ⊢ z ∶ marked
  cast-argument = extract (runTCM (checkType Γ z marked) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 cast-result : Γ ⊢ unType (applied z) ∶ sortType (STyp (TLMax z TLZero))
  cast-result = TyApp {x = "k"} {c = shifted} {q = QOmega} {b = marked}
    cast-function cast-argument

  @0 raw-forward : Γ ⊢ applied TLZero ≅ᵀ applied z
  raw-forward = extract (runTCM (convertType Γ (applied TLZero) (applied z))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 needs-inference : S.Found (T.from-typing raw-forward cast-result) → ⊥
  needs-inference ()

  @0 cast-reversal : (ρ : TCEnv) →
    Σ[ q ∈ (Γ ⊢ applied z ≅ᵀ applied TLZero) ] runTCM (R.backward raw-forward) ρ ≡ Right q
  cast-reversal ρ = S.backward-ok ρ raw-forward (from-just (T.prepare raw-forward cast-result) tt)

  @0 computed : Θ ⊢ applied TLZero ≅ᵀ applied z
  computed = extract (runTCM (convertType Θ (applied TLZero) (applied z))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 target : Θ ⊢ unType (applied z) ∶ sortType (STyp z)
  target = extract (runTCM (checkType Θ (app "F" z) (sortType (STyp z)))
    (MkTCEnv (sing sig) (fuel 32))) tt

  module @0 Original = Search.Budget.At (fuel 0) (equations (R.unit-law Γ)) (N.unit Γ)

  -- The type assigned by the cast cannot be the inferred replay index.
  @0 wrong-index : Original.A.Fits spine (sortType (STyp (TLMax z TLZero))) → ⊥
  wrong-index h with Original.infer-ok spine _ h
  ... | _ , ()

  @0 needs-fuel : ok (runTCM (R.backward computed) env) → ⊥
  needs-fuel ()

  @0 no-free-certificate : S.Found (T.prepare computed target) → ⊥
  no-free-certificate ()

  @0 no-certificate : S.Guaranteed computed → ⊥
  no-certificate h = no-free-certificate (T.prepare-ok computed target h)

  @0 cutoff : T.threshold target ≡ fuel 2
  cutoff = refl

  @0 above : (ρ : TCEnv) → fuel 2 ≤F tcFuel ρ →
    Σ[ q ∈ (Θ ⊢ applied z ≅ᵀ applied TLZero) ] runTCM (R.backward computed) ρ ≡ Right q
  above = T.replay-above computed target tt

  @0 one-too-small : ok (runTCM (R.backward computed) (MkTCEnv (sing sig) (fuel 1))) → ⊥
  one-too-small ()

  -- Two separate reductions use the same environment. The outer
  -- annotation costs two observations and the inner pair costs three.
  @0 hide : ∀ {@0 α} → Term α → Term α
  hide t = TAnn t (sortType (SInf 0))

  @0 chain-context : Context (mempty ▸ "F")
  chain-context = CtxExtend CtxEmpty "F" (El (SInf 0) (hide
    (TPi QOmega "k" levelType (El (SInf 0) (hide (hide
      (TPi QOmega "l" levelType (sortType (STyp (TVar (⟨ "l" ⟩ inHere)))))))))))

  @0 twice : Term (mempty ▸ "F") → Type (mempty ▸ "F")
  twice l = El (STyp l) (TApp (app "F" TLZero) l)

  @0 chain-forward : chain-context ⊢ twice TLZero ≅ᵀ twice z
  chain-forward = extract (runTCM (convertType chain-context (twice TLZero) (twice z))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 chain-target : chain-context ⊢ unType (twice z) ∶ sortType (STyp z)
  chain-target = extract (runTCM (checkType chain-context (unType (twice z)) (sortType (STyp z)))
    (MkTCEnv (sing sig) (fuel 32))) tt

  @0 chain-cutoff : T.threshold chain-target ≡ fuel 3
  chain-cutoff = refl

  @0 chain-above : (ρ : TCEnv) → fuel 3 ≤F tcFuel ρ →
    Σ[ q ∈ (chain-context ⊢ twice z ≅ᵀ twice TLZero) ] runTCM (R.backward chain-forward) ρ ≡ Right q
  chain-above = T.replay-above chain-forward chain-target tt

  @0 two-too-small : ok (runTCM (R.backward chain-forward) (MkTCEnv (sing sig) (fuel 2))) → ⊥
  two-too-small ()

  @0 fresh-fails : ok (runTCM (convertType CtxEmpty (productAt "G" z)
    (productAt "F" TLZero)) env) → ⊥
  fresh-fails ()

opaque
  unfolding Γ ScopeThings RScope extScope subExtScope subToSubst
  -- Free-variable preservation alone cannot justify reusing an old Pi.
  @0 attempt : (b : Type mempty) → TCM (Σ[ t ∈ Type (mempty ▸ "G") ]
    (CtxExtend CtxEmpty "G" b) ⊢ app "G" z ~ app "G" TLZero ∶ t)
  attempt b = R.Target.rebuild {Δ = CtxExtend CtxEmpty "G" b}
    (C.rebind family b (equations (R.unit-law CtxEmpty)) ,
     N.lift family b (N.unit CtxEmpty)) spine

  @0 rejected : ok (runTCM (attempt levelType) (MkTCEnv (sing sig) (fuel 8))) → ⊥
  rejected ()

  -- A different function type changes the inferred result.
  @0 endo : Type mempty
  endo = El levelSort (TPi QOmega "l" levelType levelType)

  @0 changed : CtxExtend CtxEmpty "G" endo ⊢ app "G" z ~ app "G" TLZero ∶ levelType
  changed = snd (extract (runTCM (attempt endo) env) tt)

-- Check proof irrelevance against the destination sort. No inhabitance
-- claim is needed for this test of the raw comparison rule.
module PropBoundary (@0 u v t : Term mempty) where
  @0 raw : CtxEmpty ⊢ u ≅ v ∶ El (SProp TLZero) t
  raw = CPropIrrel refl

  module @0 Here = S.At (equations (R.unit-law CtxEmpty)) (N.unit CtxEmpty)

  @0 prop : Here.Accepts raw (El (SPropInf 0) t)
  prop = tt

  @0 non-prop : Here.Accepts raw (El levelSort t) → ⊥
  non-prop ()
