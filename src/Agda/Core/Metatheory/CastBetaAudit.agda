{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.LocalSearch using (solver)
import Agda.Core.Metatheory.CastBeta as B

open import Agda.Core.Metatheory.ReverseDomain using (backward)
import Agda.Core.Metatheory.NeutralImages as N
import Agda.Core.Metatheory.AuditSupport as Test
open import Agda.Core.Checkers.Converter using (convertType)
import Agda.Core.Metatheory.ReverseDomain as R
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
module Agda.Core.Metatheory.CastBetaAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

-- Apply the polymorphic identity to a free type B. The function passes
-- through an annotated product, then changes domain and binder name.
opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst
  @0 Γ : Context (mempty ▸ "B")
  Γ = CtxExtend CtxEmpty "B" (sortType levelSort)

  @0 arg : Term (mempty ▸ "B")
  arg = TVar (⟨ "B" ⟩ inHere)

  @0 endo : ∀ {@0 α} → Term α → Type α
  endo a = El (funSort levelSort levelSort)
    (TPi QOmega "z" (El levelSort a) (El levelSort (weakenTerm (subBindDrop subRefl) a)))

  @0 family : (x : Name) → Type (mempty ▸ "B" ▸ x)
  family x = endo (TVar (⟨ x ⟩ inHere))

  @0 body : Term (mempty ▸ "B" ▸ "A")
  body = TLam "z" (TVar (⟨ "z" ⟩ inHere))

  @0 dom : Type (mempty ▸ "B")
  dom = sortType levelSort

  @0 poly : (x : Name) → Type (mempty ▸ "B") → Type (mempty ▸ "B")
  poly x d = El (piSort (typeSort d) (typeSort (family x))) (TPi QOmega x d (family x))

  @0 wrap : ∀ {@0 α} → Type α → Type α
  wrap (El s u) = El s (TAnn u (sortType s))

  @0 initial : Γ ⊢ TLam "A" body ∶ poly "A" dom
  initial = TyLam (TyLam TyTVar)

  @0 domain : Γ ⊢ dom ≅ᵀ wrap dom
  domain = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)

  @0 red : ReducesTo Γ (unType (wrap (poly "A" dom))) (unType (poly "A" dom))
  red = ⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)

  @0 casted : Γ ⊢ TLam "A" body ∶ poly "X" (wrap dom)
  casted = TyConv (TyConv {b = wrap (poly "A" dom)} initial
    (CType CSortRefl (CTRedR red CTRefl)))
    (CType CSortRefl (CTRedL red (CTPi domain CTypeRefl)))

  @0 input : Γ ⊢ TApp (TLam "A" body) arg ∶ wrap (endo arg)
  input = TyConv {a = endo arg}
    (TyApp {x = "X"} {c = family "X"} {q = QOmega} {b = wrap dom}
      casted (TyConv TyTVar domain))
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))

  module @0 Run = B.At Γ body arg

  @0 contracted : Γ ⊢ TLam "z" (TVar (⟨ "z" ⟩ inHere)) ∶ wrap (endo arg)
  contracted = extract (runTCM (Run.contract solver input) (MkTCEnv (sing sig) (fuel 0))) tt

  -- Recorded comparison of the nested domain suffices without fresh fuel.
  @0 higher : Type (mempty ▸ "B") → Type (mempty ▸ "B")
  higher d = El (funSort levelSort levelSort) (TPi QOmega "l" d levelType)

  @0 inner : Γ ⊢ higher levelType ≅ᵀ higher (wrap levelType)
  inner = CType CSortRefl (CTPi
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)) CTypeRefl)

  @0 nested : Γ ⊢ higher (wrap levelType) ≅ᵀ higher levelType
  nested = extract (runTCM (backward inner) (MkTCEnv (sing sig) (fuel 0))) tt

  -- Both the domain and codomain change. The codomain depends on
  -- the type variable under two different binder names.
  @0 target : Type (mempty ▸ "B")
  target = El (typeSort (poly "X" dom)) (TPi QOmega "X" (wrap dom) (wrap (family "X")))

  @0 dependent : Γ ⊢ poly "A" dom ≅ᵀ target
  dependent = CType CSortRefl (CTPi domain
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)))

  @0 reversed : Γ ⊢ target ≅ᵀ poly "A" dom
  reversed = extract (runTCM (backward dependent) (MkTCEnv (sing sig) (fuel 0))) tt

  -- Keep the original fallback input fixed. The direct converter
  -- needs fuel, but the recorded comparison now suffices.
  @0 type-var : Type (mempty ▸ "B" ▸ "A")
  type-var = El levelSort (TVar (⟨ "A" ⟩ inHere))

  @0 original : Type (mempty ▸ "B" ▸ "A") → Type (mempty ▸ "B")
  original e = El (funSort (typeSort dom) levelSort) (TPi QOmega "A" dom e)

  @0 same-name : Γ ⊢ original type-var ≅ᵀ original (wrap type-var)
  same-name = CType CSortRefl (CTPi CTypeRefl
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)))

  @0 insufficient : Test.ok (runTCM (convertType Γ (original (wrap type-var)) (original type-var))
    (MkTCEnv (sing sig) (fuel 0))) → ⊥
  insufficient ()

  @0 replayed : Γ ⊢ original (wrap type-var) ≅ᵀ original type-var
  replayed = extract (runTCM (backward same-name) (MkTCEnv (sing sig) (fuel 0))) tt

  -- Renaming the binder preserves the stuck result. Change the
  -- domain as well, so syntax equality cannot discharge this test.
  @0 returns : (x : Name) → Type (mempty ▸ "B") → Type (mempty ▸ "B" ▸ x) →
    Type (mempty ▸ "B")
  returns x d e = El (funSort (typeSort d) levelSort) (TPi QOmega x d e)

  @0 left-type right-type : Type (mempty ▸ "B")
  left-type = returns "A" dom (El levelSort (TVar (⟨ "A" ⟩ inHere)))
  right-type = returns "X" (wrap dom) (wrap (El levelSort (TVar (⟨ "X" ⟩ inHere))))

  @0 neutral : Γ ⊢ left-type ≅ᵀ right-type
  neutral = CType CSortRefl (CTPi domain
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)))

  @0 no-recheck : Γ ⊢ right-type ≅ᵀ left-type
  no-recheck = extract (runTCM (backward neutral) (MkTCEnv (sing sig) (fuel 0))) tt

  -- A product in the codomain forces a second change of context.
  @0 outer : Type (mempty ▸ "B" ▸ "l") → Type (mempty ▸ "B")
  outer e = El (piSort levelSort (typeSort e)) (TPi QOmega "l" levelType e)

  @0 inner-fn : Type (mempty ▸ "B" ▸ "l") → Type (mempty ▸ "B" ▸ "l")
  inner-fn d = El (funSort levelSort levelSort) (TPi QOmega "k" d levelType)

  @0 deep : Γ ⊢ outer (inner-fn levelType) ≅ᵀ outer (inner-fn (wrap levelType))
  deep = CType CSortRefl (CTPi CTypeRefl (CType CSortRefl (CTPi
    (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl)) CTypeRefl)))

  @0 twice : Γ ⊢ outer (inner-fn (wrap levelType)) ≅ᵀ outer (inner-fn levelType)
  twice = extract (runTCM (backward deep) (MkTCEnv (sing sig) (fuel 0))) tt

  -- The portable proof is independent of the eventual substitution.
  @0 found : ∀ {A : Set} → Maybe A → Set
  found (Just _) = ⊤
  found Nothing = ⊥

  @0 from-just-proof : ∀ {A : Set} (m : Maybe A) → found m → A
  from-just-proof (Just p) _ = p
  from-just-proof Nothing ()

  @0 later : ∀ {@0 β} {σ : (mempty ▸ "B") ⇒ β} {Δ} → Equations σ Γ Δ →
    Δ ⊢ substType σ target ≅ᵀ substType σ (poly "A" dom)
  later eq = R.use (from-just-proof (R.portable dependent) tt) eq

  -- A lambda taking a function receives its argument at the changed
  -- domain. Contracting it needs the comparison in the other direction.
  @0 id-body : Term (mempty ▸ "B" ▸ "f")
  id-body = TVar (⟨ "f" ⟩ inHere)

  @0 id-arg : Term (mempty ▸ "B")
  id-arg = TLam "l" (TVar (⟨ "l" ⟩ inHere))

  @0 output : Type (mempty ▸ "B" ▸ "f")
  output = weakenType (subBindDrop subRefl) (higher levelType)

  @0 takes : Type (mempty ▸ "B") → Type (mempty ▸ "B")
  takes a = El (piSort (typeSort a) (typeSort output)) (TPi QOmega "f" a output)

  @0 before : Γ ⊢ TLam "f" id-body ∶ takes (higher levelType)
  before = TyLam TyTVar

  @0 after : Γ ⊢ TLam "f" id-body ∶ takes (higher (wrap levelType))
  after = TyConv before (CType CSortRefl (CTPi inner CTypeRefl))

  @0 argument : Γ ⊢ id-arg ∶ higher (wrap levelType)
  argument = TyConv (TyLam TyTVar) inner

  @0 higher-app : Γ ⊢ TApp (TLam "f" id-body) id-arg ∶ higher levelType
  higher-app = TyApp {x = "f"} {c = output} {q = QOmega} {b = higher (wrap levelType)}
    after argument

  module @0 Higher = B.At Γ id-body id-arg

  @0 higher-beta : Γ ⊢ id-arg ∶ higher levelType
  higher-beta = extract (runTCM (Higher.contract solver higher-app) (MkTCEnv (sing sig) (fuel 0))) tt

  @0 renamed-later : ∀ {@0 β} {σ : (mempty ▸ "B") ⇒ β} {Δ} →
    Equations σ Γ Δ → N.Free σ Γ Δ →
    Δ ⊢ substType σ right-type ≅ᵀ substType σ left-type
  renamed-later eq h = R.Rename.use (from-just-proof (R.Rename.portable neutral) tt) (eq , h)

  -- The unrestricted recognizer retains its conservative boundary.
  @0 still-restricted : found (R.portable neutral) → ⊥
  still-restricted ()
