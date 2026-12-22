{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.EquationInspection using (inspect-types)
open import Agda.Core.Metatheory.ConversionFormation using (rise)
import Agda.Core.Metatheory.DeclarationFamilies as D
import Agda.Core.Metatheory.BodyFamilies as B
import Agda.Core.Metatheory.IntrinsicApplicationAudit as A
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.IntrinsicLets as L

module Agda.Core.Metatheory.CastFamiliesAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

  @0 present : ∀ {P : Set} → Maybe P → Set
  present (Just _) = ⊤
  present Nothing = ⊥

  @0 require-present : ∀ {P : Set} (r : Maybe P) → present r → P
  require-present (Just p) _ = p

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst A.ctx A.fn A.cod A.raw A.casted A.annTy A.stuck

  -- This used to need a manually constructed structural support proof.
  @0 automatic : L.Stable CtxEmpty TLZero A.annTy
  automatic = B.Persistent.typing (require-present (B.derive A.casted) tt)

  @0 actual : CtxEmpty ⊢ⁱ TLZero ∶ A.annTy
  actual = automatic L.empty

  @0 shallow : present (D.structural-at 2 A.casted) → ⊥
  shallow ()

  @0 universes : A.ctx ⊢ levelSort ≅ˢ STyp (TLMax TLZero TLZero)
  universes = CSortTyp LLZero (LLMaxL LLZero LLZero)

  @0 shifted : Sort (mempty ▸ "f")
  shifted = STyp (TLSuc (TLMax TLZero TLZero))

  @0 open-cast : A.ctx ⊢ TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero) ∶ sortType shifted
  open-cast = TyConv A.raw (CType (rise (rise universes)) (CTSort (rise universes)))

  @0 open-stable : L.Stable A.ctx (TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero)) (sortType shifted)
  open-stable = B.Persistent.typing (require-present (B.derive open-cast) tt)

  @0 nested : A.ctx ⊢ TLet "X" (TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero))
    (TVar (⟨ "X" ⟩ inHere)) ∶ sortType shifted
  nested = TyLet {a = sortType shifted} {b = weakenType (subBindDrop subRefl) (sortType shifted)}
    open-cast TyTVar

  @0 family : present (B.body nested)
  family = tt

  -- Erasing a bad annotation reduces to the same head as A.annTy.
  -- The comparison transports, but the target cannot be formed.
  @0 bad : Type mempty
  bad = El levelSort (TAnn TLevel levelType)

  @0 comparison : CtxEmpty ⊢ levelType ≅ᵀ bad
  comparison = CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) CTRefl)

  @0 transportable : present (inspect-types comparison)
  transportable = tt

  @0 invalid : present (B.derive (TyConv TyLZero comparison)) → ⊥
  invalid ()

  @0 stuck-reduct : present (inspect-types (CType {sa = levelSort} CSortRefl A.stuck)) → ⊥
  stuck-reduct ()

  -- Here substitution actually changes both sides of the comparison.
  @0 Γ : Context (mempty ▸ "l")
  Γ = CtxExtend CtxEmpty "l" levelType

  @0 l : Term (mempty ▸ "l")
  l = TVar (⟨ "l" ⟩ inHere)

  @0 grow : Γ ⊢ STyp l ≅ˢ STyp (TLMax l TLZero)
  grow = CSortTyp (LLMaxR1 LLRefl) (LLMaxL LLRefl LLZero)

  @0 dependent : Γ ⊢ TSort (STyp l) ∶ sortType (STyp (TLSuc (TLMax l TLZero)))
  dependent = TyConv (TyType TyTVar) (CType (rise (rise grow)) (CTSort (rise grow)))

  @0 replace : ∀ {@0 α} {Δ : Context α} {v} → Δ ⊢ⁱ v ∶ levelType →
    Δ ⊢ⁱ TSort (STyp v) ∶ sortType (STyp (TLSuc (TLMax v TLZero)))
  replace {Δ = Δ} {v} arg = B.Persistent.typing (require-present (B.derive dependent) tt)
    (L.extend {x = "l"} {σ = SNil} {Γ = CtxEmpty} {Δ} {levelType} {v} L.empty arg)

  @0 substituted : CtxEmpty ⊢ⁱ TSort (STyp (TLSuc TLZero)) ∶
    sortType (STyp (TLSuc (TLMax (TLSuc TLZero) TLZero)))
  substituted = replace (I.successor I.zero-level)

  -- The level syntax alone cannot certify annotations. Both levels
  -- reduce to zero but only one has a stable typing.
  @0 annotated : Type mempty → Sort mempty
  annotated a = STyp (TAnn TLZero a)

  @0 shifts : ∀ a → CtxEmpty ⊢ levelSort ≅ˢ annotated a
  shifts a = CSortTyp LLZero (LLRedL (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) LLZero)

  @0 changed : ∀ a → CtxEmpty ⊢ TLevel ∶ sortType (annotated a)
  changed a = TyConv TyLevel (CType (rise (shifts a)) (CTSort (shifts a)))

  @0 computed : present (B.derive (changed levelType))
  computed = tt

  @0 rejected : present (B.derive (changed (sortType levelSort))) → ⊥
  rejected ()
