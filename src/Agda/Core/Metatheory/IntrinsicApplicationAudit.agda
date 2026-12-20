{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; now; empty; define)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-kind; level-type; sort-formed)
open import Agda.Core.Metatheory.CheckerCoverage using (attach; attach-pi)
open import Agda.Core.Metatheory.ReductionSubst using (equations)
import Agda.Core.Metatheory.StructuralSubstitution as S
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicApplicationAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 cod : ∀ {@0 α} → Type (α ▸ "l")
  cod = sortType (STyp (TVar (⟨ "l" ⟩ inHere)))

  @0 fn : ∀ {@0 α} → Type α
  fn = El (SInf 0) (TPi QOmega "l" levelType cod)

  @0 ctx : Context (mempty ▸ "f")
  ctx = CtxExtend CtxEmpty "f" fn

  @0 raw : ctx ⊢ TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero) ∶ sortType (STyp (TLSuc TLZero))
  raw = TyApp {x = "l"} {c = cod} {q = QOmega} {b = levelType} TyTVar (TyLSuc TyLZero)

  @0 supported : S.Supports 3 raw
  supported = tt , tt , refl , λ e → let (d , n , p) = fst e {w = "l"} inHere in n , d , p

  @0 annTy : ∀ {@0 α} → Type α
  annTy = El levelSort (TAnn TLevel (sortType levelSort))

  @0 casted : CtxEmpty ⊢ TLZero ∶ annTy
  casted = TyConv TyLZero (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩)) CTRefl))

  @0 converted : CtxEmpty ⊢ⁱ TLZero ∶ annTy
  converted = S.derive 4 casted (tt , (tt , tt , tt) , tt , TyAnn (TyLSuc TyLZero) (TyType TyLZero) TyLevel , tt , tt , tt) empty

  -- Instantiate the theorem in a genuinely inhabited substitution
  -- environment. The result universe depends on the argument.
  @0 ok : I.ContextOK ctx
  ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let (n , p) = attach {Γ = ctx} TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
        (c , m , q) = I.set-at {Γ = ctx , "l" ∶ levelType}
          (I.variable-at (⟨ "l" ⟩ inHere) level-type)
        t = TyPi {x = "l"} {q = QOmega} TyLZero (TyLSuc TyTVar) TyLevel c
        (k , h) = attach-pi {Γ = ctx} {x = "l"} {q = QOmega}
          TyLZero (TyLSuc TyTVar) TyLevel c
          (1 , (TyLevel , tt) , tt) (2 , (TyLevel , tt) , (TyLevel , tt) , tt)
          (n , p) (m , q) (0 , tt)
    in k , t , h
  ok (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  @0 applied : ctx ⊢ⁱ TApp (TVar (⟨ "f" ⟩ inHere)) (TLSuc TLZero) ∶ sortType (STyp (TLSuc TLZero))
  applied = now ok (S.derive 3 raw supported)

  -- The left reduction uses a let equation. The right removes an annotation.
  @0 local : Context (mempty ▸ "A")
  local = CtxLet CtxEmpty "A" TLevel (sortType levelSort)

  @0 both : local ⊢ El levelSort (TVar (⟨ "A" ⟩ inHere)) ≅ᵀ annTy
  both = CType CSortRefl (CTRedL (⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩))
          (CTRedR (⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩)) CTRefl))

  @0 inlined : CtxEmpty ⊢ levelType ≅ᵀ annTy
  inlined = C.types (equations (snd (define {x = "A"} {σ = SNil} {Γ = CtxEmpty} {Δ = CtxEmpty} {a = sortType levelSort} {v = TLevel}
    empty (TyLevel , attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt)))) both
    (tt , tt , tt , tt)

  -- A stuck variable need not remain stuck after substitution.
  @0 stuck : ctx ⊢ TAnn (TVar (⟨ "f" ⟩ inHere)) fn ≅ᵀᵐ TVar (⟨ "f" ⟩ inHere)
  stuck = CTRedL (⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩)) CTRefl

  @0 outside : C.HeadsOK stuck → ⊥
  outside (() , _)
