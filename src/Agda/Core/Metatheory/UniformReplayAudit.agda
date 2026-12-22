{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig)
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.LocalSubstitutionAudit using (dependent; A; annotated; code; computing)
open import Agda.Core.Metatheory.UniformReplay
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.DeclarationFamilies as D
import Agda.Core.Metatheory.ResumedConversion as R

module Agda.Core.Metatheory.UniformReplayAudit where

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
  unfolding ScopeThings RScope extScope subExtScope subToSubst dependent A annotated code computing

  @0 x : Term (mempty ▸ "A" ▸ "v")
  x = TVar (⟨ "v" ⟩ inHere)

  @0 source : dependent ⊢ x ∶ El levelSort A
  source = TyTVar

  @0 comparison : dependent ⊢ A ≅ᵀᵐ unType (annotated A)
  comparison = CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl

  @0 pending : Under dependent A x (annotated A)
  pending = snd (snd (require-present (prepare source CSortRefl comparison) tt))

  @0 conditional : R.Ready dependent A → L.Stable dependent x (annotated A)
  conditional = discharge {Γ = dependent} {t = A} {a = x} {b = annotated A} pending

  @0 ann : CtxEmpty ⊢ code ∶ sortType levelSort
  ann = TyAnn (TyLSuc TyLZero) (TyType TyLZero) TyLevel

  @0 typed-zero : CtxEmpty ⊢ TLZero ∶ annotated TLevel
  typed-zero = TyConv TyLZero (CType CSortRefl (CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl))

  @0 extend-images : ∀ {@0 β} {τ : mempty ⇒ β} {Δ} → L.Env τ CtxEmpty Δ →
    L.Env (composeSubst computing τ) dependent Δ
  extend-images e = L.extend {x = "v"} {Γ = CtxExtend CtxEmpty "A" (sortType levelSort)}
    {a = El levelSort (TVar (⟨ "A" ⟩ inHere))}
    (L.extend {x = "A"} {Γ = CtxEmpty} {a = sortType levelSort} L.empty
      (D.Persistent.typing (require-present (D.structural ann) tt) e))
    (D.Persistent.typing (require-present (D.structural typed-zero) tt) e)

  @0 specialized : Under CtxEmpty code TLZero (annotated code)
  specialized = specialize {σ = computing} {Γ = dependent} {CtxEmpty} {A} {x} {annotated A}
    (snd (extend-images {τ = SNil} {Δ = CtxEmpty} L.empty)) (L.necessary {σ = computing} {Γ = dependent} {CtxEmpty} extend-images) pending

  @0 stable : L.Stable CtxEmpty TLZero (annotated code)
  stable = discharge {Γ = CtxEmpty} {t = code} {a = TLZero} {b = annotated code} specialized
    (R.ready {Γ = CtxEmpty} {u = code} {w = TLevel} (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) tt)

  @0 actual : CtxEmpty ⊢ⁱ TLZero ∶ annotated code
  actual = stable L.empty

  -- Erasing the annotation gives exactly the same pivot as before.
  -- The target checker must still reject a type used as a level.
  @0 bad : dependent ⊢ A ≅ᵀᵐ TAnn A levelType
  bad = CTRedR (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl

  @0 rejected : present (prepare source CSortRefl bad) → ⊥
  rejected ()

  @0 backwards : dependent ⊢ unType (annotated A) ≅ᵀᵐ A
  backwards = CTRedL (⟨ sing sig ⟩ (fuel 2 ⟨ refl ⟩)) CTRefl

  @0 nested : dependent ⊢ x ∶ annotated A
  nested = TyConv (TyConv (TyConv source (CType CSortRefl comparison))
    (CType CSortRefl backwards)) (CType CSortRefl comparison)

  @0 one-run : Under dependent A x (annotated A)
  one-run = snd (snd (require-present (recover nested) tt))

  @0 wrong-universe : present (formation nested (El (SInf 0) A)) → ⊥
  wrong-universe ()

  @0 nested-bad : present (recover (TyConv (TyConv
    (TyConv source (CType CSortRefl comparison)) (CType CSortRefl backwards))
    (CType CSortRefl bad))) → ⊥
  nested-bad ()

  -- The second comparison stops at the annotation itself. The first
  -- one exposed A, and the chain still needs only the run of A.
  @0 different : dependent ⊢ x ∶ annotated A
  different = TyConv (TyConv source (CType CSortRefl comparison)) (CType CSortRefl CTRefl)

  @0 shared : Under dependent A x (annotated A)
  shared = snd (snd (require-present (recover different) tt))
