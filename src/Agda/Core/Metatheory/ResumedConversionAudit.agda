{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
open import Agda.Core.Metatheory.IntrinsicLets using (Stable; empty)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Level)
import Agda.Core.Metatheory.StructuralSubstitution as S
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionSubst using (Equations; equations; IsStableWHNF)
open import Agda.Core.Metatheory.ResumedConversion

module Agda.Core.Metatheory.ResumedConversionAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 fn : ∀ {@0 α} → Type α
  fn = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "x" levelType levelType)

  @0 ctx : Context (mempty ▸ "f")
  ctx = CtxExtend CtxEmpty "f" fn

  @0 f annotated plain : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)
  annotated = TApp (TAnn f fn) TLZero
  plain = TApp f TLZero

  @0 typed : ctx ⊢ plain ∶ levelType
  typed = TyApp {x = "x"} {c = levelType} {q = QOmega} {b = levelType} TyTVar TyLZero

  @0 ident : Term mempty
  ident = TLam "x" (TVar (⟨ "x" ⟩ inHere))

  @0 image-typed : CtxEmpty ⊢ ident ∶ fn
  image-typed = TyLam {a = levelType} {b = levelType} TyTVar

  @0 inst : (mempty ▸ "f") ⇒ mempty
  inst = SNil ▹ "f" ↦ ident

  @0 law : Equations inst ctx CtxEmpty
  law = equations λ where
    (Zero ⟨ IsZero refl ⟩) _ ()
    (Suc _ ⟨ IsSuc () ⟩)

  -- The source stops on f with the argument still pending.
  @0 old : ReducesTo ctx annotated plain
  old = ⟨ sing sig ⟩ (More {{More {{More {{None}}}}}} ⟨ refl ⟩)

  @0 unstable : IsStableWHNF plain → ⊥
  unstable ()

  @0 pending : Path ctx (sing sig) (makeState annotated) (MkState EnvNil f (FApp TLZero ∷ []))
  pending = next refl (next refl done)

  @0 beta-run : ReducesTo CtxEmpty (substTerm inst plain) TLZero
  beta-run = ⟨ sing sig ⟩ (More {{More {{More {{More {{None}}}}}}}} ⟨ refl ⟩)

  @0 finished : ReducesTo CtxEmpty (substTerm inst annotated) TLZero
  finished = resume law pending beta-run

  @0 joined : Join CtxEmpty (substTerm inst annotated) (substTerm inst plain)
  joined = resumed law pending beta-run

  @0 converted : CtxEmpty ⊢ substTerm inst annotated ≅ substTerm inst plain ∶ levelType
  converted = terms joined

  @0 sorts : CtxEmpty ⊢ STyp (substTerm inst annotated) ≅ˢ STyp (substTerm inst plain)
  sorts = set-sort joined

  -- Both paths now enter the same nonempty environment. The local
  -- binding supplies the argument consumed by the new lambda.
  @0 local₁ local₂ : Term (mempty ▸ "f")
  local₁ = TLet "y" TLZero (TApp (TVar (⟨ "f" ⟩ (inThere inHere))) (TVar (⟨ "y" ⟩ inHere)))
  local₂ = TAnn local₁ levelType

  @0 closure : State (mempty ▸ "f")
  closure = MkState (EnvCons EnvNil "y" TLZero) (TVar (⟨ "f" ⟩ (inThere inHere)))
    (FApp (TVar (⟨ "y" ⟩ inHere)) ∷ [])

  @0 path₁ : Path ctx (sing sig) (makeState local₁) closure
  path₁ = next refl (next refl done)

  @0 path₂ : Path ctx (sing sig) (makeState local₂) closure
  path₂ = next refl path₁

  @0 local-run : ReducesTo CtxEmpty (substTerm inst local₁) TLZero
  local-run = ⟨ sing sig ⟩ (More {{More {{More {{More {{More {{More {{None}}}}}}}}}}}} ⟨ refl ⟩)

  @0 other-run : ReducesTo CtxEmpty (substTerm inst local₂) TLZero
  other-run = share law path₁ path₂ local-run

  @0 local-conversion : CtxEmpty ⊢ substTerm inst local₁ ≅ substTerm inst local₂ ∶ levelType
  local-conversion = terms (shared law path₁ path₂ local-run)

  -- No paths or equation witnesses are supplied to this proof.
  @0 automatic : CtxEmpty ⊢ substTerm inst plain ≅ substTerm inst annotated ∶ levelType
  automatic = terms (close inst comparison beta-run)
    where
    @0 comparison : Chain plain annotated
    comparison = link (app (annR same))

  @0 expanded : Term (mempty ▸ "f")
  expanded = TApp (TLam "y" (TApp (TVar (⟨ "f" ⟩ (inThere inHere))) (TVar (⟨ "y" ⟩ inHere)))) TLZero

  @0 route : Chain local₂ expanded
  route = via {v = local₁} (link (annL same)) (flip-link (link (beta same)))

  @0 expanded-run : ReducesTo CtxEmpty (substTerm inst expanded) TLZero
  expanded-run = run-chain {σ = inst} route other-run

  @0 round-trip : ReducesTo CtxEmpty (substTerm inst local₂) TLZero
  round-trip = reverse-chain {σ = inst} route expanded-run

  -- Obtain an intrinsic cast uniformly, without assuming that either
  -- comparison or termination is available in the target context.
  @0 wrapped : ∀ {@0 α} → Type α
  wrapped = El levelSort (TAnn TLevel (sortType levelSort))

  @0 uniform : ∀ {@0 α} {Γ : Context α} → Stable Γ TLZero wrapped
  uniform {Γ = Γ} = stable-cast {Γ = Γ} {s = levelSort} {t = levelSort}
    {u = TLevel} {v = TAnn TLevel (sortType levelSort)} {a = TLZero}
    CSortRefl tt (link (annR same)) (ready {Γ = Γ} ReducesTo-refl-Level tt)
    (S.derive {Γ = Γ} 1 TyLZero tt)
    (S.form {Γ = Γ} {a = wrapped} 3 (tt , TyAnn (TyLSuc TyLZero) (TyType TyLZero) TyLevel , tt , tt , tt))

  @0 actual : CtxEmpty ⊢ⁱ TLZero ∶ wrapped
  actual = uniform {Γ = CtxEmpty} empty
