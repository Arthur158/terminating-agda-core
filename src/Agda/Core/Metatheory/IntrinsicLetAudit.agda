{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (ReducesTo)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets
open import Agda.Core.Metatheory.CoreSubjectReduction using (ConvTypeTerm-TPrimTy-eq)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.IntrinsicLetAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 prim-typed : ∀ {@0 α} {Γ : Context α} (p : PrimType) → Γ ⊢ⁱ TPrimTy p ∶ sortType levelSort
  prim-typed p = TyPrimTy p , 3 ,
    (TyType TyLZero , ((TyLevel , tt) , tt) ,
      (TyLSuc TyLZero , (TyLevel , tt) , (TyLevel , tt) , tt) ,
      (TyLZero , (TyLevel , tt) , tt)) , tt

  @0 text : ∀ {@0 α} {Γ : Context α} → Γ ⊢ⁱ TLit (LString []) ∶ El levelSort (TPrimTy PTString)
  text {Γ = Γ} with prim-typed {Γ = Γ} PTString
  ... | d , n , p = TyLit (LString []) , suc n , (d , p) , tt

opaque
  unfolding ScopeThings
  -- let A : Set = String in ("" : A)
  @0 ctx : Context (mempty ▸ "A")
  ctx = CtxLet CtxEmpty "A" (TPrimTy PTString) (sortType levelSort)

  @0 result : Type (mempty ▸ "A")
  result = El levelSort (TVar (⟨ "A" ⟩ inHere))

  @0 body : Stable ctx (TLit (LString [])) result
  body = alias {Γ = ctx} {w = "A"} inHere {TPrimTy PTString} {TLit (LString [])} {levelSort}
    refl refl tt (λ _ → text)

  @0 retained : ctx ⊢ⁱ TLit (LString []) ∶ result
  retained = now {Γ = ctx} {u = TLit (LString [])} {a = result} ok body
    where
    @0 ok : I.ContextOK ctx
    ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = I.formed (prim-typed {Γ = ctx} PTString)
    ok (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

  @0 contracted : CtxEmpty ⊢ⁱ TLit (LString []) ∶ El levelSort (TPrimTy PTString)
  contracted = zeta-closed {x = "A"} {rhs = TPrimTy PTString} {dom = sortType levelSort}
    {body = TLit (LString [])} {result} (prim-typed PTString) body

  -- Char lives in the same universe as String. Typing images alone
  -- therefore allows this assignment, but the let equation rules it out.
  @0 wrong : (mempty ▸ "A") ⇒ mempty
  wrong = SNil ▹ "A" ↦ TPrimTy PTChar

  @0 typed-only : I.Images wrong ctx CtxEmpty
  typed-only = I.let-image {x = "A"} {σ = SNil} {Γ = CtxEmpty} {Δ = CtxEmpty}
    {a = sortType levelSort} {v = TPrimTy PTString} I.empty (prim-typed PTChar)

  @0 rejected : Env wrong ctx CtxEmpty → ⊥
  rejected (_ , h) with h {w = "A"} inHere (TPrimTy PTString) refl
  ... | Left ()
  ... | Right ((_ ⟨ () ⟩) , _)

  @0 original : ctx ⊢ El levelSort (TPrimTy PTString) ≅ᵀ result
  original = alias-conversion {Γ = ctx} {w = "A"} inHere refl tt

  @0 lost : CtxEmpty ⊢ substType wrong (El levelSort (TPrimTy PTString)) ≅ᵀ substType wrong result → ⊥
  lost (CType _ c) with ConvTypeTerm-TPrimTy-eq c
  ... | ()

  -- let A = String; B = A in ("" : B). The second definition
  -- is a variable, so the stable-head-only rule cannot apply to it.
  @0 chain : Context ((mempty ▸ "A") ▸ "B")
  chain = CtxLet ctx "B" (TVar (⟨ "A" ⟩ inHere)) (sortType levelSort)

  @0 first : Term ((mempty ▸ "A") ▸ "B")
  first = TVar (⟨ "A" ⟩ (inThere inHere))

  @0 second : Type ((mempty ▸ "A") ▸ "B")
  second = El levelSort (TVar (⟨ "B" ⟩ inHere))

  @0 follows-first : ReducesTo chain first (TPrimTy PTString)
  follows-first = ⟨ sing sig ⟩ (More {{More {{None}}}} ⟨ refl ⟩)

  @0 chained : Stable chain (TLit (LString [])) second
  chained = computed-alias {Γ = chain} {w = "B"} inHere {first} {TLit (LString [])}
    {TPrimTy PTString} {levelSort} refl refl follows-first tt
    (alias {Γ = chain} {w = "A"} (inThere inHere) {TPrimTy PTString} {TLit (LString [])}
      {levelSort} refl refl tt (λ _ → text))

  @0 both-retained : chain ⊢ⁱ TLit (LString []) ∶ second
  both-retained = now {Γ = chain} {u = TLit (LString [])} {a = second} ok chained
    where
    @0 ok : I.ContextOK chain
    ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = I.formed (prim-typed {Γ = chain} PTString)
    ok (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) = I.formed (prim-typed {Γ = chain} PTString)
    ok (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

  @0 both-inlined : CtxEmpty ⊢ⁱ TLit (LString []) ∶ El levelSort (TPrimTy PTString)
  both-inlined = chained {σ = (SNil ▹ "A" ↦ TPrimTy PTString) ▹ "B" ↦ TPrimTy PTString}
    {Δ = CtxEmpty}
    (define {x = "B"} {σ = SNil ▹ "A" ↦ TPrimTy PTString} {Γ = ctx} {Δ = CtxEmpty}
      {a = sortType levelSort} {v = TVar (⟨ "A" ⟩ inHere)}
      (define {x = "A"} {σ = SNil} {Γ = CtxEmpty} {Δ = CtxEmpty}
        {a = sortType levelSort} {v = TPrimTy PTString} empty (prim-typed PTString))
      (prim-typed PTString))

  -- Under A = String and x : String, the annotation (x : A) uses
  -- the older let equation across an ordinary binder.
  @0 stringTy : ∀ {@0 α} → Type α
  stringTy = El levelSort (TPrimTy PTString)

  @0 inside : Context ((mempty ▸ "A") ▸ "x")
  inside = CtxExtend ctx "x" stringTy

  @0 outerTy : Type ((mempty ▸ "A") ▸ "x")
  outerTy = El levelSort (TVar (⟨ "A" ⟩ (inThere inHere)))

  @0 arg : Term ((mempty ▸ "A") ▸ "x")
  arg = TVar (⟨ "x" ⟩ inHere)

  @0 annotated : Stable inside (TAnn arg outerTy) outerTy
  annotated = annotate {Γ = inside} {u = arg} {a = outerTy}
    (λ _ → I.zero-level) (λ e → fst e {w = "A"} (inThere inHere))
    (alias {Γ = inside} {w = "A"} (inThere inHere) {TPrimTy PTString} {arg} {levelSort}
      refl refl tt (λ e → fst e {w = "x"} inHere))

  -- No restriction on the target context or the supplied String term.
  @0 apply-alias : ∀ {@0 α} {Δ : Context α} {t : Term α} →
    Δ ⊢ⁱ t ∶ stringTy → Δ ⊢ⁱ TAnn t stringTy ∶ stringTy
  apply-alias {Δ = Δ} {t} d =
    beta {x = "x"} {σ = SNil ▹ "A" ↦ TPrimTy PTString} {Γ = ctx} {Δ}
      {a = stringTy} {body = TAnn arg outerTy} {b = outerTy} {t}
      (define {x = "A"} {σ = SNil} {Γ = CtxEmpty} {Δ} {a = sortType levelSort}
        {v = TPrimTy PTString} empty (prim-typed PTString)) d annotated
