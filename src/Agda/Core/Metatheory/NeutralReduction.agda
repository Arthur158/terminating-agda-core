{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)

module Agda.Core.Metatheory.NeutralReduction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  -- A free variable or axiom stays stuck under any elimination stack.
  -- Unwinding that stack restores the same right-hand neutral term.
  @0 stuck : ∀ {@0 α} (Γ : Context α) {u v a} → Γ ⊢ u ~ v ∶ a → (s : Stack α)
    → Σ[ f ∈ Fuel ] reduceState Γ (sing sig) (MkState EnvNil v s) {{f}}
        ≡ Just (unStack s v)
  stuck Γ {v = v} (CNVar eq) s =
    More {{None}} , transport
      (λ b → reduceStep Γ (sing sig) (MkState EnvNil v s)
        (stepVarLet EnvNil s b) {{None}} ≡ Just (unStack s v))
      (sym eq) (cong Just (substTerm-id (singScope Γ) (unStack s v)))
  stuck Γ {v = v} (CNDef eq) s =
    More {{None}} , transport
      (λ b → reduceStep Γ (sing sig) (MkState EnvNil v s)
        (stepDefBody EnvNil s b) {{None}} ≡ Just (unStack s v))
      (sym eq) (cong Just (substTerm-id (singScope Γ) (unStack s v)))
  stuck Γ {v = TApp _ w} (CNApp n _ _) s with stuck Γ n (FApp w ∷ s)
  ... | f , p = More {{f}} , p
  stuck Γ {v = TProj _ x} (CNProj _ n _) s with stuck Γ n (FProj x ∷ s)
  ... | f , p = More {{f}} , p
  stuck Γ (CNCase d _ r _ bs _ m n _ _ _) s with stuck Γ n (FCase d r bs m ∷ s)
  ... | f , p = More {{f}} , p

@0 neutral : ∀ {@0 α} {Γ : Context α} {u v a} → Γ ⊢ u ~ v ∶ a → ReducesTo Γ v v
neutral {Γ = Γ} n with stuck Γ n []
... | f , p = ⟨ sing sig ⟩ (f ⟨ p ⟩)

-- The left spine uses its own arguments, branches and motive.
private
  @0 stuck-left : ∀ {@0 α} (Γ : Context α) {u v a} → Γ ⊢ u ~ v ∶ a → (s : Stack α)
    → Σ[ f ∈ Fuel ] reduceState Γ (sing sig) (MkState EnvNil u s) {{f}}
        ≡ Just (unStack s u)
  stuck-left Γ n@(CNVar _) s = stuck Γ n s
  stuck-left Γ n@(CNDef _) s = stuck Γ n s
  stuck-left Γ {u = TApp _ w} (CNApp n _ _) s with stuck-left Γ n (FApp w ∷ s)
  ... | f , p = More {{f}} , p
  stuck-left Γ {u = TProj _ x} (CNProj _ n _) s with stuck-left Γ n (FProj x ∷ s)
  ... | f , p = More {{f}} , p
  stuck-left Γ (CNCase d r _ bs _ m _ n _ _ _) s with stuck-left Γ n (FCase d r bs m ∷ s)
  ... | f , p = More {{f}} , p

@0 neutral-left : ∀ {@0 α} {Γ : Context α} {u v a} → Γ ⊢ u ~ v ∶ a → ReducesTo Γ u u
neutral-left {Γ = Γ} n with stuck-left Γ n []
... | f , p = ⟨ sing sig ⟩ (f ⟨ p ⟩)
