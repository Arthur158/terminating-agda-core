{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.ConversionArguments using (same-name)

module Agda.Core.Metatheory.IndexCycle
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  variable
    @0 α : Scope Name
    @0 r : RScope Name
    @0 x : NameIn α
    @0 us : TermS α r
    @0 v : Term α

-- The search may find a different occurrence, especially when a later
-- direct field competes with a nested occurrence in an earlier field.
@0 Hit : ∀ {A : Set} → Maybe A → Set
Hit {A} m = Σ[ a ∈ A ] Just a ≡ m

private
  @0 skip : ∀ {y} (u : Term α) → Hit (findInTermS x us) →
    Hit (findInTermS x (y ↦ u ◂ us))
  skip {x = x} (TVar z) (p , eq) with decNamesIn x z
  ... | True ⟨ refl ⟩ = DirectInTermS , refl
  ... | False ⟨ _ ⟩ rewrite sym eq = RecInTermS p , refl
  skip (TDef _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TData _ _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TRec _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TDataCon _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TRecCon _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLam _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TApp _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TProj _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TCase _ _ _ _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TPi _ _ _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TSort _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLevel) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLZero) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLSuc _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLMax _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TPrimTy _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLit _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TLet _ _ _) (p , eq) rewrite sym eq = RecInTermS p , refl
  skip (TAnn _ _) (p , eq) rewrite sym eq = RecInTermS p , refl

  @0 direct-hit : InTermS (TVar x) us → Hit (findInTermS x us)
  direct-hit {x = x} DirectInTermS rewrite same-name {{globals}} {{sig}} x = DirectInTermS , refl
  direct-hit (RecInTermS {u = u} p) = skip u (direct-hit p)

  @0 present : ∀ {A B : Set} {m : Maybe A}
    {yes : (b : A) → @0 {{Just b ≡ m}} → Maybe B} {no : @0 {{Nothing ≡ m}} → Maybe B} →
    Hit m → (∀ b {{@0 p : Just b ≡ m}} → Hit (yes b {{p}})) → Hit (caseMaybe m yes no)
  present (_ , refl) h = h _ {{refl}}

  @0 search : ∀ {A B : Set} {m : Maybe A}
    {yes : (b : A) → @0 {{Just b ≡ m}} → Maybe B} {no : @0 {{Nothing ≡ m}} → Maybe B} →
    (∀ b {{@0 p : Just b ≡ m}} → Hit (yes b {{p}})) →
    (∀ {{@0 p : Nothing ≡ m}} → Hit (no {{p}})) → Hit (caseMaybe m yes no)
  search {m = Just b} h _ = h b {{refl}}
  search {m = Nothing} _ k = k {{refl}}

  @0 nested-hit : Hit (findCycle x v) → InTermS v us → Hit (findCycleInTermS x us)
  nested-hit hit DirectInTermS = present hit λ cp → (⟨ _ ⟩ (cp , DirectInTermS)) , refl
  nested-hit {x = x} hit (RecInTermS {u = u} p) = search {m = findCycle x u} (λ cp → (⟨ _ ⟩ (cp , DirectInTermS)) , refl)
    (present (nested-hit hit p) λ where (⟨ v ⟩ (cp , q)) → (⟨ v ⟩ (cp , RecInTermS q)) , refl)

@0 complete : CycleProof x v → Hit (findCycle x v)
complete (BasicCycle c p) = present (direct-hit p) λ q → BasicCycle c q , refl
complete {x = x} (SubCycle c {σ = us} cp p) = search {m = findInTermS x us} (λ q → BasicCycle c q , refl)
  (present (nested-hit (complete cp) p) λ where (⟨ _ ⟩ (cp′ , q)) → SubCycle c cp′ q , refl)

-- A failed search excludes exactly this constructor-only occurrence relation.
@0 failed : Nothing ≡ findCycle x v → CycleProof x v → ⊥
failed miss p with complete p
... | q , hit with trans hit (sym miss)
... | ()

@0 absent : (CycleProof x v → ⊥) → Nothing ≡ findCycle x v
absent {x = x} {v = v} no with findCycle x v
... | Nothing = refl
... | Just p = case no p of λ ()
