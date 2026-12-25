{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Metatheory.FreshDefinition using (prefix)
open import Agda.Core.Metatheory.InstalledDefinition using (last-slot)
open import Agda.Core.Metatheory.RawSignatureExtension using (Slot; embed)
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.InstalledTable where

opaque
  unfolding ScopeThings SC.listToScope last-slot embed
  private
    @0 shift : ∀ {xs} (x : RawDefEntry) → Slot xs → Slot (x ∷ xs)
    shift x (⟨ y ⟩ (i ⟨ h ⟩)) = ⟨ y ⟩ (Suc i ⟨ IsSuc h ⟩)

    @0 shift-last : ∀ x xs e →
      shift x (last-slot xs e) ≡ last-slot (x ∷ xs) e
    shift-last x xs e with last-slot xs e
    ... | ⟨ y ⟩ (i ⟨ h ⟩) = refl

    @0 shift-old : ∀ x xs e (i : Slot xs) →
      shift x (embed (prefix xs e) i) ≡ embed (prefix (x ∷ xs) e) (shift x i)
    shift-old x xs e (⟨ y ⟩ (i ⟨ h ⟩)) with embed (prefix xs e) (⟨ y ⟩ (i ⟨ h ⟩))
    ... | ⟨ z ⟩ (j ⟨ k ⟩) = refl

  -- A dependent eliminator for the extended table, including clients
  -- whose propositions mention the exact slot used for lookup.
  @0 cover : ∀ xs e (P : @0 Slot (xs ++ (e ∷ [])) → Set) →
    ((i : Slot xs) → P (embed (prefix xs e) i)) →
    P (last-slot xs e) → (j : Slot (xs ++ (e ∷ []))) → P j
  cover [] e P prior added (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = added
  cover [] e P prior added (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))
  cover (x ∷ xs) e P prior added (⟨ y ⟩ (Zero ⟨ IsZero eq ⟩)) =
    prior (⟨ y ⟩ (Zero ⟨ IsZero eq ⟩))
  cover (x ∷ xs) e P prior added (⟨ y ⟩ (Suc i ⟨ IsSuc h ⟩)) =
    cover xs e (λ k → P (shift x k))
      (λ k → subst0 P (sym (shift-old x xs e k)) (prior (shift x k)))
      (subst0 P (sym (shift-last x xs e)) added) (⟨ y ⟩ (i ⟨ h ⟩))
