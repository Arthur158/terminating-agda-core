{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.GlobalEntryLookup (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = SC.buildGlobals rs
  open module @0 G = Globals ig

  @0 split : ∀ {A B C : Set} (k : A → B → C) (x : Either String A) (y : Either String B) {z} →
    (k <$> x <*> y) ≡ Right z →
    Σ[ a ∈ A ] (Σ[ b ∈ B ] ((x ≡ Right a) × ((y ≡ Right b) × (k a b ≡ z))))
  split k (Left _) _ ()
  split k (Right _) (Left _) ()
  split k (Right a) (Right b) refl = a , b , refl , refl , refl

  @0 step : ∀ {A B : Set} (x : Either String A) {k : A → Either String B} {z} →
    (x >>= k) ≡ Right z → Σ[ a ∈ A ] ((x ≡ Right a) × (k a ≡ Right z))
  step (Left _) ()
  step (Right a) e = a , refl , e

  @0 unique : ∀ {A : Set} {x y : A} → Right {a = String} x ≡ Right y → x ≡ y
  unique refl = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings

  @0 data-at : {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameData)
    {t : DataTab α f} → buildDataTab s f scopeCheckDataEntry ≡ Right t →
    (i : NameIn α) → scopeCheckDataEntry (f i) ≡ Right (lookupDataTab t i)
  data-at (sing []) _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
  data-at (sing (Erased x ∷ s)) f eq i with
    split DTCons (scopeCheckDataEntry (f (⟨ x ⟩ inHere)))
      (buildDataTab (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) scopeCheckDataEntry) eq
  data-at (sing (Erased x ∷ s)) f eq (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩))
    | a , b , h , j , refl = h
  data-at (sing (Erased x ∷ s)) f eq (⟨ y ⟩ (Suc n ⟨ IsSuc l ⟩))
    | a , b , h , j , refl =
      data-at (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) j (⟨ y ⟩ (n ⟨ l ⟩))

  @0 rec-at : {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameRec)
    {t : RecTab α f} → buildRecTab s f scopeCheckRecEntry ≡ Right t →
    (i : NameIn α) → scopeCheckRecEntry (f i) ≡ Right (lookupRecTab t i)
  rec-at (sing []) _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
  rec-at (sing (Erased x ∷ s)) f eq i with
    split RTCons (scopeCheckRecEntry (f (⟨ x ⟩ inHere)))
      (buildRecTab (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) scopeCheckRecEntry) eq
  rec-at (sing (Erased x ∷ s)) f eq (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩))
    | a , b , h , j , refl = h
  rec-at (sing (Erased x ∷ s)) f eq (⟨ y ⟩ (Suc n ⟨ IsSuc l ⟩))
    | a , b , h , j , refl =
      rec-at (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) j (⟨ y ⟩ (n ⟨ l ⟩))

  @0 con-at : (d : NameData) {@0 α : RScope Name} (s : Singleton α) (f : NameInR α → NameDataCon d)
    {t : ConTab d α f} → buildConTab d s f (scopeCheckConEntry d) ≡ Right t →
    (i : NameInR α) → scopeCheckConEntry d (f i) ≡ Right (lookupConTab t i)
  con-at d (sing []) _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
  con-at d (sing (Erased x ∷ s)) f eq i with
    split CTCons (scopeCheckConEntry d (f (⟨ x ⟩ inRHere)))
      (buildConTab d (sing s) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) (scopeCheckConEntry d)) eq
  con-at d (sing (Erased x ∷ s)) f eq (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))
    | a , b , h , j , refl = h
  con-at d (sing (Erased x ∷ s)) f eq (⟨ y ⟩ (Suc n ⟨ IsSucR l ⟩))
    | a , b , h , j , refl =
      con-at d (sing s) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) j (⟨ y ⟩ (n ⟨ l ⟩))

  @0 all-at : {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameData)
    {t : AllConTab α f} → buildAllConTab s f  ≡ Right t →
    (i : NameIn α) → buildConTab (f i) (singDataCons (f i)) id (scopeCheckConEntry (f i)) ≡ Right (lookupAllConTab t i)
  all-at (sing []) _ _ (⟨ _ ⟩ (_ ⟨ () ⟩))
  all-at (sing (Erased x ∷ s)) f eq i with
    split ACTCons (buildConTab (f (⟨ x ⟩ inHere)) (singDataCons (f (⟨ x ⟩ inHere))) id (scopeCheckConEntry (f (⟨ x ⟩ inHere))))
      (buildAllConTab (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) ) eq
  all-at (sing (Erased x ∷ s)) f eq (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩))
    | a , b , h , j , refl = h
  all-at (sing (Erased x ∷ s)) f eq (⟨ y ⟩ (Suc n ⟨ IsSuc l ⟩))
    | a , b , h , j , refl =
      all-at (sing s) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) j (⟨ y ⟩ (n ⟨ l ⟩))

  @0 entries : ∀ {sig} → scopeCheckSignature ≡ Right sig →
    ((d : NameData) → scopeCheckDataEntry d ≡ Right (sigData sig d)) ×
    (((d : NameData) (c : NameDataCon d) → scopeCheckConEntry d c ≡ Right (sigCons sig d c)) ×
     ((n : NameRec) → scopeCheckRecEntry n ≡ Right (sigRecs sig n)))
  entries eq with step (buildDefTab singDefScope scopeCheckDefEntry) eq
  ... | _ , _ , e₁ with step (buildDataTab singDataScope id scopeCheckDataEntry) e₁
  ...   | dt , hd , e₂ with step (buildAllConTab singDataScope id) e₂
  ...     | ct , hc , e₃ with step (buildRecTab singRecScope id scopeCheckRecEntry) e₃
  ...       | rt , hr , e₄ with unique e₄
  ...         | refl = data-at singDataScope id hd ,
    (λ d → con-at d (singDataCons d) id (all-at singDataScope id hc d)) ,
    rec-at singRecScope id hr
