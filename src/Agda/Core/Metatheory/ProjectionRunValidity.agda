{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; successor; maximum-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; sort-formed)
open import Agda.Core.Metatheory.WorkerFormation using (to-kind)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.LevelFamilies as L

module Agda.Core.Metatheory.ProjectionRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

-- All types are the actual telescope lookups with eta projections
-- substituted. The finite dependency tree rules out circular evidence.
module Fields {@0 α} (Γ : Context α) (rn : NameRec) (s : Sort α)
  (ps : TermS α (recParScope rn)) (u : Term α)
  (fs : Singleton (recFieldScope rn)) where

  @0 field-type : NameProj rn → Type α
  field-type = projectionType Γ (etaProjTermS fs (TProj {rn = rn} u)) (sigRecs sig rn) ps

  @0 Allowed : NameProj rn → Set
  Allowed f = propProjOk s (typeSort (field-type f)) ≡ True

  data FieldLevel : Term α → Set where
    ambient : ∀ {l} → L.Expr Γ l → FieldLevel l
    projected : (f : NameProj rn) → Allowed f → field-type f ≡ levelType → FieldLevel (TProj u f)
    up : ∀ {l} → FieldLevel l → FieldLevel (TLSuc l)
    mx : ∀ {l k} → FieldLevel l → FieldLevel k → FieldLevel (TLMax l k)

  data Shape : Type α → Set where
    levels : Shape levelType
    field-sort : ∀ {k} → FieldLevel (annotationLevel k) → Shape (sortType k)
    element : ∀ {k} (f : NameProj rn) → Allowed f → field-type f ≡ sortType k →
      FieldLevel (annotationLevel k) → Shape (El k (TProj u f))

  module From (t : Γ ⊢ u ∶ El s (TRec rn ps)) (cert : Certified t) where
    @0 project : (f : NameProj rn) (ok : Allowed f) → Formed Γ (field-type f) →
      Certified (TyProj {projFunc = f} fs ok t)
    project f ok wf = attach (TyProj {projFunc = f} fs ok t) wf (fst cert) (snd cert)

    @0 use : ∀ {a} (f : NameProj rn) → Allowed f → field-type f ≡ a →
      Formed Γ a → Γ ⊢ⁱ TProj u f ∶ a
    use f ok refl wf = TyProj fs ok t , project f ok wf

    @0 typed-index : ∀ {l} → FieldLevel l → Γ ⊢ⁱ l ∶ levelType
    typed-index (ambient p) = L.typed p
    typed-index (projected f ok eq) = use f ok eq level-type
    typed-index (up p) = successor (typed-index p)
    typed-index (mx p q) = maximum-level (typed-index p) (typed-index q)

    @0 form : ∀ {a} → Shape a → Formed Γ a
    form levels = level-type
    form (field-sort {k} p) = sort-formed {s = k} (to-kind k (typed-index p))
    form (element {k} f ok eq p) =
      let d , n , h = use f ok eq (sort-formed {s = k} (to-kind k (typed-index p)))
      in n , d , h

    @0 certify : (f : NameProj rn) (ok : Allowed f) → Shape (field-type f) →
      Certified (TyProj {projFunc = f} fs ok t)
    certify f ok h = project f ok (form h)
