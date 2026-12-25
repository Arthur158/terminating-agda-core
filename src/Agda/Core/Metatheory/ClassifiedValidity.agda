{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl; CType; CSortRefl; CTRefl)
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.Metatheory.RecursiveValidity
open import Agda.Core.Metatheory.FormationObligations using (Rule; rule; plan; module Using)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
import Agda.Core.Metatheory.ConversionFormation as C
import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R
import Agda.Core.Metatheory.BodyFamilies as B

module Agda.Core.Metatheory.ClassifiedValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- Closed cases must actually rebuild Local with no argument other than
-- the recursively established premises. A tag alone cannot close a rule.
data Reason : Set where
  constant premise reflexivity structural-refl transfer substitution : Reason

data Gap : Set where
  context-lookup global-lookup domain-and-kind pi-kind data-kind record-kind
    data-parameters record-parameters application-image let-image
    cast-target motive-image projection-image : Gap

data Classification (d : Γ ⊢ u ∶ a) : Set₁ where
  closed : Reason → (@0 make : Premises Local d → Local d) → Classification d
  pending : Gap → Rule d → Classification d

@0 obligation : {d : Γ ⊢ u ∶ a} → Classification d → Rule d
obligation (closed _ make) = rule ⊤ (λ _ → tt) (λ _ → make)
obligation (pending _ r) = r

private
  @0 result : (d : Γ ⊢ u ∶ a) → Hidden d → Rule d
  result {Γ = Γ} {a = a} d h = rule (Formed Γ a) fst (λ w _ → w , h)

  @0 from-plan : (d : Γ ⊢ u ∶ a) → Rule.Need (plan d) → Premises Local d → Local d
  from-plan d = Rule.rebuild (plan d)

@0 classify : (d : Γ ⊢ u ∶ a) → Classification d
classify d@TyTVar = pending context-lookup (result d tt)
classify d@TyDef = pending global-lookup (result d tt)
classify d@(TyData _ _) = pending data-kind (plan d)
classify d@(TyRec _) = pending record-kind (plan d)
classify d@(TyDataCon _) = pending data-parameters (plan d)
classify d@(TyRecCon _) = pending record-parameters (plan d)
classify d@(TyLam _) = pending domain-and-kind (plan d)
classify d@(TyPi _ _ _ _) = pending pi-kind (plan d)
classify d@(TyCase _ _ _ _) = pending motive-image (result d tt)
classify d@(TyProj _ _ _) = pending projection-image (result d tt)
classify d@(TyType _) = closed premise (from-plan d tt)
classify d@(TyProp _) = closed premise (from-plan d tt)
classify d@(TySSet _) = closed premise (from-plan d tt)
classify d@TyInf = closed constant (from-plan d tt)
classify d@TyPropInf = closed constant (from-plan d tt)
classify d@TySSetInf = closed constant (from-plan d tt)
classify d@TyLevel = closed constant (from-plan d tt)
classify d@(TyPrimTy _) = closed constant (from-plan d tt)
classify TyLZero = closed constant (λ _ → level-type , tt)
classify (TyLSuc _) = closed constant (λ _ → level-type , tt)
classify (TyLMax _ _) = closed constant (λ _ → level-type , tt)
classify (TyLit l) = closed constant (λ _ → primitive-type (litType l) , tt)
classify d@(TyAnn _ _ _) = closed premise (from-plan d tt)
classify (TyConv _ CTypeRefl) = closed reflexivity (λ p → fst (fst p) , tt)
classify (TyConv _ (CType CSortRefl CTRefl)) = closed structural-refl (λ p → fst (fst p) , tt)
classify d@(TyConv _ cv) with C.plan cv
... | Just r = closed transfer (λ p → C.here r (fst (fst p)) , tt)
... | Nothing = pending cast-target (result d tt)
classify d@(TyApp {c = c} f t) with R.from-premises A.argument t c (B.codomain f)
... | Just make = closed substitution (λ p → make (t , build-term t (snd p)) , tt)
... | Nothing = pending application-image (result d tt)
classify d@(TyLet {b = c} t b) with R.from-premises A.binding t c (B.body b)
... | Just make = closed substitution (λ p → make (t , build-term t (fst p)) , tt)
... | Nothing = pending let-image (result d tt)

@0 classified : (d : Γ ⊢ u ∶ a) → Rule d
classified d = obligation (classify d)

open module @0 Audit = Using classified public
