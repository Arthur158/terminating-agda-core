{-# OPTIONS --erasure #-}

-- Independent routes from Core observations to observations of the actual
-- erased table. Neither uses typing inversion, subject reduction or conversion.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.Rules.Erasure
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.QuantityPolicy using (policy)
open import Agda.Core.Metatheory.ErasureCorrectness
open import Agda.Core.Metatheory.ObservableCorrectness

module Agda.Core.Metatheory.ErasureCertificate
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

-- A structural certificate relates definition bodies before evaluation.
-- The simulation theorem handles recursion without any evaluation bound.
@0 Structural : ESignature → Set
Structural es = ∀ f → QDefErased pureQttSpec f (es f)

-- A box cannot simulate a constructor or a record, even when it has
-- fields. ErasableSpec itself only excludes nullary constructors.
module Simulation
  (spec : ErasableSpec)
  (noCon : ∀ {d} {c : NameDataCon d} {us : TermS mempty (dataFieldScope c)}
     → ErasableSpec.IsErasable spec (TDataCon {d = d} c us) → ⊥)
  (noRec : ∀ {rn} {us : TermS mempty (recFieldScope rn)}
     → ErasableSpec.IsErasable spec (TRecCon rn us) → ⊥) where

  mutual
    @0 structural-sound : ∀ {es u e ov} → (∀ f → QDefErased spec f (es f))
      → QErases spec QEEmpty u e → EvalCObs u ov → EvalEObs es e ov
    structural-sound _ _ OCErased = OEErased
    structural-sound h er (OCLit ev) with QErases-sim h ev er
    ... | _ , ev' , QELit _ = OELit ev'
    ... | _ , _ , QEBox p = ⊥-elim (ErasableSpec.erasable-not-lit spec p)
    structural-sound h er (OCCon c _ ev args) with QErases-sim h ev er
    ... | _ , ev' , QEDataCon _ _ fields = OECon ev' (structural-fields h fields args)
    ... | _ , _ , QEBox p = ⊥-elim (noCon p)
    structural-sound h er (OCRec rn _ ev args) with QErases-sim h ev er
    ... | _ , ev' , QERecCon _ fields = OERec ev' (structural-fields h fields args)
    ... | _ , _ , QEBox p = ⊥-elim (noRec p)

    @0 structural-fields : ∀ {@0 r} {es qs} {us : TermS mempty r} {xs ovs} → (∀ f → QDefErased spec f (es f))
      → QErasesTermS spec QEEmpty qs us xs → EvalCObsS qs us ovs → EvalEObsList es xs ovs
    structural-fields h QENil OCSNil = OENil
    structural-fields h (QECons er ers) (OCSConsΩ o os) =
      OECons (structural-sound h er o) (structural-fields h ers os)
    structural-fields h (QECons0 ers) (OCSCons0 os) =
      OECons OEErased (structural-fields h ers os)

-- Certificates cover every entry in the table and contain no target
-- evaluation premise. The first form is derived by the checker below.
data Certificate (es : ESignature) : Set where
  structural : Structural es → Certificate es
  byUsage : (∀ f → QDefErased policy f (es f)) → Certificate es

@0 certificate-sound : ∀ {es f ov} → Certificate es → getDefQty sig f ≡ QOmega
  → EvalCObs (TDef f) ov → EvalEObs es (EDef f) ov
certificate-sound (structural h) q =
  Simulation.structural-sound pureQttSpec (λ ()) (λ ()) h (QEDef _ q)
certificate-sound (byUsage h) q =
  Simulation.structural-sound policy (λ ()) (λ ()) h (QEDef _ q)

@0 transfer : ∀ {es es' : ESignature} → (∀ f → es f ≡ es' f) → Certificate es → Certificate es'
transfer eq (structural h) = structural (λ f → transport (QDefErased pureQttSpec f) (eq f) (h f))
transfer eq (byUsage h) = byUsage (λ f → transport (QDefErased policy f) (eq f) (h f))

-- Derive the structural certificate from the existing erasure tree.
-- Reject rules that appeal to unrestricted typing for classifying a box.
private
  @0 map1 : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
  map1 f Nothing = Nothing
  map1 f (Just a) = Just (f a)
  @0 liftPair : ∀ {A B C : Set} → (A → B → C) → Maybe A → Maybe B → Maybe C
  liftPair f (Just a) b = map1 (f a) b
  liftPair f Nothing _ = Nothing

  @0 derive : ∀ {@0 α Γ q u e} → Erases {α = α} Γ q u e → Maybe (QErases pureQttSpec q u e)
  @0 terms : ∀ {@0 α r Γ q qs us es} → ErasesTermS {α = α} Γ q {rβ = r} qs us es
    → Maybe (QErasesTermS pureQttSpec q qs us es)
  @0 branch : ∀ {@0 α d c Γ q dt ps b eb} → ErasesBranch {α = α} Γ q {d = d} dt ps {c = c} b eb
    → Maybe (QErasesBranch pureQttSpec q b eb)
  @0 branches : ∀ {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 Γ q dt ps bs ebs} → ErasesBranches {{sig = sig}} {α = α} Γ q {d = d} dt ps {cs = cs} bs ebs
    → Maybe (QErasesBrs pureQttSpec q bs ebs)
  @0 forced : ∀ {@0 α : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 Γ q dt ps bs e} → ForcedBranchErased {{sig = sig}} {α = α} Γ q {d = d} dt ps {cs = cs} bs e
    → Maybe (QForcedBranch pureQttSpec q bs e)

  derive (ErBoxProp _ _) = Nothing
  derive (ErBoxLevel _ _) = Nothing
  derive (ErBoxType _ _) = Nothing
  derive (ErApp0 _ _ _) = Nothing
  derive (ErVar z p) = Just (QEVar z p)
  derive (ErDef f p) = Just (QEDef f p)
  derive (ErDataCon d c xs) = map1 (QEDataCon d c) (terms xs)
  derive (ErRecCon rn xs) = map1 (QERecCon rn) (terms xs)
  derive (ErLam Q0 b) = map1 QELam0 (derive b)
  derive (ErLam QOmega b) = map1 (QELamΩ tt) (derive b)
  derive (ErApp u v) = liftPair QEApp (derive u) (derive v)
  derive (ErProj f p u) = map1 (QEProj f p) (derive u)
  derive (ErCase d u bs) = liftPair (QECase d) (derive u) (branches bs)
  derive (ErCaseEmpty d p) = Just (QECaseEmpty d p)
  derive (ErCaseForced d p) = map1 (QECaseForced d) (forced p)
  derive (ErLit l) = Just (QELit l)
  derive (ErLet u b) = liftPair QELet (derive u) (derive b)
  derive (ErLet0 b) = map1 QELet0 (derive b)
  derive (ErAnn u) = map1 QEAnn (derive u)

  terms ErNil = Just QENil
  terms (ErCons x xs) = liftPair QECons (derive x) (terms xs)
  terms (ErCons0 xs) = map1 QECons0 (terms xs)
  branch (ErBBranch c r b) = map1 (QEBBranch c r) (derive b)
  branch (ErBAbsurd c r) = Just (QEBAbsurd c r)
  branches ErBsNil = Just QEBsNil
  branches (ErBsCons b bs) = liftPair QEBsCons (branch b) (branches bs)
  forced (FBHere c r b p) = map1 (λ h → QFBHere c r h p) (derive b)
  forced (FBSkip c r bs) = map1 (QFBSkip c r) (forced bs)

@0 deriveDef : ∀ {@0 f me} → DefErased f me → Maybe (QDefErased pureQttSpec f me)
deriveDef (DEFun f _ _ q p er) = map1 (QDEFun f q (cong defBody p)) (derive er)
deriveDef (DEFun0 f _ q _) = Just (QDEFun0 f q)
deriveDef (DEAxiom f p) = Just (QDEAxiom f (cong defBody p))
