{-# OPTIONS --erasure #-}

-- | End-to-end mechanized audit suite for whole-signature completeness,
-- public API certificates, and permanent/transient failure classification
-- (C01 Sections 11–13, 15).
--
-- Exercises the ACTUAL production `SC.Scoped.checkRawSignature`, `checkCore`,
-- `verify`, `Accepted`, `recheck`, `checkPipeline`, and the general
-- metatheory theorems from `SignatureCompleteness`!
--
-- Contains:
--   * 20 positive mechanized examples (P16–P35): empty signature
--     (unconditional completeness theorem), axiom, constant, identity,
--     polymorphic id/const/compose, let-expression, multi-definition
--     reference, Bool + not (case), recursive Nat, parameterized Option,
--     2-parameter Pair, indexed Vec, indexed Fin, ordinary & dependent
--     records, universe-polymorphic id, computed universe level (a ⊔ b),
--     terminating recursive add, and public API (`verify`/`Accepted`/
--     `recheck`/`checkPipeline`/multi-budget fuel checks).
--   * 12 negative mechanized examples (N11–N22): ill-scoped var/def/data
--     (with `scopeCheck-failure-permanent`!), Type-in-Type, wrong body,
--     invalid universe level, wrong constructor return index, coinductive+eta
--     record, Prop-record Set field, non-strictly-positive datatype,
--     non-terminating recursion, and transient fuel exhaustion + permanent
--     `recheck` axiom rejection!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.SignatureCompletenessAudit where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection using (checkCore)
open import Agda.Core.Reflection.Checked
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws
open import Agda.Core.Reflection.CheckedPipeline

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.DeclarationTableCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness

------------------------------------------------------------------------
-- Raw AST shorthand helpers & check predicates

private
  set0S : RawSort
  set0S = RSTyp RLZero

  set1S : RawSort
  set1S = RSTyp (RLSuc RLZero)

  prop0S : RawSort
  prop0S = RSProp RLZero

  set0T : RawType
  set0T = REl set1S (RSort set0S)

  strT : RawType
  strT = REl set0S (RPrimTy PTString)

  levelT : RawType
  levelT = REl set0S RLevel

  arr : RawType → RawType → RawType
  arr a b = REl (rawTypeSort b) (RPi QOmega a b)

  arr0 : RawSort → RawType → RawType → RawType
  arr0 s a b = REl s (RPi QOmega a b)

  budget32 : Fuel
  budget32 = fuelOfNat 32

  budget64 : Fuel
  budget64 = fuelOfNat 64

  budget80 : Fuel
  budget80 = fuelOfNat 80

  -- Helper: assert `checkCore rs fl` succeeds by computation (`refl`).
  @0 okCore : (rs : RawSignature) (fl : Fuel) → Set
  okCore rs fl = IsRightE (checkCore rs fl)

  @0 badCore : (rs : RawSignature) (fl : Fuel) → Set
  badCore rs fl = IsLeftE (checkCore rs fl)

------------------------------------------------------------------------
-- POSITIVE EXAMPLES (P16–P35)

-- A symbolic fuel tail checks every larger budget, including the actual
-- executable verify wrapper. No monotonicity assumption is needed.
private
  addBudget : Nat → Fuel → Fuel
  addBudget zero fl = fl
  addBudget (suc n) fl = More {{addBudget n fl}}

  @0 above : ∀ (n : Nat) (P : Fuel → Set) →
    (∀ tail → P (addBudget n tail)) → ∀ fl → fuelOfNat n ≤Fuel fl → P fl
  above zero P h fl _ = h fl
  above (suc n) P h (More {{fl}}) (flMore le) =
    above n (λ k → P (More {{k}})) h fl le

  @0 rightWitness : ∀ {A E : Set} (m : Either E A) →
    IsRightE m → Σ[ x ∈ A ] (m ≡ Right x)
  rightWitness (Right x) _ = x , refl

  @0 verify-above : ∀ rs n →
    (∀ tail → IsRightE (verify rs (addBudget n tail))) →
    EventuallyDep (verify rs)
  verify-above rs n h = fuelOfNat n , λ fl le →
    rightWitness (verify rs fl) (above n (λ k → IsRightE (verify rs k)) h fl le)


opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  -- P16: Empty signature — UNCONDITIONAL completeness theorems (both Fuel & Nat)
  --      plus direct `Accepted` certificate at threshold & larger budgets.
  @0 p16-empty-sig-complete :
    EventuallyEither (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
    × (EventuallyNat (SC.Scoped.checkRawSignature EmptyRaw.emptyRS)
    × ((Σ[ fl₀ ∈ Fuel ] (Accepted EmptyRaw.emptyRS fl₀ × Accepted EmptyRaw.emptyRS (maxF fl₀ budget32)))
    × okCore EmptyRaw.emptyRS (fuelOfNat 1)))
  p16-empty-sig-complete =
    let (fl₀ , mkAcc) = accepted-complete emptyRawSignature-supported
    in emptyRawSignature-complete ,
       emptyRawSignature-complete-nat ,
       (fl₀ , (mkAcc fl₀ (fl-refl fl₀) , mkAcc (maxF fl₀ budget32) (fl-maxL fl₀ budget32))) ,
       tt

  -- P17: Axiom declaration (`A : Set₀`).
  private
    rsAxiom : RawSignature
    rsAxiom = MkRawSignature
      (MkRawDefEntry "A" QOmega set0T RAxiomDef ∷ [])
      [] []

  @0 p17-axiom : okCore rsAxiom budget32
  p17-axiom = tt

  -- P18: Constant definition (`msg : String = "ok"`).
  private
    rsConst : RawSignature
    rsConst = MkRawSignature
      (MkRawDefEntry "msg" QOmega strT (RFunctionDef (RLit (LString "ok"))) ∷ [])
      [] []

  @0 p18-constant : okCore rsConst budget32
  p18-constant = tt

  -- P19: Monomorphic identity (`idStr : String → String = λ x → x`).
  private
    rsIdStr : RawSignature
    rsIdStr = MkRawSignature
      (MkRawDefEntry "idStr" QOmega (arr strT strT) (RFunctionDef (RLam (RVar 0))) ∷ [])
      [] []

  @0 p19-id-str : okCore rsIdStr budget32
  p19-id-str = tt

  -- P20: Polymorphic identity (`id : (A : Set₀) → A → A`).
  private
    idTy : RawType
    idTy = arr0 set1S set0T (arr0 set0S (REl set0S (RVar 0)) (REl set0S (RVar 1)))

    rsPolyId : RawSignature
    rsPolyId = MkRawSignature
      (MkRawDefEntry "id" QOmega idTy (RFunctionDef (RLam (RLam (RVar 0)))) ∷ [])
      [] []

  @0 p20-poly-id : okCore rsPolyId budget32
  p20-poly-id = tt

  -- P21: Polymorphic constant (`const : (A B : Set₀) → A → B → A`).
  private
    constTy : RawType
    constTy =
      arr0 set1S set0T
        (arr0 set1S set0T
          (arr0 set0S (REl set0S (RVar 1))
            (arr0 set0S (REl set0S (RVar 1))
              (REl set0S (RVar 3)))))

    rsPolyConst : RawSignature
    rsPolyConst = MkRawSignature
      (MkRawDefEntry "const" QOmega constTy
        (RFunctionDef (RLam (RLam (RLam (RLam (RVar 1)))))) ∷ [])
      [] []

  @0 p21-poly-const : okCore rsPolyConst budget32
  p21-poly-const = tt

  -- P22: Polymorphic composition (`compose : (A B C : Set₀) → (B → C) → (A → B) → A → C`).
  private
    composeTy : RawType
    composeTy =
      arr0 set1S set0T
        (arr0 set1S set0T
          (arr0 set1S set0T
            (arr0 set0S (arr0 set0S (REl set0S (RVar 1)) (REl set0S (RVar 1)))
              (arr0 set0S (arr0 set0S (REl set0S (RVar 3)) (REl set0S (RVar 3)))
                (arr0 set0S (REl set0S (RVar 4))
                  (REl set0S (RVar 3)))))))

    rsCompose : RawSignature
    rsCompose = MkRawSignature
      (MkRawDefEntry "compose" QOmega composeTy
        (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam (RApp (RVar 2) (RApp (RVar 1) (RVar 0)))))))))) ∷ [])
      [] []

  @0 p22-poly-compose : okCore rsCompose budget32
  p22-poly-compose = tt

  -- P23: Function with `let`-expression (`letId : String → String = λ x → let y = x in y`).
  private
    rsLet : RawSignature
    rsLet = MkRawSignature
      (MkRawDefEntry "letId" QOmega (arr strT strT)
        (RFunctionDef (RLam (RLet (RVar 0) (RVar 0)))) ∷ [])
      [] []

  @0 p23-let-expr : okCore rsLet budget32
  p23-let-expr = tt

  -- P24: Function referencing a previous definition (`idStr` + `useId`).
  private
    rsRefDef : RawSignature
    rsRefDef = MkRawSignature
      (MkRawDefEntry "idStr" QOmega (arr strT strT) (RFunctionDef (RLam (RVar 0)))
       ∷ MkRawDefEntry "useId" QOmega (arr strT strT)
           (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
       ∷ [])
      [] []

  @0 p24-ref-prev-def : okCore rsRefDef budget32
  p24-ref-prev-def = tt

  -- P25: `Bool` datatype (`true`, `false`) + `not` function via `RCase`.
  private
    boolData : RawDataEntry
    boolData = MkRawDataEntry "Bool" set0S [] []
      (MkRawConEntry "true"  [] []
       ∷ MkRawConEntry "false" [] []
       ∷ [])

    boolT : RawType
    boolT = REl set0S (RData 0 [] [])

    notBody : RawTerm
    notBody = RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RDataCon 0 1 [])
       ∷ RBBranch 1 (RDataCon 0 0 [])
       ∷ [])
      boolT)

    rsBoolNot : RawSignature
    rsBoolNot = MkRawSignature
      (MkRawDefEntry "not" QOmega (arr boolT boolT) (RFunctionDef notBody) ∷ [])
      (boolData ∷ [])
      []

  @0 p25-bool-not : okCore rsBoolNot budget64
  p25-bool-not = tt

  -- P26: Recursive strictly positive `Nat` datatype (`zero`, `suc`).
  private
    natData : RawDataEntry
    natData = MkRawDataEntry "Nat" set0S [] []
      (MkRawConEntry "zero" [] []
       ∷ MkRawConEntry "suc" ((QOmega , REl set0S (RData 0 [] [])) ∷ []) []
       ∷ [])

    rsNat : RawSignature
    rsNat = MkRawSignature [] (natData ∷ []) []

  @0 p26-nat-datatype : okCore rsNat budget32
  p26-nat-datatype = tt

  -- P27: Parameterized `Option` datatype (`Option (A : Set₀) : Set₀`).
  private
    optionData : RawDataEntry
    optionData = MkRawDataEntry "Option" set0S ((QOmega , set0T) ∷ []) []
      (MkRawConEntry "none" [] []
       ∷ MkRawConEntry "some" ((QOmega , REl set0S (RVar 0)) ∷ []) []
       ∷ [])

    rsOption : RawSignature
    rsOption = MkRawSignature [] (optionData ∷ []) []

  @0 p27-option-datatype : okCore rsOption budget32
  p27-option-datatype = tt

  -- P28: Two-parameter `Pair` datatype (`Pair (A B : Set₀) : Set₀`).
  private
    pairData : RawDataEntry
    pairData = MkRawDataEntry "Pair" set0S ((QOmega , set0T) ∷ (QOmega , set0T) ∷ []) []
      (MkRawConEntry "mkPair"
         ((QOmega , REl set0S (RVar 1))
          ∷ (QOmega , REl set0S (RVar 1))
          ∷ []) []
       ∷ [])

    rsPair : RawSignature
    rsPair = MkRawSignature [] (pairData ∷ []) []

  @0 p28-pair-datatype : okCore rsPair budget32
  p28-pair-datatype = tt

  -- P29: Indexed `Vec` datatype (`Nat` + `Vec (A : Set₀) : Nat → Set₀`).
  private
    natT0 : RawType
    natT0 = REl set0S (RData 0 [] [])

    vecData : RawDataEntry
    vecData = MkRawDataEntry "Vec" set0S
      ((QOmega , set0T) ∷ [])
      ((QOmega , natT0) ∷ [])
      (MkRawConEntry "vnil" [] (RDataCon 0 0 [] ∷ [])
       ∷ MkRawConEntry "vcons"
           ((QOmega , natT0)
            ∷ (QOmega , REl set0S (RVar 1))
            ∷ (QOmega , REl set0S (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ [])))
            ∷ [])
           (RDataCon 0 1 (RVar 2 ∷ []) ∷ [])
       ∷ [])

    rsVec : RawSignature
    rsVec = MkRawSignature [] (natData ∷ vecData ∷ []) []

  @0 p29-vec-indexed : okCore rsVec budget64
  p29-vec-indexed = tt

  -- P30: Indexed `Fin` datatype (`Nat` + `Fin : Nat → Set₀`).
  private
    finData : RawDataEntry
    finData = MkRawDataEntry "Fin" set0S
      []
      ((QOmega , natT0) ∷ [])
      (MkRawConEntry "fzero"
         ((QOmega , natT0) ∷ [])
         (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])
       ∷ MkRawConEntry "fsuc"
           ((QOmega , natT0)
            ∷ (QOmega , REl set0S (RData 1 [] (RVar 0 ∷ [])))
            ∷ [])
           (RDataCon 0 1 (RVar 1 ∷ []) ∷ [])
       ∷ [])

    rsFin : RawSignature
    rsFin = MkRawSignature [] (natData ∷ finData ∷ []) []

  @0 p30-fin-indexed : okCore rsFin budget64
  p30-fin-indexed = tt

  -- P31: Ordinary η-record (`Box (A : Set₀) : Set₀`) & dependent record (`Sigma`).
  private
    boxRec : RawRecEntry
    boxRec = MkRawRecEntry "Box" set0S True False
      ((QOmega , set0T) ∷ [])
      ((QOmega , REl set0S (RVar 0)) ∷ [])

    sigmaRec : RawRecEntry
    sigmaRec = MkRawRecEntry "Sigma" set0S True False
      ((QOmega , set0T) ∷ (QOmega , arr0 set1S (REl set0S (RVar 0)) set0T) ∷ [])
      ((QOmega , REl set0S (RVar 1)) ∷ (QOmega , REl set0S (RApp (RVar 1) (RVar 0))) ∷ [])

    rsRecords : RawSignature
    rsRecords = MkRawSignature [] [] (boxRec ∷ sigmaRec ∷ [])

  @0 p31-records : okCore rsRecords budget64
  p31-records = tt

  -- P32: Universe-polymorphic identity (`uId : (ℓ : Level) → (A : Set ℓ) → A → A`).
  private
    uIdTy : RawType
    uIdTy =
      arr0 (RSInf 0) levelT
        (arr0 (RSTyp (RLSuc (RVar 0))) (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
          (arr0 (RSTyp (RVar 1)) (REl (RSTyp (RVar 1)) (RVar 0))
            (REl (RSTyp (RVar 2)) (RVar 1))))

    rsUnivPolyId : RawSignature
    rsUnivPolyId = MkRawSignature
      (MkRawDefEntry "uId" QOmega uIdTy (RFunctionDef (RLam (RLam (RLam (RVar 0))))) ∷ [])
      [] []

  @0 p32-univ-poly-id : okCore rsUnivPolyId budget64
  p32-univ-poly-id = tt

  -- P33: Computed universe level (`uMax : (a b : Level) → (A : Set (a ⊔ b)) → A → A`).
  private
    uMaxTy : RawType
    uMaxTy =
      arr0 (RSInf 0) levelT
        (arr0 (RSInf 0) levelT
          (arr0 (RSTyp (RLSuc (RLMax (RVar 1) (RVar 0))))
            (REl (RSTyp (RLSuc (RLMax (RVar 1) (RVar 0)))) (RSort (RSTyp (RLMax (RVar 1) (RVar 0)))))
            (arr0 (RSTyp (RLMax (RVar 2) (RVar 1)))
              (REl (RSTyp (RLMax (RVar 2) (RVar 1))) (RVar 0))
              (REl (RSTyp (RLMax (RVar 3) (RVar 2))) (RVar 1)))))

    rsUnivMax : RawSignature
    rsUnivMax = MkRawSignature
      (MkRawDefEntry "uMax" QOmega uMaxTy (RFunctionDef (RLam (RLam (RLam (RLam (RVar 0)))))) ∷ [])
      [] []

  @0 p33-computed-univ-max : okCore rsUnivMax budget64
  p33-computed-univ-max = tt

  -- P34: Terminating structurally recursive function (`add : Nat → Nat → Nat`).
  private
    addBody : RawTerm
    addBody =
      RLam (RLam (RCase 0 (RVar 1)
        (RBBranch 0 (RVar 0)
         ∷ RBBranch 1 (RDataCon 0 1 (RApp (RApp (RDef 0) (RVar 0)) (RVar 1) ∷ []))
         ∷ [])
        natT0))

    rsAdd : RawSignature
    rsAdd = MkRawSignature
      (MkRawDefEntry "add" QOmega (arr natT0 (arr natT0 natT0)) (RFunctionDef addBody) ∷ [])
      (natData ∷ [])
      []

  @0 p34-recursive-add : okCore rsAdd budget64
  p34-recursive-add = tt

  -- P35: Public API (`verify`, `Accepted`, `recheck`, `checkPipeline`) + larger fuel budget!
  private
    idEntry : RawDefEntry
    idEntry = MkRawDefEntry "idStr" QOmega (arr strT strT) (RFunctionDef (RLam (RVar 0)))

    idTermPass : RawTerm → RawTerm
    idTermPass t = t

  @0 p35-public-api-and-larger-budget :
    IsRightE (verify rsIdStr budget32)
    × (IsRightE (verify rsIdStr budget80)
    × (Succeeded (recheck EmptyRaw.emptyRS budget32 idTermPass idEntry)
    × PipelineSucceeded (checkPipeline rsIdStr budget32 (idPass ∷ []))))
  p35-public-api-and-larger-budget = tt , tt , tt , tt

  ------------------------------------------------------------------------
  -- NEGATIVE EXAMPLES (N11–N22)

  -- N11: Ill-scoped variable (`RVar 5` in empty context) → permanent failure across ALL budgets!
  private
    rsBadVar : RawSignature
    rsBadVar = MkRawSignature
      (MkRawDefEntry "badVar" QOmega strT (RFunctionDef (RVar 5)) ∷ [])
      [] []

  @0 n11-ill-scoped-var-permanent : PermanentFailure (SC.Scoped.checkRawSignature rsBadVar)
  n11-ill-scoped-var-permanent =
    scopeCheck-failure-permanent rsBadVar _ refl

  -- N12: Ill-scoped definition reference (`RDef 99`) → permanent failure across ALL budgets!
  private
    rsBadDef : RawSignature
    rsBadDef = MkRawSignature
      (MkRawDefEntry "badDef" QOmega strT (RFunctionDef (RDef 99)) ∷ [])
      [] []

  @0 n12-ill-scoped-def-permanent : PermanentFailure (SC.Scoped.checkRawSignature rsBadDef)
  n12-ill-scoped-def-permanent =
    scopeCheck-failure-permanent rsBadDef _ refl

  -- N13: Ill-scoped datatype reference (`RData 7 [] []`) → permanent failure across ALL budgets!
  private
    rsBadData : RawSignature
    rsBadData = MkRawSignature
      (MkRawDefEntry "badData" QOmega (REl set0S (RData 7 [] [])) RAxiomDef ∷ [])
      [] []

  @0 n13-ill-scoped-data-permanent : PermanentFailure (SC.Scoped.checkRawSignature rsBadData)
  n13-ill-scoped-data-permanent =
    scopeCheck-failure-permanent rsBadData _ refl

  -- N14: Impredicative Type-in-Type (`Set₀ : Set₀`) → rejected by `checkCore`.
  private
    rsTypeInType : RawSignature
    rsTypeInType = MkRawSignature
      (MkRawDefEntry "badTy" QOmega (REl set0S (RSort set0S)) RAxiomDef ∷ [])
      [] []

  @0 n14-type-in-type-rejected : badCore rsTypeInType budget32
  n14-type-in-type-rejected = tt

  -- N15: Wrong function body (`"oops"` given type `String → String`) → rejected.
  private
    rsWrongBody : RawSignature
    rsWrongBody = MkRawSignature
      (MkRawDefEntry "wrong" QOmega (arr strT strT) (RFunctionDef (RLit (LString "oops"))) ∷ [])
      [] []

  @0 n15-wrong-body-rejected : badCore rsWrongBody budget32
  n15-wrong-body-rejected = tt

  -- N16: Invalid universe level (`Set "bad"` where `"bad" : String` is not a `Level`) → rejected.
  private
    rsBadLevel : RawSignature
    rsBadLevel = MkRawSignature
      (MkRawDefEntry "badLev" QOmega (REl (RSTyp (RLit (LString "bad"))) (RPrimTy PTString)) RAxiomDef ∷ [])
      [] []

  @0 n16-bad-level-rejected : badCore rsBadLevel budget32
  n16-bad-level-rejected = tt

  -- N17: Wrong constructor return index (String literal returned where `Nat` index expected) → rejected.
  private
    badVecData : RawDataEntry
    badVecData = MkRawDataEntry "BadVec" set0S
      []
      ((QOmega , natT0) ∷ [])
      (MkRawConEntry "badNil" [] (RLit (LString "notNat") ∷ []) ∷ [])

    rsBadIndex : RawSignature
    rsBadIndex = MkRawSignature [] (natData ∷ badVecData ∷ []) []

  @0 n17-wrong-return-index-rejected : badCore rsBadIndex budget32
  n17-wrong-return-index-rejected = tt

  -- N18: Coinductive record with η-equality → rejected by `checkCore`.
  private
    rsCoindEta : RawSignature
    rsCoindEta = MkRawSignature [] []
      (MkRawRecEntry "BadCoind" set0S True True [] [] ∷ [])

  @0 n18-coinductive-eta-rejected : badCore rsCoindEta budget32
  n18-coinductive-eta-rejected = tt

  -- N19: `Prop` record with a `Set₀` field → rejected by `checkCore`.
  private
    rsPropRecSetField : RawSignature
    rsPropRecSetField = MkRawSignature [] []
      (MkRawRecEntry "BadPropRec" prop0S True False [] ((QOmega , strT) ∷ []) ∷ [])

  @0 n19-prop-rec-set-field-rejected : badCore rsPropRecSetField budget32
  n19-prop-rec-set-field-rejected = tt

  -- N20: Non-strictly-positive datatype (`data Bad : Set₀ where mk : (Bad → Bad) → Bad`) → rejected!
  private
    badPosData : RawDataEntry
    badPosData = MkRawDataEntry "BadPos" set0S [] []
      (MkRawConEntry "mkBad"
         ((QOmega , arr (REl set0S (RData 0 [] [])) (REl set0S (RData 0 [] []))) ∷ [])
         []
       ∷ [])

    rsNonPos : RawSignature
    rsNonPos = MkRawSignature [] (badPosData ∷ []) []

  @0 n20-non-positive-rejected : badCore rsNonPos budget64
  n20-non-positive-rejected = tt

  -- N21: Non-terminating recursive function (`loop : Nat → Nat = λ n → loop n`) → rejected!
  private
    rsLoop : RawSignature
    rsLoop = MkRawSignature
      (MkRawDefEntry "loop" QOmega (arr natT0 natT0)
         (RFunctionDef (RLam (RApp (RDef 0) (RVar 0)))) ∷ [])
      (natData ∷ [])
      []

  @0 n21-non-terminating-rejected : badCore rsLoop budget64
  n21-non-terminating-rejected = tt

  -- N22: Transient fuel exhaustion (`fuelOfNat 0` fails while `budget32` succeeds)
  --      + permanent `recheck` rejection on an axiom entry!
  @0 n22-fuel-exhaustion-and-recheck-axiom :
    badCore rsIdStr (fuelOfNat 0)
    × (okCore rsIdStr budget32
    × PermanentFailureDep (λ fl → recheck EmptyRaw.emptyRS fl idTermPass (MkRawDefEntry "A" QOmega set0T RAxiomDef)) axiom)
  n22-fuel-exhaustion-and-recheck-axiom =
    tt , tt , recheck-axiom-permanent EmptyRaw.emptyRS idTermPass "A" set0T


  @0 constant-eventually-verified : EventuallyDep (verify rsConst)
  constant-eventually-verified = verify-above rsConst 8 (λ _ → tt)

  @0 polymorphic-id-eventually-verified : EventuallyDep (verify rsPolyId)
  polymorphic-id-eventually-verified = verify-above rsPolyId 12 (λ _ → tt)

  @0 indexed-vec-eventually-verified : EventuallyDep (verify rsVec)
  indexed-vec-eventually-verified = verify-above rsVec 64 (λ _ → tt)

  @0 recursive-add-eventually-verified : EventuallyDep (verify rsAdd)
  recursive-add-eventually-verified = verify-above rsAdd 64 (λ _ → tt)
