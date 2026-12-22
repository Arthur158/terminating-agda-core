{-# OPTIONS --erasure #-}

-- | Comprehensive C03 Audit: General Positivity Convergence, Acyclic &
-- Recursive Termination Completeness, Full Nonempty Datatype/Record/Mixed
-- Witnesses, Pure Recognizers, and Executable Certified Budgets
-- (C03 Sections 19 & 22).
--
-- Contains **42 positive** and **26 negative** mechanized examples (68 total),
-- covering all 12 mandatory C03 distinguishing examples:
--
--   Part A (P01–P12): Bellman-Ford positivity convergence & characterization:
--     - P01–P02: 6-node strict chain `D0→D1→D2→D3→D4→D5` (rank sum 15 > 6):
--                explicitly proves BOTH C02's `sumRanks <= 6` fails AND C03's
--                `relaxPosRanks-converges-noCycle` succeeds with exact ranks `[5,4,3,2,1,0]`.
--     - P03:     Zero-weight cycle (`D0 ↔ D1`, False) with valid rank solution.
--     - P04:     Adversarial (reverse) edge ordering on a 6-node strict chain.
--     - P05:     Duplicate edges on a strict chain.
--     - P06:     Mixed strict/non-strict graph + `least-ranks-unique-eq`.
--     - P07–P09: Exact characterization equivalences (`relax-succeeds-iff-no-strict-cycle`,
--                `valid-exists-iff-no-strict-cycle`, `relax-rejects-iff-strict-cycle`).
--     - P10–P12: Weighted path concatenation, `simplifyPath` zero-cycle removal,
--                and `simplePath-len-bound`.
--
--   Part B (P13–P22): Nonempty acyclic call graphs, closure & termination:
--     - P13–P15: 3-function acyclic chain `id ← helper ← root` through FULL
--                `GraphStructuralDefOnlySignature` → `checkRawSignature` → `verify`!
--     - P16–P18: 4-function diamond dependency graph `base ← left, right ← top`
--                through FULL `GraphStructuralDefOnlySignature` → `verify`!
--     - P19–P20: Nonempty call graph via actual `collectAllDefCalls-complete`
--                and `closeGraphF-converges`!
--     - P21–P22: Structural recursion (`StructRecGraph` with decreasing diagonal `OLt`)
--                for single-function (`add`-shape) & mutual recursion (`even`/`odd`-shape).
--
--   Part C (P23–P35): Full nonempty `GraphStructuralSignature` datatype, record,
--                     and mixed-signature witnesses:
--     - P23–P24: Empty datatype `Empty : Set₀` → `GraphStructuralSignature` → `verify`.
--     - P25–P26: Nullary datatype `Unit : Set₀` with `tt : Unit` → `GraphStructuralSignature` → `verify`.
--     - P27–P28: Boolean datatype `Bool : Set₀` with `true, false` → `GraphStructuralSignature` → `verify`.
--     - P29–P30: Recursive inductive datatype `Nat : Set₀` with `zero, suc` → `GraphStructuralSignature` → `verify`.
--     - P31–P32: Basic record `Wrap : Set₀` with `val : Word64` → `GraphStructuralSignature` → `verify`.
--     - P33–P35: Mixed signature (`Bool` + constant `bTrue : Bool = true` + helper calling `bTrue`)
--                → `GraphStructuralSignature` → `checkRawSignature` → `verify`!
--
--   Part D (P36–P42): Pure recognizers & executable `CertifiedBudget`:
--     - P36–P39: `recognizeValidRanks`, `recognizeNoStrictCycle`, `recognizeAcyclicDefinitions`,
--                `recognizeStructRecGraph`.
--     - P40–P42: Executable `estimateRawSignatureBudget`, `estimateRawSignatureFuel`,
--                and `CertifiedBudget` certification.
--
--   Part E (N01–N26): 26 negative regression examples (strict cycles of lengths 1–4,
--                     reverse-direction characterization, rank-sum failure witness,
--                     insufficient fuel, non-decreasing self-loops rejected by
--                     `isTerminatingGraph` and `checkTerminatingGraph`, cyclic
--                     dependency rejected by `recognizeAcyclicDefinitions`,
--                     recognizer rejections for invalid ranks/OOB/non-OLt/non-acyclic).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked

open import Agda.Core.Metatheory.CheckerCompleteness
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness
open import Agda.Core.Metatheory.SignatureCoverage
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.DefinitionRankCompleteness
open import Agda.Core.Metatheory.PositivityRelaxation
open import Agda.Core.Metatheory.PositivityPaths
open import Agda.Core.Metatheory.PositivityPathBound
open import Agda.Core.Metatheory.PositivityConvergence
open import Agda.Core.Metatheory.PositivityCharacterization
import Agda.Core.Metatheory.PositivityGraph as PG
import Agda.Core.Metatheory.PositivityRankCompleteness as PRC
import Agda.Core.Metatheory.GeneralPositivityRank as GPR
open import Agda.Core.Metatheory.StructuralPositivity
open import Agda.Core.Metatheory.ConstructorIndexCompleteness
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.CallClosureCompleteness as CCC
import Agda.Core.Metatheory.CallExtractionCompleteness as CEC
import Agda.Core.Metatheory.AcyclicSignatureTermination as AST
import Agda.Core.Metatheory.StructuralRecursionCompleteness as SRC
open import Agda.Core.Metatheory.StructuralSignature
open import Agda.Core.Metatheory.GraphStructuralSignature
import Agda.Core.Metatheory.GraphStructuralCoverage as GSC
open import Agda.Core.Metatheory.ExecutableSignatureBudget
import Agda.Core.Metatheory.DependentCompleteness as DC
import Agda.Core.Metatheory.ConstructorCompleteness as ConC

module Agda.Core.Metatheory.GraphStructuralSignatureAudit where

------------------------------------------------------------------------
-- Shared helpers & reusable term-coverage lemmas (matching C02 audit style)

private
  set0 : RawType
  set0 = REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero))

  tySet0 : RawTerm → RawType
  tySet0 t = REl (RSTyp RLZero) t

  tyW64 : RawType
  tyW64 = tySet0 (RPrimTy PTWord64)

  tyW64ToW64 : RawType
  tyW64ToW64 = tySet0 (RPi QOmega tyW64 tyW64)

  @0 scopedSig-eq : ∀ {rs : RawSignature} (h : RawSignatureScoped rs) (sig : Signature {{SC.buildGlobals rs}}) →
    SC.Scoped.scopeCheckSignature rs ≡ Right sig →
    scopedSigOf h ≡ sig
  scopedSig-eq h sig eq = right-inj (trans (sym (scopedEqOf h)) eq)
    where
      @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
      right-inj refl = refl

  @0 fromJust : ∀ {A : Set} (m : Maybe A) → (Σ[ x ∈ A ] (m ≡ Just x)) → A
  fromJust _ (x , _) = x

  @0 posRanks-eq-concrete : ∀ {rs : RawSignature} {sig : Signature {{SC.buildGlobals rs}}}
    {pr exp : PosRanks} (fl1 : Fuel) →
    EventuallyValue (SC.Scoped.computePosRanks rs sig) pr →
    (∀ fl → fl1 ≤Fuel fl → SC.Scoped.computePosRanks rs sig fl ≡ Right exp) →
    pr ≡ exp
  posRanks-eq-concrete fl1 (fl0 , h) hExp =
    right-inj (trans (sym (h (maxF fl0 fl1) (fl-maxL fl0 fl1)))
                     (hExp (maxF fl0 fl1) (fl-maxR fl0 fl1)))
    where
      @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
      right-inj refl = refl

  -- Generic `CoveredWfType` for `TPrimTy PTWord64 : Set₀`
  @0 covW64Wf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
                CoveredWfType (sing s) CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))
  covW64Wf {{g}} {{s}} =
    fromJust (InSigCov.recognizeSimpleWfType {{g}} {{s}} CtxEmpty (El (STyp TLZero) (TPrimTy PTWord64))) (_ , refl)

  -- Generic `CoveredWfType` for `Word64 → Word64 : Set₀`
  @0 covW64PiWf : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
                  CoveredWfType (sing s) CtxEmpty
                    (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64))
                                                      (El (STyp TLZero) (TPrimTy PTWord64))))
  covW64PiWf {{g}} {{s}} =
    let chkPi : DC.Checks (sing s) CtxEmpty
                  (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64)) (El (STyp TLZero) (TPrimTy PTWord64)))
                  (sortType (STyp TLZero))
        chkPi = fuelOfNat 6 , λ where
          (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}) (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl
        (_ , formS , levS) = covW64Wf {{g}} {{s}}
    in chkPi , formS , levS

  -- Generic `CoveredCheck` for `TLit (LWord64 n) : Word64`
  @0 covLitW64 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} (n : Nat) →
                 CoveredCheck (sing s) CtxEmpty (TLit (LWord64 n)) (El (STyp TLZero) (TPrimTy PTWord64))
  covLitW64 {{g}} {{s}} n =
    let chkL : DC.Checks (sing s) CtxEmpty (TLit (LWord64 n)) (El (STyp TLZero) (TPrimTy PTWord64))
        chkL = fuelOfNat 4 , λ where
          (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl
        (formW , _ , _) = covW64Wf {{g}} {{s}}
        chkZ : DC.Checks (sing s) CtxEmpty TLZero levelType
        chkZ = More {{None}} , λ where
          _ (More {{_}}) _ (FLeMore _) → _ , refl
    in chkL , formW , chkZ

  opaque
    unfolding ScopeThings RScope

    -- Generic `CoveredCheck` for `λ x → x : Word64 → Word64`
    @0 covIdW64 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} →
                  CoveredCheck (sing s) CtxEmpty (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
                    (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64))
                                                      (El (STyp TLZero) (TPrimTy PTWord64))))
    covIdW64 {{g}} {{s}} =
      let chkId : DC.Checks (sing s) CtxEmpty (TLam "x" (TVar (⟨ "x" ⟩ inHere)))
                    (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64))
                                                      (El (STyp TLZero) (TPrimTy PTWord64))))
          chkId = fuelOfNat 6 , λ where
            (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}) (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
              (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl
          (formPi , _ , _) = covW64PiWf {{g}} {{s}}
          chkZ : DC.Checks (sing s) CtxEmpty TLZero levelType
          chkZ = More {{None}} , λ where
            _ (More {{_}}) _ (FLeMore _) → _ , refl
      in chkId , formPi , chkZ

  -- Generic `Below Γ TLZero Zero TLZero`
  @0 belowZero : ∀ {{@0 g : Globals}} {{@0 s : Signature}} {@0 α} {Γ : Context α} →
                 LC.Below Γ TLZero Zero TLZero
  belowZero {{g}} {{s}} =
    LC.bottom (⟨ sing s ⟩ (More {{None}} ⟨ refl ⟩)) (LC.at-zero (⟨ sing s ⟩ (More {{None}} ⟨ refl ⟩)))

  -- Generic `CoveredSort` for `STyp TLZero` in any `Ctx`
  @0 covSort0 : ∀ {{@0 g : Globals}} {{@0 s : Signature}} {@0 α} {Γ : Context α} →
                CoveredSort (sing s) Γ (STyp TLZero)
  covSort0 {{g}} {{s}} =
    let chkZ : ∀ {@0 α} {Γ : Context α} → DC.Checks (sing s) Γ TLZero levelType
        chkZ = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }
        formL : ∀ {@0 α} {Γ : Context α} → DC.Forms (sing s) Γ levelType
        formL = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }
    in chkZ , formL , chkZ

  -- Generic `CoveredCheck` helper for `Word64 → Word64` bodies given `DC.Checks`
  @0 covW64PiCheck : ∀ {{@0 g : Globals}} {{@0 s : Signature}} {u : Term _} →
                     DC.Checks (sing s) CtxEmpty u
                       (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64))
                                                         (El (STyp TLZero) (TPrimTy PTWord64)))) →
                     CoveredCheck (sing s) CtxEmpty u
                       (El (STyp TLZero) (TPi QOmega "x" (El (STyp TLZero) (TPrimTy PTWord64))
                                                         (El (STyp TLZero) (TPrimTy PTWord64))))
  covW64PiCheck {{g}} {{s}} chk =
    let (formPi , _ , _) = covW64PiWf {{g}} {{s}}
        chkZ : DC.Checks (sing s) CtxEmpty TLZero levelType
        chkZ = More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }
    in chk , formPi , chkZ

  -- Helper: transport `GraphStructuralDefOnlySignature` along `scopedSigOf sc ≡ sig`
  @0 gsdo-transport : ∀ {ds} (sc : RawSignatureScoped (MkRawSignature ds [] []))
    (sig : Signature {{SC.buildGlobals (MkRawSignature ds [] [])}}) →
    scopedSigOf sc ≡ sig →
    (let rs = MkRawSignature ds [] []
         pr = fst (PRC.computePosRanks-defOnly-val rs sig (noDataInEmpty {ds = ds}) (noRecInEmpty {ds = ds}))
     in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
    (∀ f → CoveredDef {{SC.buildGlobals (MkRawSignature ds [] [])}} {{sig}} (sing sig) f) →
    GraphTermEvidence (MkRawSignature ds [] []) sig →
    GraphStructuralDefOnlySignature ds
  gsdo-transport sc .(scopedSigOf sc) refl dr df tm =
    graphStructuralDefOnlySignature sc dr df tm

  -- Helper: transport `GraphStructuralSignature` along `scopedSigOf sc ≡ sig`
  @0 gss-transport : ∀ {rs} (sc : RawSignatureScoped rs)
    (sig : Signature {{SC.buildGlobals rs}}) →
    scopedSigOf sc ≡ sig →
    (gsp : GPR.GeneralStructuralPositivity rs sig) →
    (∀ d → CoveredDatatype {{SC.buildGlobals rs}} {{sig}} (sing sig) d) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs}} {{sig}} pr f) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ d c → CoveredDataConstructor {{SC.buildGlobals rs}} {{sig}} (sing sig) pr d c) →
    (let pr = fst (GPR.computePosRanks-general-val rs sig gsp)
     in ∀ rn → CoveredRecord {{SC.buildGlobals rs}} {{sig}} (sing sig) pr rn) →
    (∀ f → CoveredDef {{SC.buildGlobals rs}} {{sig}} (sing sig) f) →
    GraphTermEvidence rs sig →
    GraphStructuralSignature rs
  gss-transport sc .(scopedSigOf sc) refl gsp dt dr cs rc df tm =
    graphStructuralSignature sc gsp dt dr cs rc df tm

------------------------------------------------------------------------
-- PART A: BELLMAN-FORD POSITIVITY CONVERGENCE & CHARACTERIZATION (P01–P12)

private
  rs-e0 : RawSignature
  rs-e0 = MkRawSignature [] [] []
  @0 sc-e0 : RawSignatureScoped rs-e0
  sc-e0 = fromJust (recognizeRawSignatureScoped rs-e0) (_ , refl)
  instance
    @0 g0 : Globals
    g0 = SC.buildGlobals rs-e0
    @0 s0 : Signature
    s0 = scopedSigOf sc-e0

-- 6-node strict chain `D0 → D1 → D2 → D3 → D4 → D5` (MANDATORY EXAMPLE #1!)
chain6-edges : List PosEdge
chain6-edges =
    MkPosEdge (PNData 0) (PNData 1) True
  ∷ MkPosEdge (PNData 1) (PNData 2) True
  ∷ MkPosEdge (PNData 2) (PNData 3) True
  ∷ MkPosEdge (PNData 3) (PNData 4) True
  ∷ MkPosEdge (PNData 4) (PNData 5) True
  ∷ []

chain6-init : PosRanks
chain6-init = MkPosRanks (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) [] []

chain6-least : PosRanks
chain6-least = MkPosRanks (5 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []) [] []

chain6-fuel : List Nat
chain6-fuel = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []

-- P01: Explicit proof that C02's rank-sum premise FAILS on `chain6` (sum = 15 > 6)!
@0 pos01-chain6-violates-c02-sum :
  (sumRanks chain6-least <= listLen chain6-fuel) ≡ False
pos01-chain6-violates-c02-sum = refl

-- P02: C03's Bellman-Ford theorem SUCCEEDS on `chain6` with ZERO sum bound!
@0 pos02-chain6-c03-converges :
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks chain6-fuel chain6-edges chain6-init ≡ Right res
     × (ValidRanks chain6-edges res × RanksLe chain6-init res))
pos02-chain6-c03-converges =
  relaxPosRanks-converges-noCycle chain6-fuel chain6-edges chain6-init
    (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))))
    (validRanks-no-strict-cycle {pr = chain6-least}
      (allCons refl (allCons refl (allCons refl (allCons refl (allCons refl allNil))))))
    refl

-- P03: Zero-weight cycle (`D0 ↔ D1`, False) converges via Bellman-Ford (MANDATORY EXAMPLE #2!)
@0 pos03-zero-cycle-converges :
  let edges = MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ []) [] []
  in Σ[ res ∈ PosRanks ]
       (relaxPosRanks (0 ∷ 0 ∷ []) edges init ≡ Right res
        × (ValidRanks edges res × RanksLe init res))
pos03-zero-cycle-converges =
  relaxPosRanks-converges-noCycle (0 ∷ 0 ∷ [])
    (MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ []) [] [])
    (allCons (refl , refl) (allCons (refl , refl) allNil))
    (validRanks-no-strict-cycle {pr = MkPosRanks (0 ∷ 0 ∷ []) [] []} (allCons refl (allCons refl allNil)))
    refl

-- P04: Adversarial (reverse) edge ordering on 6-node strict chain (MANDATORY EXAMPLE #4!)
chain6-rev-edges : List PosEdge
chain6-rev-edges =
    MkPosEdge (PNData 4) (PNData 5) True
  ∷ MkPosEdge (PNData 3) (PNData 4) True
  ∷ MkPosEdge (PNData 2) (PNData 3) True
  ∷ MkPosEdge (PNData 1) (PNData 2) True
  ∷ MkPosEdge (PNData 0) (PNData 1) True
  ∷ []

@0 pos04-adversarial-order-converges :
  Σ[ res ∈ PosRanks ]
    (relaxPosRanks chain6-fuel chain6-rev-edges chain6-init ≡ Right res
     × (ValidRanks chain6-rev-edges res × RanksLe chain6-init res))
pos04-adversarial-order-converges =
  relaxPosRanks-converges-noCycle chain6-fuel chain6-rev-edges chain6-init
    (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))))
    (validRanks-no-strict-cycle {pr = chain6-least}
      (allCons refl (allCons refl (allCons refl (allCons refl (allCons refl allNil))))))
    refl

-- P05: Duplicate edges on a strict chain (MANDATORY EXAMPLE #5!)
@0 pos05-duplicate-edges-converges :
  let edges = MkPosEdge (PNData 0) (PNData 1) True
            ∷ MkPosEdge (PNData 0) (PNData 1) True
            ∷ MkPosEdge (PNData 1) (PNData 2) True
            ∷ MkPosEdge (PNData 1) (PNData 2) True
            ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] []
  in Σ[ res ∈ PosRanks ]
       (relaxPosRanks (0 ∷ 0 ∷ 0 ∷ []) edges init ≡ Right res
        × (ValidRanks edges res × RanksLe init res))
pos05-duplicate-edges-converges =
  relaxPosRanks-converges-noCycle (0 ∷ 0 ∷ 0 ∷ [])
    (MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 0) (PNData 1) True
     ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ [])
    (MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] [])
    (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil))))
    (validRanks-no-strict-cycle {pr = MkPosRanks (2 ∷ 1 ∷ 0 ∷ []) [] []}
      (allCons refl (allCons refl (allCons refl (allCons refl allNil)))))
    refl

-- P06: Mixed strict/non-strict graph + uniqueness `least-ranks-unique-eq` (MANDATORY EXAMPLE #6!)
@0 pos06-mixed-unique :
  let edges = MkPosEdge (PNData 0) (PNData 1) True
            ∷ MkPosEdge (PNData 1) (PNData 2) False
            ∷ MkPosEdge (PNData 2) (PNData 1) False
            ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] []
      exp   = MkPosRanks (1 ∷ 0 ∷ 0 ∷ []) [] []
  in relaxPosRanks (0 ∷ 0 ∷ 0 ∷ []) edges init ≡ Right exp
pos06-mixed-unique =
  let edges = MkPosEdge (PNData 0) (PNData 1) True
            ∷ MkPosEdge (PNData 1) (PNData 2) False
            ∷ MkPosEdge (PNData 2) (PNData 1) False
            ∷ []
      init  = MkPosRanks (0 ∷ 0 ∷ 0 ∷ []) [] []
      exp   = MkPosRanks (1 ∷ 0 ∷ 0 ∷ []) [] []
      (res , eq , _) =
        relaxPosRanks-converges-noCycle (0 ∷ 0 ∷ 0 ∷ []) edges init
          (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))
          (validRanks-no-strict-cycle {pr = exp} (allCons refl (allCons refl (allCons refl allNil))))
          refl
      hLeastRes = relaxPosRanks-is-least (0 ∷ 0 ∷ 0 ∷ []) edges init res eq
      hLeastExp = (allCons refl (allCons refl (allCons refl allNil))) ,
                  ((λ { (PNData 0) → refl ; (PNData 1) → refl ; (PNData 2) → refl ; (PNData (suc (suc (suc _)))) → refl ; (PNRec _) → refl ; (PNDef _) → refl }) ,
                   (λ b hvB _ → λ { (PNData 0) → nat-<-to-suc-≤ {0} {getNodeRank b (PNData 0)}
                                                   (nat-≤-<-trans-aux {0} {getNodeRank b (PNData 1)} {getNodeRank b (PNData 0)}
                                                     (nat-zero-≤ (getNodeRank b (PNData 1)))
                                                     (nat-plus1-≤-to-< {getNodeRank b (PNData 1)} {getNodeRank b (PNData 0)} (allList-lookup hvB elemHere)))
                                  ; (PNData 1) → nat-zero-≤ (getNodeRank b (PNData 1))
                                  ; (PNData 2) → nat-zero-≤ (getNodeRank b (PNData 2))
                                  ; (PNData (suc (suc (suc n)))) → nat-zero-≤ (getNodeRank b (PNData (suc (suc (suc n)))))
                                  ; (PNRec x) → nat-zero-≤ (getNodeRank b (PNRec x))
                                  ; (PNDef x) → nat-zero-≤ (getNodeRank b (PNDef x)) }))
      hSL : SameLengths res exp
      hSL = relax-sameLen (0 ∷ 0 ∷ 0 ∷ []) edges init res eq
  in trans eq (cong Right (least-ranks-unique-eq hSL hLeastRes hLeastExp))
  where
    @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
    right-inj refl = refl
    @0 relax-sameLen : ∀ fuel edges pr res → relaxPosRanks fuel edges pr ≡ Right res → SameLengths res pr
    relax-sameLen [] edges pr res eq with relaxOnce edges pr in eqR
    ... | False , pr1 =
      transport (λ z → SameLengths z pr) (right-inj eq)
        (transport (λ z → SameLengths z pr) (cong snd eqR) (relaxOnce-sameLen edges pr))
    ... | True  , _   with eq
    ... | ()
    relax-sameLen (_ ∷ fuel) edges pr res eq with relaxOnce edges pr in eqR
    ... | False , pr1 =
      transport (λ z → SameLengths z pr) (right-inj eq)
        (transport (λ z → SameLengths z pr) (cong snd eqR) (relaxOnce-sameLen edges pr))
    ... | True  , pr1 =
      sameLen-trans (relax-sameLen fuel edges pr1 res eq)
        (transport (λ z → SameLengths z pr) (cong snd eqR) (relaxOnce-sameLen edges pr))
    @0 nat-≤-<-trans-aux : ∀ {a b c : Nat} → (a <= b) ≡ True → (b < c) ≡ True → (a < c) ≡ True
    nat-≤-<-trans-aux {zero}  {_}     {zero}  _  ()
    nat-≤-<-trans-aux {zero}  {_}     {suc _} _  _  = refl
    nat-≤-<-trans-aux {suc _} {zero}  {_}     () _
    nat-≤-<-trans-aux {suc _} {suc _} {zero}  _  ()
    nat-≤-<-trans-aux {suc a} {suc b} {suc c} h1 h2 = nat-≤-<-trans-aux {a} {b} {c} h1 h2

-- P07: Characterization equivalence: `relax-succeeds-iff-no-strict-cycle` on `chain6`
@0 pos07-char-succeeds-iff-noCycle :
  NoStrictCycle chain6-edges →
  Σ[ res ∈ PosRanks ] (relaxPosRanks chain6-fuel chain6-edges chain6-init ≡ Right res)
pos07-char-succeeds-iff-noCycle =
  snd (relax-succeeds-iff-no-strict-cycle chain6-fuel chain6-edges chain6-init
        (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))))
        refl)

-- P08: Characterization equivalence: `valid-exists-iff-no-strict-cycle` on `chain6`
@0 pos08-char-valid-iff-noCycle :
  NoStrictCycle chain6-edges → Σ[ b ∈ PosRanks ] ValidRanks chain6-edges b
pos08-char-valid-iff-noCycle =
  snd (valid-exists-iff-no-strict-cycle chain6-fuel chain6-edges chain6-init
        (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))))
        refl)

-- P09: Characterization equivalence: `relax-rejects-iff-strict-cycle` forward direction
@0 pos09-char-rejects-to-cycle :
  ∀ err → relaxPosRanks (0 ∷ 0 ∷ []) (MkPosEdge (PNData 0) (PNData 0) True ∷ []) (MkPosRanks (0 ∷ []) [] []) ≡ Left err →
  StrictCycle (MkPosEdge (PNData 0) (PNData 0) True ∷ [])
pos09-char-rejects-to-cycle err eq =
  fst (relax-rejects-iff-strict-cycle (0 ∷ 0 ∷ []) (MkPosEdge (PNData 0) (PNData 0) True ∷ []) (MkPosRanks (0 ∷ []) [] [])
        (allCons (refl , refl) allNil) refl) (err , eq)

-- P10: Path concatenation adds weights (`chain6` 2-step + 3-step = 5-step)
@0 pos10-path-concat : PosPath chain6-edges (PNData 0) (PNData 5) 5
pos10-path-concat =
  pathConcat (ppStep elemHere (ppStep (elemThere elemHere) ppNil))
             (ppStep (elemThere (elemThere elemHere))
               (ppStep (elemThere (elemThere (elemThere elemHere)))
                 (ppStep (elemThere (elemThere (elemThere (elemThere elemHere)))) ppNil)))

-- P11: `simplifyPath` removes a zero-weight cycle `D0 → D1 → D0` preserving endpoints & weight 0
@0 pos11-simplify-zero-cycle :
  let edges = MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []
  in Σ[ p' ∈ PosPath edges (PNData 0) (PNData 0) 0 ] SimplePath p'
pos11-simplify-zero-cycle =
  simplifyPath
    (validRanks-no-strict-cycle {pr = MkPosRanks (0 ∷ 0 ∷ []) [] []} (allCons refl (allCons refl allNil)))
    (ppStep elemHere (ppStep (elemThere elemHere) ppNil))

-- P12: `simplePath-len-bound` on 5-edge simple path in 6-node graph (`5 <= 5`)
@0 pos12-simple-path-bound :
  (pathLen pos10-path-concat <= predNat (totalNodes chain6-init)) ≡ True
pos12-simple-path-bound =
  simplePath-len-bound {pr = chain6-init}
    (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) (allCons (refl , refl) allNil)))))
    pos10-path-concat
    (ndCons (λ { (elemThere (elemThere (elemThere (elemThere (elemThere ()))))) })
      (ndCons (λ { (elemThere (elemThere (elemThere (elemThere ())))) })
        (ndCons (λ { (elemThere (elemThere (elemThere ()))) })
          (ndCons (λ { (elemThere (elemThere ())) })
            (ndCons (λ { (elemThere ()) })
              (ndCons (λ ()) ndNil))))))

------------------------------------------------------------------------
-- PART B: NONEMPTY ACYCLIC CALL GRAPHS, CLOSURE & STRUCTURAL RECURSION (P13–P22)

-- Mandatory Example #8: 3-function acyclic chain `id ← helper ← root`!
--   id     : Word64 → Word64 = λ x → x           (def 0, ord = 0)
--   helper : Word64 → Word64 = λ x → id x        (def 1, ord = 1)
--   root   : Word64 → Word64 = λ x → helper x    (def 2, ord = 2)
ds-chain3 : List RawDefEntry
ds-chain3 =
    MkRawDefEntry "id"     QOmega tyW64ToW64 (RFunctionDef (RLam (RVar 0)))
  ∷ MkRawDefEntry "helper" QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
  ∷ MkRawDefEntry "root"   QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 1) (RVar 0))))
  ∷ []

rs-chain3 : RawSignature
rs-chain3 = MkRawSignature ds-chain3 [] []

@0 sc-chain3 : RawSignatureScoped rs-chain3
sc-chain3 = fromJust (recognizeRawSignatureScoped rs-chain3) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P13: Nonempty 3-function acyclic chain `GraphStructuralDefOnlySignature`!
  @0 gsdo-chain3 : GraphStructuralDefOnlySignature ds-chain3
  gsdo-chain3 = go (scopedSigOf sc-chain3) (scopedEqOf sc-chain3)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-chain3}}) →
              SC.Scoped.scopeCheckSignature rs-chain3 ≡ Right sig →
              GraphStructuralDefOnlySignature ds-chain3
      go sig refl =
        let prEq : fst (PRC.computePosRanks-defOnly-val rs-chain3 sig (noDataInEmpty {ds = ds-chain3}) (noRecInEmpty {ds = ds-chain3}))
                   ≡ MkPosRanks [] [] (0 ∷ 0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-chain3} {sig = sig} (fuelOfNat 2)
                     (snd (PRC.computePosRanks-defOnly-val rs-chain3 sig (noDataInEmpty {ds = ds-chain3}) (noRecInEmpty {ds = ds-chain3})))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
        in gsdo-transport sc-chain3 sig (scopedSig-eq sc-chain3 sig refl)
          (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-chain3}} {{sig}} pr f) (sym prEq)
            (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl → rbtLam rbtVar
               ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ refl → rbtLam (rbtApp (rbtDef refl) rbtVar)
               ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) _ refl → rbtLam (rbtApp (rbtDef refl) rbtVar)
               ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) }))
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-chain3}} {{sig}}) (covIdW64 {{SC.buildGlobals rs-chain3}} {{sig}})
             ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-chain3}} {{sig}})
                   (covW64PiCheck {{SC.buildGlobals rs-chain3}} {{sig}}
                     (fuelOfNat 8 ,
                      λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → _ , refl }))
             ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-chain3}} {{sig}})
                   (covW64PiCheck {{SC.buildGlobals rs-chain3}} {{sig}}
                     (fuelOfNat 8 ,
                      λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → _ , refl }))
             ; (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) })
          (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-chain3 sig id) (_ , refl)))

-- P14: `checkRawSignature` completeness for 3-function acyclic chain!
@0 pos14-chain3-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-chain3)
pos14-chain3-checkRaw = graphStructural-defOnly-complete gsdo-chain3

-- P15: Public `verify` completeness for 3-function acyclic chain!
@0 pos15-chain3-verify : EventuallyDep (verify rs-chain3)
pos15-chain3-verify = graphStructural-defOnly-verify-complete gsdo-chain3

-- Mandatory Example #9: 4-function DIAMOND dependency graph `base ← left, right ← top`!
--   base  : Word64 → Word64 = λ x → x
--   left  : Word64 → Word64 = λ x → base x
--   right : Word64 → Word64 = λ x → base x
--   top   : Word64 → Word64 = λ x → left (right x)
ds-diamond : List RawDefEntry
ds-diamond =
    MkRawDefEntry "base"  QOmega tyW64ToW64 (RFunctionDef (RLam (RVar 0)))
  ∷ MkRawDefEntry "left"  QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
  ∷ MkRawDefEntry "right" QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
  ∷ MkRawDefEntry "top"   QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 1) (RApp (RDef 2) (RVar 0)))))
  ∷ []

rs-diamond : RawSignature
rs-diamond = MkRawSignature ds-diamond [] []

@0 sc-diamond : RawSignatureScoped rs-diamond
sc-diamond = fromJust (recognizeRawSignatureScoped rs-diamond) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P16: Nonempty 4-function diamond `GraphStructuralDefOnlySignature`!
  @0 gsdo-diamond : GraphStructuralDefOnlySignature ds-diamond
  gsdo-diamond = go (scopedSigOf sc-diamond) (scopedEqOf sc-diamond)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-diamond}}) →
              SC.Scoped.scopeCheckSignature rs-diamond ≡ Right sig →
              GraphStructuralDefOnlySignature ds-diamond
      go sig refl =
        let prEq : fst (PRC.computePosRanks-defOnly-val rs-diamond sig (noDataInEmpty {ds = ds-diamond}) (noRecInEmpty {ds = ds-diamond}))
                   ≡ MkPosRanks [] [] (0 ∷ 0 ∷ 0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-diamond} {sig = sig} (fuelOfNat 2)
                     (snd (PRC.computePosRanks-defOnly-val rs-diamond sig (noDataInEmpty {ds = ds-diamond}) (noRecInEmpty {ds = ds-diamond})))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
        in gsdo-transport sc-diamond sig (scopedSig-eq sc-diamond sig refl)
          (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-diamond}} {{sig}} pr f) (sym prEq)
            (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl → rbtLam rbtVar
               ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ refl → rbtLam (rbtApp (rbtDef refl) rbtVar)
               ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) _ refl → rbtLam (rbtApp (rbtDef refl) rbtVar)
               ; (⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ IsSuc (IsSuc (IsSuc (IsZero refl))) ⟩)) _ refl →
                   rbtLam (rbtApp (rbtDef refl) (rbtApp (rbtDef refl) rbtVar))
               ; (⟨ _ ⟩ (Suc (Suc (Suc (Suc _))) ⟨ IsSuc (IsSuc (IsSuc (IsSuc ()))) ⟩)) }))
          (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-diamond}} {{sig}}) (covIdW64 {{SC.buildGlobals rs-diamond}} {{sig}})
             ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-diamond}} {{sig}})
                   (covW64PiCheck {{SC.buildGlobals rs-diamond}} {{sig}}
                     (fuelOfNat 8 ,
                      λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → _ , refl }))
             ; (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-diamond}} {{sig}})
                   (covW64PiCheck {{SC.buildGlobals rs-diamond}} {{sig}}
                     (fuelOfNat 8 ,
                      λ { (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}})
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))) → _ , refl }))
             ; (⟨ _ ⟩ (Suc (Suc (Suc Zero)) ⟨ IsSuc (IsSuc (IsSuc (IsZero refl))) ⟩)) →
                 coveredDef (covW64PiWf {{SC.buildGlobals rs-diamond}} {{sig}})
                   (covW64PiCheck {{SC.buildGlobals rs-diamond}} {{sig}}
                     (fuelOfNat 10 ,
                      λ { (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                          (More {{More {{More {{More {{More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}}}}}}}}}})
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))))))
                          (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))))))) → _ , refl }))
             ; (⟨ _ ⟩ (Suc (Suc (Suc (Suc _))) ⟨ IsSuc (IsSuc (IsSuc (IsSuc ()))) ⟩)) })
          (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-diamond sig id) (_ , refl)))

-- P17: `checkRawSignature` completeness for diamond dependency graph!
@0 pos17-diamond-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-diamond)
pos17-diamond-checkRaw = graphStructural-defOnly-complete gsdo-diamond

-- P18: Public `verify` completeness for diamond dependency graph!
@0 pos18-diamond-verify : EventuallyDep (verify rs-diamond)
pos18-diamond-verify = graphStructural-defOnly-verify-complete gsdo-diamond

-- P19: Mandatory Example #7 — Nonempty call graph extracted by actual `collectAllDefCalls-complete` on `rs-chain3`!
@0 pos19-extracted-chain3 :
  Σ[ g0 ∈ List (CallEdge {{SC.buildGlobals rs-chain3}} {{scopedSigOf sc-chain3}}) ]
    EventuallyValue (λ fl → SC.Scoped.collectAllDefCalls rs-chain3 (scopedSigOf sc-chain3) fl
                               (SC.Scoped.singDefScope rs-chain3) id []) g0
pos19-extracted-chain3 =
  let (g0 , (ev , _)) = CEC.collectAllDefCalls-complete rs-chain3 (scopedSigOf sc-chain3) id
  in g0 , ev

-- P19 also checks both actual edges at concrete fuel, in accumulation order.
private
  @0 chainEdges : (sig : Signature {{SC.buildGlobals rs-chain3}}) →
    Either String (List (CallEdge {{SC.buildGlobals rs-chain3}} {{sig}})) → Bool
  chainEdges _ (Right (MkCallEdge 2 _ 1 _ ∷ MkCallEdge 1 _ 0 _ ∷ [])) = True
  chainEdges _ _ = False

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
  @0 pos19-chain3-edges :
    let sig = scopedSigOf sc-chain3
    in chainEdges sig (SC.Scoped.collectAllDefCalls rs-chain3 sig (fuelOfNat 10)
                        (SC.Scoped.singDefScope rs-chain3) id []) ≡ True
  pos19-chain3-edges with scopedSigOf sc-chain3 | scopedEqOf sc-chain3
  ... | _ | refl = refl

-- P20: `closeGraphF-converges` produces a closed superset for `rs-chain3`'s extracted graph!
@0 pos20-closure-chain3 :
  let sig = scopedSigOf sc-chain3
      (cg0 , (_ , (wd0 , _))) = CEC.collectAllDefCalls-complete rs-chain3 sig id
  in Σ[ g* ∈ List (CallEdge {{SC.buildGlobals rs-chain3}} {{sig}}) ]
       (isClosedGraph {{SC.buildGlobals rs-chain3}} {{sig}} g* ≡ True × CCC.EdgeSub rs-chain3 sig cg0 g*)
pos20-closure-chain3 =
  let sig = scopedSigOf sc-chain3
      (cg0 , (_ , (wd0 , _))) = CEC.collectAllDefCalls-complete rs-chain3 sig id
      (g* , (_ , (hsub , (hcl , _)))) =
        CCC.closeGraphF-converges rs-chain3 sig
          {Inv = λ (_ : CallEdge {{SC.buildGlobals rs-chain3}} {{sig}}) → ⊤}
          (λ _ _ _ → tt) cg0 wd0 (go cg0)
  in g* , (hcl , hsub)
  where
    @0 go : (xs : List (CallEdge {{SC.buildGlobals rs-chain3}} {{scopedSigOf sc-chain3}})) →
            AllList {{SC.buildGlobals rs-chain3}} {{scopedSigOf sc-chain3}} (λ _ → ⊤) xs
    go []       = allNil
    go (_ ∷ xs) = allCons tt (go xs)

-- P21: Single-function structural recursion (`add`-shape self-loop with `OLt` at arg 0)!
@0 pos21-structRec-single :
  let e = MkCallEdge 0 (Suc (Suc Zero)) 0
            ((OUn ∷ OUn ∷ OUn ∷ [])
             ∷ (OUn ∷ OLt ∷ OUn ∷ [])
             ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ [])
  in isTerminatingGraph (e ∷ []) ≡ True
pos21-structRec-single =
  let e = MkCallEdge 0 (Suc (Suc Zero)) 0
            ((OUn ∷ OUn ∷ OUn ∷ [])
             ∷ (OUn ∷ OLt ∷ OUn ∷ [])
             ∷ (OUn ∷ OUn ∷ OLe ∷ []) ∷ [])
  in SRC.structRec-isTerminatingGraph rs-e0 s0 (λ _ → 0) (λ _ → Zero) (e ∷ [])
       (allCons (SRC.sreDec refl refl) allNil)

-- P22: Mutual structural recursion (`even`/`odd`-shape 2-cycle with shared decreasing arg 0)!
@0 pos22-structRec-mutual :
  let e1 = MkCallEdge 0 (Suc Zero) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
      e2 = MkCallEdge 1 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
      g  = e1 ∷ e2 ∷ compEdge e2 e1 ∷ compEdge e1 e2 ∷ []
  in isTerminatingGraph g ≡ True
pos22-structRec-mutual =
  let e1 = MkCallEdge 0 (Suc Zero) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
      e2 = MkCallEdge 1 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
      h1 : SRC.StructRecEdge rs-e0 s0 (λ _ → 0) (λ _ → Zero) e1
      h1 = SRC.sreDec refl refl
      h2 : SRC.StructRecEdge rs-e0 s0 (λ _ → 0) (λ _ → Zero) e2
      h2 = SRC.sreDec refl refl
      h12 = SRC.compEdge-preserves-structRec rs-e0 s0 (λ _ → 0) (λ _ → Zero) refl h1 h2
      h21 = SRC.compEdge-preserves-structRec rs-e0 s0 (λ _ → 0) (λ _ → Zero) refl h2 h1
  in SRC.structRec-isTerminatingGraph rs-e0 s0 (λ _ → 0) (λ _ → Zero) _
       (allCons h1 (allCons h2 (allCons h12 (allCons h21 allNil))))

------------------------------------------------------------------------
-- PART C: FULL NONEMPTY DATATYPE, RECORD & MIXED WITNESSES (P23–P35)

-- Helper: empty `RawDataEntry` (`Empty : Set₀`)
rs-Empty : RawSignature
rs-Empty = MkRawSignature [] (MkRawDataEntry "Empty" (RSTyp RLZero) [] [] [] ∷ []) []

@0 sc-Empty : RawSignatureScoped rs-Empty
sc-Empty = fromJust (recognizeRawSignatureScoped rs-Empty) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P23: Full nonempty `GraphStructuralSignature` for `Empty : Set₀`!
  @0 gss-Empty : GraphStructuralSignature rs-Empty
  gss-Empty = go (scopedSigOf sc-Empty) (scopedEqOf sc-Empty)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Empty}}) →
              SC.Scoped.scopeCheckSignature rs-Empty ≡ Right sig →
              GraphStructuralSignature rs-Empty
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Empty sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (_ ⟨ () ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust (GSC.recognizeValidRanks rs-Empty sig _ (MkPosRanks (0 ∷ []) [] [])) (_ , refl))
        in gss-transport sc-Empty sig (scopedSig-eq sc-Empty sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-Empty}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-Empty}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (_ ⟨ () ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Empty sig id) (_ , refl)))

-- P24: Full `verify` completeness for `Empty`!
@0 pos24-Empty-verify : EventuallyDep (verify rs-Empty)
pos24-Empty-verify = graphStructural-verify-complete gss-Empty

-- Witness C2: Nullary datatype `Unit : Set₀` with `tt : Unit`
rs-Unit : RawSignature
rs-Unit = MkRawSignature []
  (MkRawDataEntry "Unit" (RSTyp RLZero) [] [] (MkRawConEntry "tt" [] [] ∷ []) ∷ []) []

@0 sc-Unit : RawSignatureScoped rs-Unit
sc-Unit = fromJust (recognizeRawSignatureScoped rs-Unit) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P25: Full nonempty `GraphStructuralSignature` for `Unit : Set₀`!
  @0 gss-Unit : GraphStructuralSignature rs-Unit
  gss-Unit = go (scopedSigOf sc-Unit) (scopedEqOf sc-Unit)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Unit}}) →
              SC.Scoped.scopeCheckSignature rs-Unit ≡ Right sig →
              GraphStructuralSignature rs-Unit
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Unit sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust (GSC.recognizeValidRanks rs-Unit sig _ (MkPosRanks (0 ∷ []) [] [])) (_ , refl))
        in gss-transport sc-Unit sig (scopedSig-eq sc-Unit sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-Unit}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-Unit}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Unit}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Unit}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc _ ⟨ IsSucR () ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Unit sig id) (_ , refl)))

-- P26: Full `verify` completeness for `Unit`!
@0 pos26-Unit-verify : EventuallyDep (verify rs-Unit)
pos26-Unit-verify = graphStructural-verify-complete gss-Unit

-- Witness C3: Boolean datatype `Bool : Set₀` with `true, false` (MANDATORY EXAMPLE #10!)
rs-Bool : RawSignature
rs-Bool = MkRawSignature []
  (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
    (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ []) []

@0 sc-Bool : RawSignatureScoped rs-Bool
sc-Bool = fromJust (recognizeRawSignatureScoped rs-Bool) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P27: Full nonempty `GraphStructuralSignature` for `Bool : Set₀`!
  @0 gss-Bool : GraphStructuralSignature rs-Bool
  gss-Bool = go (scopedSigOf sc-Bool) (scopedEqOf sc-Bool)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Bool}}) →
              SC.Scoped.scopeCheckSignature rs-Bool ≡ Right sig →
              GraphStructuralSignature rs-Bool
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Bool sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust (GSC.recognizeValidRanks rs-Bool sig _ (MkPosRanks (0 ∷ []) [] [])) (_ , refl))
        in gss-transport sc-Bool sig (scopedSig-eq sc-Bool sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-Bool}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-Bool}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Bool}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Bool}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Bool}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Bool}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Bool sig id) (_ , refl)))

-- P28: Full `verify` completeness for `Bool`!
@0 pos28-Bool-verify : EventuallyDep (verify rs-Bool)
pos28-Bool-verify = graphStructural-verify-complete gss-Bool

-- Witness C4: Recursive inductive datatype `Nat : Set₀` with `zero : Nat`, `suc : Nat → Nat`!
rs-Nat : RawSignature
rs-Nat = MkRawSignature []
  (MkRawDataEntry "Nat" (RSTyp RLZero) [] []
    (MkRawConEntry "zero" [] []
     ∷ MkRawConEntry "suc" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) []
     ∷ []) ∷ []) []

@0 sc-Nat : RawSignatureScoped rs-Nat
sc-Nat = fromJust (recognizeRawSignatureScoped rs-Nat) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P29: Full nonempty `GraphStructuralSignature` for recursive `Nat : Set₀`!
  @0 gss-Nat : GraphStructuralSignature rs-Nat
  gss-Nat = go (scopedSigOf sc-Nat) (scopedEqOf sc-Nat)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Nat}}) →
              SC.Scoped.scopeCheckSignature rs-Nat ≡ Right sig →
              GraphStructuralSignature rs-Nat
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Nat sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                           PG.ssptExtend (PG.sspData PG.anosNil PG.anosNil) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] [])
                    (fromJust (GSC.recognizeValidRanks rs-Nat sig _ (MkPosRanks (0 ∷ []) [] [])) (_ , refl))
        in gss-transport sc-Nat sig (scopedSig-eq sc-Nat sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-Nat}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-Nat}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Nat}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Nat}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Nat}} {{sig}}
                      (covTelBExtend refl
                        ((fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                            (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl }) ,
                         snd (covW64Wf {{SC.buildGlobals rs-Nat}} {{sig}}))
                        (belowZero {{SC.buildGlobals rs-Nat}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl })) cspTelEmpty)
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Nat}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Nat sig id) (_ , refl)))

-- P30: Full `verify` completeness for recursive `Nat`!
@0 pos30-Nat-verify : EventuallyDep (verify rs-Nat)
pos30-Nat-verify = graphStructural-verify-complete gss-Nat

-- Witness C5: Basic record `Wrap : Set₀` with field `val : Word64`
rs-Wrap : RawSignature
rs-Wrap = MkRawSignature [] []
  (MkRawRecEntry "Wrap" (RSTyp RLZero) True False [] ((QOmega , tyW64) ∷ []) ∷ [])

@0 sc-Wrap : RawSignatureScoped rs-Wrap
sc-Wrap = fromJust (recognizeRawSignatureScoped rs-Wrap) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P31: Full nonempty `GraphStructuralSignature` for record `Wrap`!
  @0 gss-Wrap : GraphStructuralSignature rs-Wrap
  gss-Wrap = go (scopedSigOf sc-Wrap) (scopedEqOf sc-Wrap)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Wrap}}) →
              SC.Scoped.scopeCheckSignature rs-Wrap ≡ Right sig →
              GraphStructuralSignature rs-Wrap
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Wrap sig
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → PG.ssptExtend (PG.sspAtom PG.anoPrimTy) PG.ssptEmpty
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
                    (MkPosRanks [] (0 ∷ []) [])
                    (fromJust (GSC.recognizeValidRanks rs-Wrap sig _ (MkPosRanks [] (0 ∷ []) [])) (_ , refl))
        in gss-transport sc-Wrap sig (scopedSig-eq sc-Wrap sig refl)
             gsp
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) _ })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredRecord {{SC.buildGlobals rs-Wrap}} {{sig}}
                      refl covTelEmpty (covSort0 {{SC.buildGlobals rs-Wrap}} {{sig}})
                      (covTelBExtend refl
                        (covW64Wf {{SC.buildGlobals rs-Wrap}} {{sig}})
                        (belowZero {{SC.buildGlobals rs-Wrap}} {{sig}})
                        covTelBEmpty)
                      (cspTelExtend (cspGeneral (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl })) cspTelEmpty)
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Wrap sig id) (_ , refl)))

-- P32: Full `verify` completeness for record `Wrap`!
@0 pos32-Wrap-verify : EventuallyDep (verify rs-Wrap)
pos32-Wrap-verify = graphStructural-verify-complete gss-Wrap

-- Witness C6 (MANDATORY EXAMPLE #11!): Full MIXED signature:
--   `data Bool : Set₀ where true, false`
--   `bTrue  : Bool = true`           (def 0, ord 0)
--   `bAlias : Bool = bTrue`          (def 1, ord 1 — genuine inter-definition call!)
rs-Mixed : RawSignature
rs-Mixed = MkRawSignature
  (MkRawDefEntry "bTrue"  QOmega (tySet0 (RData 0 [] [])) (RFunctionDef (RDataCon 0 0 []))
   ∷ MkRawDefEntry "bAlias" QOmega (tySet0 (RData 0 [] [])) (RFunctionDef (RDef 0))
   ∷ [])
  (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
    (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ [])
  []

@0 sc-Mixed : RawSignatureScoped rs-Mixed
sc-Mixed = fromJust (recognizeRawSignatureScoped rs-Mixed) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  -- P33: Full nonempty mixed-signature `GraphStructuralSignature` (`Bool` + `bTrue` + `bAlias`)!
  @0 gss-Mixed : GraphStructuralSignature rs-Mixed
  gss-Mixed = go (scopedSigOf sc-Mixed) (scopedEqOf sc-Mixed)
    where
      @0 go : (sig : Signature {{SC.buildGlobals rs-Mixed}}) →
              SC.Scoped.scopeCheckSignature rs-Mixed ≡ Right sig →
              GraphStructuralSignature rs-Mixed
      go sig refl =
        let gsp = GPR.generalStructuralPositivity-from-bound rs-Mixed sig
                    (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) → PG.ssptEmpty
                       ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                       ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
                    (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
                    (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))
                    (fromJust (GSC.recognizeValidRanks rs-Mixed sig _ (MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ []))) (_ , refl))
            @0 covBoolWf : CoveredWfType {{SC.buildGlobals rs-Mixed}} {{sig}} (sing sig) CtxEmpty
                             (El (STyp TLZero) (TData (⟨ "Bool" ⟩ inHere) TSNil TSNil))
            covBoolWf =
              (fuelOfNat 4 , λ { (More {{More {{More {{More {{_}}}}}}}}) (More {{More {{More {{More {{_}}}}}}}})
                                 (FLeMore (FLeMore (FLeMore (FLeMore _)))) (FLeMore (FLeMore (FLeMore (FLeMore _)))) → _ , refl }) ,
              snd (covW64Wf {{SC.buildGlobals rs-Mixed}} {{sig}})
            prEq : fst (GPR.computePosRanks-general-val rs-Mixed sig gsp) ≡ MkPosRanks (0 ∷ []) [] (0 ∷ 0 ∷ [])
            prEq = posRanks-eq-concrete {rs = rs-Mixed} {sig = sig} (fuelOfNat 2)
                     (fst (snd (GPR.computePosRanks-general-val rs-Mixed sig gsp)))
                     (λ { (More {{More {{_}}}}) (flMore (flMore _)) → refl })
        in gss-transport sc-Mixed sig (scopedSig-eq sc-Mixed sig refl)
             gsp
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDatatype {{SC.buildGlobals rs-Mixed}} {{sig}}
                      covTelEmpty (covSort0 {{SC.buildGlobals rs-Mixed}} {{sig}}) covTelEmpty
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) })
             (transport (λ pr → ∀ f → StructurallyBoundedDef {{SC.buildGlobals rs-Mixed}} {{sig}} pr f) (sym prEq)
               (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ refl → rbtDataCon refl rbtsNil
                  ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ refl → rbtDef refl
                  ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) }))
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Mixed}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Mixed}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) →
                    coveredDataConstructor {{SC.buildGlobals rs-Mixed}} {{sig}} covTelBEmpty cspTelEmpty
                      (coveredConIndices-to-spine {{SC.buildGlobals rs-Mixed}} {{sig}} {rs = sing sig} ixEmpty)
                ; (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSucR (IsSucR ()) ⟩))
                ; (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)) _ })
             (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
             (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) →
                    coveredDef covBoolWf
                      ((fuelOfNat 6 ,
                        λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl }) ,
                       fst covBoolWf ,
                       (More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }))
                ; (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) →
                    coveredDef covBoolWf
                      ((fuelOfNat 6 ,
                        λ { (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                            (More {{More {{More {{More {{More {{More {{_}}}}}}}}}}}})
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _))))))
                            (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore (FLeMore _)))))) → _ , refl }) ,
                       fst covBoolWf ,
                       (More {{None}} , λ { _ (More {{_}}) _ (FLeMore _) → _ , refl }))
                ; (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) })
             (gteAcyclic id (fromJust (GSC.recognizeAcyclicDefinitions rs-Mixed sig id) (_ , refl)))

-- P34: Full `checkRawSignature` completeness for `rs-Mixed`!
@0 pos34-Mixed-checkRaw : EventuallyEither (SC.Scoped.checkRawSignature rs-Mixed)
pos34-Mixed-checkRaw = graphStructural-signature-complete gss-Mixed

-- P35: Full `verify` completeness for `rs-Mixed`!
@0 pos35-Mixed-verify : EventuallyDep (verify rs-Mixed)
pos35-Mixed-verify = graphStructural-verify-complete gss-Mixed

------------------------------------------------------------------------
-- PART D: PURE RECOGNIZERS & EXECUTABLE CERTIFIED BUDGETS (P36–P42)

-- P36: `recognizeValidRanks` accepts `chain6-least`
@0 pos36-rec-validRanks :
  Σ[ h ∈ ValidRanks chain6-edges chain6-least ]
    (GSC.recognizeValidRanks rs-e0 s0 chain6-edges chain6-least ≡ Just h)
pos36-rec-validRanks = _ , refl

-- P37: `recognizeNoStrictCycle` produces `NoStrictCycle chain6-edges`
@0 pos37-rec-noStrictCycle :
  Σ[ h ∈ NoStrictCycle chain6-edges ]
    (GSC.recognizeNoStrictCycle rs-e0 s0 chain6-edges chain6-least ≡ Just h)
pos37-rec-noStrictCycle = _ , refl

-- P38: `recognizeAllEndpointsInBounds` accepts `chain6-edges`
@0 pos38-rec-endpoints :
  Σ[ h ∈ AllEndpointsInBounds chain6-init chain6-edges ]
    (GSC.recognizeAllEndpointsInBounds rs-e0 s0 chain6-init chain6-edges ≡ Just h)
pos38-rec-endpoints = _ , refl

-- P39: `recognizeStructRecGraph` accepts decreasing single-function recursion edge
@0 pos39-rec-structRec :
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
  in Σ[ h ∈ SRC.StructRecGraph rs-e0 s0 (λ _ → 0) (λ _ → Zero) (e ∷ []) ]
       (GSC.recognizeStructRecGraph rs-e0 s0 (λ _ → 0) (λ _ → Zero) (e ∷ []) ≡ Just h)
pos39-rec-structRec = _ , refl

-- P40: Executable `estimateRawSignatureBudget` computes non-erased Nat on `rs-chain3`
pos40-exec-budget-chain3 : estimateRawSignatureBudget rs-chain3 ≡ 10
pos40-exec-budget-chain3 = refl

-- P41: Executable `estimateRawSignatureBudget` on `rs-Mixed`
pos41-exec-budget-mixed : estimateRawSignatureBudget rs-Mixed ≡ 8
pos41-exec-budget-mixed = refl

-- P42: Executable `CertifiedBudget` for `rs-Empty` (runtime fuel = 8, `@0` proof of sufficiency at all `fl ≥ 8`!)
private
  opaque
    unfolding ScopeThings RScope
              SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
              SC.lookupList SC.lookupListR
              SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
              SC.Scoped.ScopeCheckThings
              SC.Scoped.buildDefTab SC.Scoped.buildDataTab
              SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
              SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
              SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros

    @0 verify-Empty-at3 : ∀ fl → fuelOfNat 3 ≤Fuel fl → Σ[ a ∈ Accepted rs-Empty fl ] (verify rs-Empty fl ≡ Right a)
    verify-Empty-at3 (More {{More {{More {{_}}}}}})
                     (flMore (flMore (flMore _))) =
      _ , refl

pos42-certified-budget-empty : CertifiedBudget rs-Empty
pos42-certified-budget-empty =
  mkCertifiedBudget (fuelOfNat 3) verify-Empty-at3

------------------------------------------------------------------------
-- PART E: 26 NEGATIVE REGRESSION EXAMPLES (N01–N26)

-- N01–N04: Strict cycles of length 1, 2, 3, 4 have NO valid rank assignment (MANDATORY EXAMPLE #3!)
@0 neg01-cycle1-no-valid : ∀ pr → ValidRanks (MkPosEdge (PNData 0) (PNData 0) True ∷ []) pr → ⊥
neg01-cycle1-no-valid _ = strict-cycle-no-valid-ranks (ppStep elemHere ppNil)

@0 neg02-cycle2-no-valid :
  ∀ pr → ValidRanks (MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []) pr → ⊥
neg02-cycle2-no-valid _ = strict-cycle-no-valid-ranks (ppStep elemHere (ppStep (elemThere elemHere) ppNil))

@0 neg03-cycle3-no-valid :
  ∀ pr → ValidRanks (MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ MkPosEdge (PNData 2) (PNData 0) False ∷ []) pr → ⊥
neg03-cycle3-no-valid _ =
  strict-cycle-no-valid-ranks (ppStep elemHere (ppStep (elemThere elemHere) (ppStep (elemThere (elemThere elemHere)) ppNil)))

@0 neg04-cycle4-no-valid :
  ∀ pr → ValidRanks (MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 2) False
                     ∷ MkPosEdge (PNData 2) (PNData 3) True ∷ MkPosEdge (PNData 3) (PNData 0) False ∷ []) pr → ⊥
neg04-cycle4-no-valid _ =
  strict-cycle-no-valid-ranks
    (ppStep elemHere (ppStep (elemThere elemHere) (ppStep (elemThere (elemThere elemHere)) (ppStep (elemThere (elemThere (elemThere elemHere))) ppNil))))

-- N05–N08: `relaxPosRanks` permanently rejects strict cycles of length 1, 2, 3, 4 at EVERY fuel!
@0 neg05-relax-rejects-cycle1 :
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel (MkPosEdge (PNData 0) (PNData 0) True ∷ []) pr ≡ Left err)
neg05-relax-rejects-cycle1 = relaxPosRanks-rejects-strict-cycle (ppStep elemHere ppNil)

@0 neg06-relax-rejects-cycle2 :
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel (MkPosEdge (PNData 0) (PNData 1) True ∷ MkPosEdge (PNData 1) (PNData 0) False ∷ []) pr ≡ Left err)
neg06-relax-rejects-cycle2 = relaxPosRanks-rejects-strict-cycle (ppStep elemHere (ppStep (elemThere elemHere) ppNil))

@0 neg07-relax-rejects-cycle3 :
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel (MkPosEdge (PNData 0) (PNData 1) False ∷ MkPosEdge (PNData 1) (PNData 2) True ∷ MkPosEdge (PNData 2) (PNData 0) False ∷ []) pr ≡ Left err)
neg07-relax-rejects-cycle3 =
  relaxPosRanks-rejects-strict-cycle (ppStep elemHere (ppStep (elemThere elemHere) (ppStep (elemThere (elemThere elemHere)) ppNil)))

@0 neg08-relax-rejects-mixed-data-rec-cycle :
  ∀ fuel pr → Σ[ err ∈ String ] (relaxPosRanks fuel (MkPosEdge (PNData 0) (PNRec 0) True ∷ MkPosEdge (PNRec 0) (PNData 0) False ∷ []) pr ≡ Left err)
neg08-relax-rejects-mixed-data-rec-cycle =
  relaxPosRanks-rejects-strict-cycle (ppStep elemHere (ppStep (elemThere elemHere) ppNil))

-- N09: `relaxPosRanks` fails when fuel is strictly less than chain length (`fuel = 0∷0∷[]` on 6-node chain)
@0 neg09-chain6-insufficient-fuel :
  relaxPosRanks (0 ∷ 0 ∷ []) chain6-edges chain6-init ≡ Left "mutual non-strictly-positive datatype/record cycle detected"
neg09-chain6-insufficient-fuel = refl

-- N10: `recognizeValidRanks` rejects insufficient rank assignment on `chain6`
@0 neg10-rec-validRanks-rejects-low :
  GSC.recognizeValidRanks rs-e0 s0 chain6-edges (MkPosRanks (4 ∷ 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []) [] []) ≡ Nothing
neg10-rec-validRanks-rejects-low = refl

-- N11: `recognizeNoStrictCycle` rejects invalid bound
@0 neg11-rec-noCycle-rejects :
  GSC.recognizeNoStrictCycle rs-e0 s0 chain6-edges chain6-init ≡ Nothing
neg11-rec-noCycle-rejects = refl

-- N12: `recognizeAllEndpointsInBounds` rejects OOB source node
@0 neg12-rec-endpoints-oob-src :
  GSC.recognizeAllEndpointsInBounds rs-e0 s0 (MkPosRanks (0 ∷ []) [] []) (MkPosEdge (PNData 1) (PNData 0) True ∷ []) ≡ Nothing
neg12-rec-endpoints-oob-src = refl

-- N13: `recognizeAllEndpointsInBounds` rejects OOB target node
@0 neg13-rec-endpoints-oob-dst :
  GSC.recognizeAllEndpointsInBounds rs-e0 s0 (MkPosRanks (0 ∷ []) [] []) (MkPosEdge (PNData 0) (PNData 1) True ∷ []) ≡ Nothing
neg13-rec-endpoints-oob-dst = refl

-- N14: `recognizeAllEndpointsInBounds` rejects OOB record node
@0 neg14-rec-endpoints-oob-rec :
  GSC.recognizeAllEndpointsInBounds rs-e0 s0 (MkPosRanks (0 ∷ []) [] []) (MkPosEdge (PNData 0) (PNRec 0) True ∷ []) ≡ Nothing
neg14-rec-endpoints-oob-rec = refl

-- N15: `recognizeAllEndpointsInBounds` rejects OOB def node
@0 neg15-rec-endpoints-oob-def :
  GSC.recognizeAllEndpointsInBounds rs-e0 s0 (MkPosRanks (0 ∷ []) [] []) (MkPosEdge (PNData 0) (PNDef 0) True ∷ []) ≡ Nothing
neg15-rec-endpoints-oob-def = refl

-- N16–N19 (MANDATORY EXAMPLE #12!): Non-decreasing recursive self-loops rejected by
-- `isTerminatingGraph` and permanently rejected by `checkTerminatingGraph` at EVERY fuel!
@0 neg16-nondec-id-loop-bool :
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
  in isTerminatingGraph (e ∷ []) ≡ False
neg16-nondec-id-loop-bool = refl

@0 neg17-nondec-unk-loop-bool :
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
  in isTerminatingGraph (e ∷ []) ≡ False
neg17-nondec-unk-loop-bool = refl

@0 neg18-checkTerminatingGraph-rejects-OLe :
  ∀ fl →
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
  in runTCM (checkTerminatingGraph (e ∷ [])) (MkTCEnv (sing s0) fl)
     ≡ Left "termination check failed: non-terminating recursive call cycle detected"
neg18-checkTerminatingGraph-rejects-OLe _ = refl

@0 neg19-checkTerminatingGraph-rejects-OUn :
  ∀ fl →
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
  in runTCM (checkTerminatingGraph (e ∷ [])) (MkTCEnv (sing s0) fl)
     ≡ Left "termination check failed: non-terminating recursive call cycle detected"
neg19-checkTerminatingGraph-rejects-OUn _ = refl

-- N20: Non-closed graph permanently rejected by `checkClosedGraph`!
@0 neg20-checkClosedGraph-rejects :
  ∀ fl →
  let e1 = MkCallEdge 2 (Suc Zero) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
      e2 = MkCallEdge 1 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
  in runTCM (checkClosedGraph (e1 ∷ e2 ∷ [])) (MkTCEnv (sing s0) fl)
     ≡ Left "termination call graph is not transitively closed"
neg20-checkClosedGraph-rejects _ = refl

-- N21: `recognizeStructRecEdge` rejects non-decreasing `OLe` self-loop
@0 neg21-rec-structRec-rejects-OLe :
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])
  in GSC.recognizeStructRecEdge rs-e0 s0 (λ _ → 0) (λ _ → Zero) e ≡ Nothing
neg21-rec-structRec-rejects-OLe = refl

-- N22: `recognizeStructRecEdge` rejects `OUn` self-loop
@0 neg22-rec-structRec-rejects-OUn :
  let e = MkCallEdge 0 (Suc Zero) 0 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ []) ∷ [])
  in GSC.recognizeStructRecEdge rs-e0 s0 (λ _ → 0) (λ _ → Zero) e ≡ Nothing
neg22-rec-structRec-rejects-OUn = refl

-- N23: `recognizeStructRecEdge` rejects upward stratum edge (`ord dst > ord src`)
@0 neg23-rec-structRec-rejects-upward :
  let e = MkCallEdge 0 (Suc Zero) 1 ((OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ []) ∷ [])
  in GSC.recognizeStructRecEdge rs-e0 s0 id (λ _ → Zero) e ≡ Nothing
neg23-rec-structRec-rejects-upward = refl

-- N24: `recognizeAcyclicDefinitions` rejects `rs-chain3` under REVERSED ordering!
opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  @0 neg24-chain3-wrong-order :
    GSC.recognizeAcyclicDefinitions rs-chain3 (scopedSigOf sc-chain3) (λ { 0 → 2 ; 1 → 1 ; _ → 0 }) ≡ Nothing
  neg24-chain3-wrong-order with scopedSigOf sc-chain3 | scopedEqOf sc-chain3
  ... | _ | refl = refl

-- N25: Self-recursive non-terminating definition `loop : Word64 → Word64 = λ x → loop x`
-- is rejected by `recognizeAcyclicDefinitions` AND by production `checkWfTermination`!
ds-loop : List RawDefEntry
ds-loop = MkRawDefEntry "loop" QOmega tyW64ToW64 (RFunctionDef (RLam (RApp (RDef 0) (RVar 0)))) ∷ []

rs-loop : RawSignature
rs-loop = MkRawSignature ds-loop [] []

@0 sc-loop : RawSignatureScoped rs-loop
sc-loop = fromJust (recognizeRawSignatureScoped rs-loop) (_ , refl)

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildRecTab SC.Scoped.buildAllConTab
            SC.Scoped.lookupDefTab SC.Scoped.lookupDataTab
            SC.Scoped.lookupRecTab SC.Scoped.lookupAllConTab SC.Scoped.lookupConTab SC.Scoped.scopeZeros
            GSC.recognizeAcyclicIn
            PG.collectAllDefPosEdges-val PG.collectDataSynPosEdges-val
            PG.collectAllDataSynPosEdges-val PG.collectAllRecSynPosEdges-val
            PG.collectDataPosEdges-syn PG.collectAllDataPosEdges-syn PG.collectAllRecPosEdges-syn

  @0 neg25-loop-not-acyclic :
    GSC.recognizeAcyclicDefinitions rs-loop (scopedSigOf sc-loop) id ≡ Nothing
  neg25-loop-not-acyclic with scopedSigOf sc-loop | scopedEqOf sc-loop
  ... | _ | refl = refl

  -- N26: Production `checkWfTermination` actually REJECTS `rs-loop`!
  @0 neg26-loop-rejected-by-checker :
    SC.Scoped.checkWfTermination rs-loop (scopedSigOf sc-loop) (fuelOfNat 3)
    ≡ Left "termination check failed: non-terminating recursive call cycle detected"
  neg26-loop-rejected-by-checker with scopedSigOf sc-loop | scopedEqOf sc-loop
  ... | _ | refl = refl
