{-# OPTIONS --erasure #-}

-- Five checked compiler examples. Each instantiates the production theorem
-- using a certificate for every definition in the erased table. The final
-- modules connect these results to the executable's optimized outputs.
--
--   The 5 Challenge Examples:
--     1. `Ex1_IdBool`  : Boolean identity (`idBool : Bool → Bool`, directly refuting old `IsQOmegaFn`!)
--     2. `Ex2_PolyId`  : Polymorphic identity (`polyId : (A : Set₀) → A → A`, type erasure + Pass 2!)
--     3. `Ex3_Const0`  : Constant function with `@0` (`const0 : Bool → (@0 Bool) → Bool`, `@0` + Pass 2!)
--     4. `Ex4_NotBool` : Boolean negation (`notBool : Bool → Bool`, `TCase` + branches!)
--     5. `Ex5_VecHead` : Indexed `Vec.head` (`vhead : (A : Set₀) → (@0 n : Nat) → Vec A (suc n) → A`,
--                        indexed matching + impossible `vnil` branch + Pass 2 + Pass 3 field stripping!)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR using (lowerSig)
open import Agda.Core.Syntax.CoreHaskell using (HGlobal; nameInIdx; lowerSigToH)
open import Agda.Core.Metatheory.CoreHaskellCorrectness
  using ( EvalHObs; lowerObs; eTerm-to-core-haskell-preserves-obs )
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Erasure using (QEEmpty; QEExtend)
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.ErasureCertificate
open import Agda.Core.Metatheory.QuantityPolicy
open import Agda.Core.Metatheory.ErasureCorrectness
  using (QDefErased; QDEFun; QELam0; QELamΩ; QEVar; QEApp; QEApp0; QEDef; QEBox
        ; QEDataCon; QENil; QECons; QECons0; QECase; QEBsCons; QEBsNil; QEBBranch; QEBAbsurd)
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( EvalE; EvalE-det; EvDefSome; EvAppBeta; EvCon; EvLam; EvCaseBranch; EvBox )
open import Agda.Core.Metatheory.ErasureCorrectness
  using ( EvalC; EvCDefSome; EvCAppBeta; EvCDataCon; EvCLam; EvCCaseBranch )
open import Agda.Core.Metatheory.TypedErasure
  using ( TErases; TErasesTermS; TErasesBranch; TErasesBrs
        ; TENil; TECons; TECons0; TEVar; TEDef; TEDataCon; TELam; TEApp; TEApp0
        ; TECase; TEBBranch; TEBAbsurd; TEBsNil; TEBsCons; TEBoxType; TEConv
        ; TDefErased; TDEFun )
open import Agda.Core.Metatheory.ObservableCorrectness
  using ( ObsVal; OVErased; OVCon; maskObsVal
        ; EvalCObs; EvalCObsS; OCCon; OCSNil; OCSConsΩ; OCSCons0
        ; EvalEObs; EvalEObsList; OEErased; OECon; OENil; OECons )
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (defMaskOf)
open import Agda.Core.Metatheory.OptimizerAnalysisCorrectness
  using (ConMaskCompatBodies; ConMaskCompat; ConMaskCompatList; ConMaskCompatBr; ConMaskCompatBrs)
open import Agda.Core.Metatheory.ProductionCorrectness as PC

module Agda.Core.Metatheory.Examples where

---------------------------------------------------------------------------------------------------
                                  {- Shared Helpers & Fuel -}
---------------------------------------------------------------------------------------------------

fuelN : Nat → Fuel
fuelN 0       = None
fuelN (suc n) = More {{fuelN n}}

fuel50 : Fuel
fuel50 = fuelN 10

isRight : ∀ {A B : Set} → Either A B → Set
isRight (Left _)  = ⊥
isRight (Right _) = ⊤

getRight : ∀ {A B : Set} (e : Either A B) → isRight e → B
getRight (Right b) _ = b

getRight-eq : ∀ {A B : Set} (e : Either A B) (h : isRight e) → e ≡ Right (getRight e h)
getRight-eq (Right _) _ = refl

getRight-pair-sig : ∀ {A B : Set} {C : @0 B → Set} (e : Either A (Σ B C)) (h : isRight e)
                  → e ≡ Right (fst (getRight e h) , snd (getRight e h))
getRight-pair-sig (Right (_ , _)) _ = refl

getRight-pair-at : ∀ {A B : Set} {C : @0 B → Set} (e : Either A (Σ B C)) (h : isRight e) (s : B)
                 → fst (getRight e h) ≡ s
                 → Σ[ w ∈ C s ] (e ≡ Right (s , w))
getRight-pair-at (Right (_ , w)) _ _ refl = w , refl

rSet0 : RawSort
rSet0 = RSTyp RLZero

rSet1 : RawSort
rSet1 = RSTyp (RLSuc RLZero)

rType0 : RawType
rType0 = REl rSet1 (RSort rSet0)

rawBoolData : RawDataEntry
rawBoolData = MkRawDataEntry "Bool" rSet0 [] []
  ( MkRawConEntry "true"  [] []
  ∷ MkRawConEntry "false" [] []
  ∷ [] )

rawNatData : RawDataEntry
rawNatData = MkRawDataEntry "Nat" rSet0 [] []
  ( MkRawConEntry "zero" [] []
  ∷ MkRawConEntry "suc"  ((QOmega , REl rSet0 (RData 0 [] [])) ∷ []) []
  ∷ [] )

rBoolTy : Nat → RawType
rBoolTy dIdx = REl rSet0 (RData dIdx [] [])

rNatTy : Nat → RawType
rNatTy dIdx = REl rSet0 (RData dIdx [] [])

---------------------------------------------------------------------------------------------------
          {- Example 1: Boolean Identity (`idBool : Bool → Bool`, `main : Bool = idBool true`) -}
---------------------------------------------------------------------------------------------------

module Ex1_IdBool where
  rs : RawSignature
  rs = MkRawSignature
    ( MkRawDefEntry "idBool" QOmega
        (REl rSet0 (RPi QOmega (rBoolTy 0) (rBoolTy 0)))
        (RFunctionDef (RLam (RVar 0)))
    ∷ MkRawDefEntry "main" QOmega
        (rBoolTy 0)
        (RFunctionDef (RApp (RDef 0) (RDataCon 0 0 [])))
    ∷ [] )
    (rawBoolData ∷ [])
    []

  open SC.Scoped rs
  open PC.WithRawSig rs

  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings deriveTable tErasedTabToErasedTab eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs

    @0 dBool : NameData
    dBool = ⟨ "Bool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 cTrue : NameDataCon dBool
    cTrue = ⟨ "true" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 fId : NameIn defScope
    fId = ⟨ "idBool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 fMain : NameIn defScope
    fMain = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

    -- 1. Production kernel verification (`checkRawSignature`) SUCCEEDS!
    sig : Signature
    sig = getRight scopeCheckSignature tt

    checkedRes : Either String (Σ[ s ∈ Signature ] WfFullSignature s)
    checkedRes = checkRawSignature fuel50

    ex1-check-ok : isRight checkedRes
    ex1-check-ok = tt

    @0 automatic-build : isRight (compileCertified fuel50)
    automatic-build = tt

    wfsig : WfFullSignature sig
    wfsig = snd (getRight checkedRes ex1-check-ok)

    -- 2. Production erasure (`eraseSignature`) SUCCEEDS!
    erasedRes : Either String (ErasedDefTab sig defScope id)
    erasedRes = eraseSignature sig fuel50

    ex1-erase-ok : isRight erasedRes
    ex1-erase-ok = tt

    etab : ErasedDefTab sig defScope id
    etab = getRight erasedRes ex1-erase-ok

    -- 3. Production 3-pass optimizer (`optimizeErasedSignature`) runs to completion!
    optDefs : List (Maybe (ETerm mempty))
    optDefs = optimizeErasedSignature sig fuel50 etab

    -- 4. CONCRETE, ZERO-ASSUMPTION `TDefErased` for EVERY definition (`idBool` & `main`)!
    --    Directly proves what old `IsQOmegaFn` could NOT prove for `idBool`!
    @0 ex1-tdef : (f : NameIn defScope) → TDefErased {{sig = sig}} f (lookupErasedTab etab f)
    ex1-tdef (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      TDEFun fId refl refl
        (TEConv {{sig = sig}}
          (TELam {{sig = sig}} (TEVar {{sig = sig}} (⟨ "x" ⟩ inHere) refl))
          (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl))
    ex1-tdef (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      TDEFun fMain refl refl
        (TEApp {{sig = sig}}
          (TEDef {{sig = sig}} fId refl)
          (TEDataCon {{sig = sig}} dBool cTrue TENil))
    ex1-tdef (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    -- 5. CONCRETE `ConMaskCompatBodies` witness (trivial — no branches)!
    @0 ex1-compat :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fuel50 singDataScope id
      in ConMaskCompatBodies cMasks0 bodies2
    ex1-compat = tt , ((tt , tt) , tt)

    -- 6. CONCRETE Core deep evaluation: `main ⇓ true`!
    @0 ex1-evalC : EvalCObs {{sig = sig}} (TDef fMain) (OVCon dBool cTrue [])
    ex1-evalC =
      OCCon cTrue refl
        (EvCDefSome refl
          (EvCAppBeta (EvCDefSome refl EvCLam) EvCDataCon))
        OCSNil

    @0 ex1-certificate : Certificate {{sig = sig}} (lookupErasedTab etab)
    ex1-certificate = fromTable etab tt

    @0 reject-all-box : Certificate {{sig = sig}} (λ _ → Just EBox) → ⊥
    reject-all-box h with certificate-sound {{sig = sig}} {f = fMain} h refl ex1-evalC
    ... | OECon ev _ with EvalE-det ev (EvDefSome refl EvBox)
    ...   | ()

    -- 7. Instantiate `production-compiler-correctness` on `Ex1_IdBool`!
    @0 ex1-prod-correct :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
    ex1-prod-correct =
      let (wf , eqC) = getRight-pair-at checkedRes ex1-check-ok sig refl
      in production-compiler-correctness fuel50 {sig = sig} {wfsig = wf} {etab = etab}
           eqC (getRight-eq erasedRes ex1-erase-ok)
           fMain ex1-certificate refl refl ex1-evalC

    -- 8. Exact optimized `λ□` output & direct UNCONDITIONAL evaluation check!
    @0 ex1-opt-target : List (Maybe (ETerm mempty))
    ex1-opt-target =
        Just (ELam "x" (EVar (⟨ "x" ⟩ inHere)))
      ∷ Just (EApp (EDef fId) (ECon dBool cTrue []))
      ∷ []

    @0 ex1-opt-eq : optDefs ≡ ex1-opt-target
    ex1-opt-eq = refl

    @0 ex1-direct-evalE :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
    ex1-direct-evalE =
      transport (λ ds → EvalEObs {{sig = sig}} (λ g → lookupOptList ds (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue []))
                (sym ex1-opt-eq)
                (OECon {{sig = sig}} (EvDefSome refl (EvAppBeta (EvDefSome refl EvLam) EvCon)) (OENil {{sig = sig}}))

    -- 9. UNCONDITIONAL lowering of Ex1_IdBool all the way to Unscoped Core-Haskell (`EvalHObs`)!
    @0 ex1-direct-evalH :
        EvalHObs {{sig = sig}}
          (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optDefs (value (proj₂ g)))))
          [] (HGlobal (nameInIdx fMain))
          (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
    ex1-direct-evalH = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex1-direct-evalE

    -- 10. End-to-end 6-stage `production-to-core-haskell-correctness` directly through
    --     `eraseTypedSignature` on `Ex1_IdBool` using the structural checker
    @0 ex1-typed-erasedRes : Either String (TErasedDefTab sig defScope id)
    ex1-typed-erasedRes = eraseTypedSignature sig fuel50 (fst (getRight-pair-at checkedRes ex1-check-ok sig refl))

    @0 ex1-typed-erase-ok : isRight ex1-typed-erasedRes
    ex1-typed-erase-ok = tt

    @0 ex1-typed-core-haskell-correct :
        let tetab   = getRight ex1-typed-erasedRes ex1-typed-erase-ok
            etabT   = tErasedTabToErasedTab tetab
            optT    = optimizeErasedSignature sig fuel50 etabT
            hsigT   = lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optT (value (proj₂ g))))
        in EvalHObs {{sig = sig}} hsigT [] (HGlobal (nameInIdx fMain))
             (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
    ex1-typed-core-haskell-correct =
      let (wf , eqC) = getRight-pair-at checkedRes ex1-check-ok sig refl
          tetab = getRight ex1-typed-erasedRes ex1-typed-erase-ok
      in production-to-core-haskell-correctness fuel50 {sig = sig} {wfsig = wf} {tetab = tetab}
           eqC (getRight-eq ex1-typed-erasedRes ex1-typed-erase-ok)
           fMain (fromTable (tErasedTabToErasedTab tetab) tt) refl refl ex1-evalC

---------------------------------------------------------------------------------------------------
    {- Example 2: Polymorphic Identity (`polyId : (A : Set₀) → A → A`, `main = polyId Bool true`) -}
---------------------------------------------------------------------------------------------------

module Ex2_PolyId where
  rs : RawSignature
  rs = MkRawSignature
    ( MkRawDefEntry "polyId" QOmega
        (REl rSet1 (RPi QOmega rType0
                     (REl rSet0 (RPi QOmega (REl rSet0 (RVar 0)) (REl rSet0 (RVar 1))))))
        (RFunctionDef (RLam (RLam (RVar 0))))
    ∷ MkRawDefEntry "main" QOmega
        (rBoolTy 0)
        (RFunctionDef (RApp (RApp (RDef 0) (RData 0 [] [])) (RDataCon 0 0 [])))
    ∷ [] )
    (rawBoolData ∷ [])
    []

  open SC.Scoped rs
  open PC.WithRawSig rs

  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs

    @0 dBool : NameData
    dBool = ⟨ "Bool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 cTrue : NameDataCon dBool
    cTrue = ⟨ "true" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 fPoly : NameIn defScope
    fPoly = ⟨ "polyId" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 fMain : NameIn defScope
    fMain = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs dBool cTrue fPoly fMain

    sig : Signature
    sig = getRight scopeCheckSignature tt

    checkedRes : Either String (Σ[ s ∈ Signature ] WfFullSignature s)
    checkedRes = checkRawSignature fuel50

    ex2-check-ok : isRight checkedRes
    ex2-check-ok = tt

    wfsig : WfFullSignature sig
    wfsig = snd (getRight checkedRes ex2-check-ok)

    erasedRes : Either String (ErasedDefTab sig defScope id)
    erasedRes = eraseSignature sig fuel50

    ex2-erase-ok : isRight erasedRes
    ex2-erase-ok = tt

    etab : ErasedDefTab sig defScope id
    etab = getRight erasedRes ex2-erase-ok

    -- Pass 2 ACTUALLY strips `(A : Set₀)` from `polyId` (`mask = [False]`)!
    @0 ex2-mask-stripped : prodDefMasks sig fuel50 etab ≡ ((False ∷ []) ∷ [] ∷ [])
    ex2-mask-stripped = refl

    -- CONCRETE `TDefErased` (with `TEBoxType` for the type argument `Bool : Set₀`!)
    @0 ex2-tdef : (f : NameIn defScope) → TDefErased {{sig = sig}} f (lookupErasedTab etab f)
    ex2-tdef (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      TDEFun fPoly refl refl
        (TEConv {{sig = sig}}
          (TELam {{sig = sig}}
            (TEConv {{sig = sig}}
              (TELam {{sig = sig}} (TEVar {{sig = sig}} (⟨ "x" ⟩ inHere) refl))
              (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl)))
          (CType {{sig = sig}} (CSortTyp (LLMaxL LLRefl LLZero) (LLMaxR1 LLRefl)) CTRefl))
    ex2-tdef (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      TDEFun fMain refl refl
        (TEApp {{sig = sig}}
          (TEApp {{sig = sig}}
            (TEDef {{sig = sig}} fPoly refl)
            (TEBoxType {{sig = sig}} (TyData {{sig = sig}} TyNil TyNil) (⟨ sig ⟨ refl ⟩ ⟩ (More {{None}} ⟨ refl ⟩))))
          (TEDataCon {{sig = sig}} dBool cTrue TENil))
    ex2-tdef (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    -- Static usage certificate for both definitions. Only the function
    -- prefix of a discarded application is evaluated, never its result.
    @0 ex2-usage : (f : NameIn defScope) →
      QDefErased {{sig = sig}} (policy {{sig = sig}}) f (lookupErasedTab etab f)
    ex2-usage (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      QDEFun fPoly refl refl
        (QELam0 (QELamΩ (λ σ → uses {{sig = sig}} refl) (QEVar _ refl)))
    ex2-usage (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      QDEFun fMain refl refl
        (QEApp (QEApp (QEDef fPoly refl) (QEBox tt))
          (QEDataCon dBool cTrue QENil))
    ex2-usage (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    @0 ex2-certificate : Certificate {{sig = sig}} (lookupErasedTab etab)
    ex2-certificate = byUsage ex2-usage

    @0 ex2-compat :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fuel50 singDataScope id
      in ConMaskCompatBodies cMasks0 bodies2
    ex2-compat = tt , ((tt , tt) , tt)

    @0 ex2-evalC : EvalCObs {{sig = sig}} (TDef fMain) (OVCon dBool cTrue [])
    ex2-evalC =
      OCCon cTrue refl
        (EvCDefSome refl
          (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam) EvCLam) EvCDataCon))
        OCSNil

    @0 ex2-eqQ : getDefQty sig fMain ≡ QOmega
    ex2-eqQ = refl

    @0 ex2-eqM : defMaskOf (prodDefMasks sig fuel50 etab) fMain ≡ []
    ex2-eqM = cong (lookupMask (Suc Zero)) ex2-mask-stripped

    @0 ex2-eqE : eraseSignature sig fuel50 ≡ Right etab
    ex2-eqE = getRight-eq erasedRes ex2-erase-ok

    @0 ex2-eqC-pair : Σ[ wf ∈ WfFullSignature sig ] (checkRawSignature fuel50 ≡ Right (sig , wf))
    ex2-eqC-pair = getRight-pair-at checkedRes ex2-check-ok sig refl

  optDefs : List (Maybe (ETerm mempty))
  optDefs = optimizeErasedSignature sig fuel50 etab

  @0 ex2-prod-correct :
      EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
  ex2-prod-correct =
    production-compiler-correctness fuel50 {sig = sig} {wfsig = fst ex2-eqC-pair} {etab = etab}
      (snd ex2-eqC-pair) ex2-eqE
      fMain ex2-certificate ex2-eqQ ex2-eqM ex2-evalC

  opaque
    unfolding ScopeThings RScope dBool cTrue fPoly fMain

    -- Notice: after Pass 2, `polyId` is stripped to `λ x → x` and `main` is `polyId true` (1 beta step)!
    @0 ex2-opt-target : List (Maybe (ETerm mempty))
    ex2-opt-target =
        Just (ELam "x" (EVar (⟨ "x" ⟩ inHere)))
      ∷ Just (EApp (EDef fPoly) (ECon dBool cTrue []))
      ∷ []

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab dBool cTrue fPoly fMain ex2-opt-target

    @0 ex2-opt-eq : optDefs ≡ ex2-opt-target
    ex2-opt-eq = refl

  opaque
    unfolding ScopeThings RScope dBool cTrue fPoly fMain ex2-opt-target

    @0 ex2-direct-evalE :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
    ex2-direct-evalE =
      transport (λ ds → EvalEObs {{sig = sig}} (λ g → lookupOptList ds (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue []))
                (sym ex2-opt-eq)
                (OECon {{sig = sig}} (EvDefSome refl (EvAppBeta (EvDefSome refl EvLam) EvCon)) (OENil {{sig = sig}}))

---------------------------------------------------------------------------------------------------
  {- Example 3: Constant Function with `@0` (`const0 : Bool → (@0 Bool) → Bool`, `main = const0 true false`) -}
---------------------------------------------------------------------------------------------------

module Ex3_Const0 where
  rs : RawSignature
  rs = MkRawSignature
    ( MkRawDefEntry "const0" QOmega
        (REl rSet0 (RPi QOmega (rBoolTy 0) (REl rSet0 (RPi Q0 (rBoolTy 0) (rBoolTy 0)))))
        (RFunctionDef (RLam (RLam (RVar 1))))
    ∷ MkRawDefEntry "main" QOmega
        (rBoolTy 0)
        (RFunctionDef (RApp (RApp (RDef 0) (RDataCon 0 0 [])) (RDataCon 0 1 [])))
    ∷ [] )
    (rawBoolData ∷ [])
    []

  open SC.Scoped rs
  open PC.WithRawSig rs

  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs

    @0 dBool : NameData
    dBool = ⟨ "Bool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 cTrue : NameDataCon dBool
    cTrue = ⟨ "true" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 cFalse : NameDataCon dBool
    cFalse = ⟨ "false" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

    @0 fConst : NameIn defScope
    fConst = ⟨ "const0" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 fMain : NameIn defScope
    fMain = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  opaque
    unfolding ScopeThings RScope ScopeCheckThings deriveTable eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs dBool cTrue cFalse fConst fMain

    sig : Signature
    sig = getRight scopeCheckSignature tt

    checkedRes : Either String (Σ[ s ∈ Signature ] WfFullSignature s)
    checkedRes = checkRawSignature fuel50

    ex3-check-ok : isRight checkedRes
    ex3-check-ok = tt

    @0 needs-usage : isRight (compileCertified fuel50) → ⊥
    needs-usage ()

    wfsig : WfFullSignature sig
    wfsig = snd (getRight checkedRes ex3-check-ok)

    erasedRes : Either String (ErasedDefTab sig defScope id)
    erasedRes = eraseSignature sig fuel50

    ex3-erase-ok : isRight erasedRes
    ex3-erase-ok = tt

    etab : ErasedDefTab sig defScope id
    etab = getRight erasedRes ex3-erase-ok

    -- Pass 2 ACTUALLY strips the `@0` second argument (`mask = [True, False]`)!
    @0 ex3-mask-stripped : prodDefMasks sig fuel50 etab ≡ ((True ∷ False ∷ []) ∷ [] ∷ [])
    ex3-mask-stripped = refl

    -- CONCRETE `TDefErased` (using `TEApp0` for `@0 false`!)
    @0 ex3-tdef : (f : NameIn defScope) → TDefErased {{sig = sig}} f (lookupErasedTab etab f)
    ex3-tdef (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      TDEFun fConst refl refl
        (TEConv {{sig = sig}}
          (TELam {{sig = sig}}
            (TEConv {{sig = sig}}
              (TELam {{sig = sig}} (TEVar {{sig = sig}} (⟨ "x" ⟩ inThere inHere) refl))
              (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl)))
          (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl))
    ex3-tdef (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      TDEFun fMain refl refl
        (TEApp0 {{sig = sig}}
          (TEApp {{sig = sig}}
            (TEDef {{sig = sig}} fConst refl)
            (TEDataCon {{sig = sig}} dBool cTrue TENil))
          (TyDataCon {{sig = sig}} TyNil))
    ex3-tdef (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    -- Static usage certificate for both definitions. Only the function
    -- prefix of a discarded application is evaluated, never its result.
    @0 ex3-usage : (f : NameIn defScope) →
      QDefErased {{sig = sig}} (policy {{sig = sig}}) f (lookupErasedTab etab f)
    ex3-usage (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      QDEFun fConst refl refl
        (QELamΩ (λ σ → uses {{sig = sig}} refl) (QELam0 (QEVar _ refl)))
    ex3-usage (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      QDEFun fMain refl refl
        (QEApp0 (closed-drop {{sig = sig}} {u = TApp (TDef fConst) (TDataCon {d = dBool} cTrue TSNil)} (drops (EvCAppBeta (EvCDefSome refl EvCLam) EvCLam) refl))
          (QEApp (QEDef fConst refl) (QEDataCon dBool cTrue QENil)))
    ex3-usage (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    @0 ex3-certificate : Certificate {{sig = sig}} (lookupErasedTab etab)
    ex3-certificate = byUsage ex3-usage

    @0 ex3-compat :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fuel50 singDataScope id
      in ConMaskCompatBodies cMasks0 bodies2
    ex3-compat = tt , ((tt , tt) , tt)

    @0 ex3-evalC : EvalCObs {{sig = sig}} (TDef fMain) (OVCon dBool cTrue [])
    ex3-evalC =
      OCCon cTrue refl
        (EvCDefSome refl
          (EvCAppBeta (EvCAppBeta (EvCDefSome refl EvCLam) EvCLam) EvCDataCon))
        OCSNil

    @0 ex3-eqQ : getDefQty sig fMain ≡ QOmega
    ex3-eqQ = refl

    @0 ex3-eqM : defMaskOf (prodDefMasks sig fuel50 etab) fMain ≡ []
    ex3-eqM = cong (lookupMask (Suc Zero)) ex3-mask-stripped

    @0 ex3-eqE : eraseSignature sig fuel50 ≡ Right etab
    ex3-eqE = getRight-eq erasedRes ex3-erase-ok

    @0 ex3-eqC-pair : Σ[ wf ∈ WfFullSignature sig ] (checkRawSignature fuel50 ≡ Right (sig , wf))
    ex3-eqC-pair = getRight-pair-at checkedRes ex3-check-ok sig refl

  optDefs : List (Maybe (ETerm mempty))
  optDefs = optimizeErasedSignature sig fuel50 etab

  @0 ex3-prod-correct :
      EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
  ex3-prod-correct =
    production-compiler-correctness fuel50 {sig = sig} {wfsig = fst ex3-eqC-pair} {etab = etab}
      (snd ex3-eqC-pair) ex3-eqE
      fMain ex3-certificate ex3-eqQ ex3-eqM ex3-evalC

  opaque
    unfolding ScopeThings RScope dBool cTrue cFalse fConst fMain

    -- Notice: after Pass 2, `const0` is stripped to `λ x → x` and `main` is `const0 true` (1 beta step)!
    @0 ex3-opt-target : List (Maybe (ETerm mempty))
    ex3-opt-target =
        Just (ELam "x" (EVar (⟨ "x" ⟩ inHere)))
      ∷ Just (EApp (EDef fConst) (ECon dBool cTrue []))
      ∷ []

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab dBool cTrue cFalse fConst fMain ex3-opt-target

    @0 ex3-opt-eq : optDefs ≡ ex3-opt-target
    ex3-opt-eq = refl

  opaque
    unfolding ScopeThings RScope dBool cTrue cFalse fConst fMain ex3-opt-target

    @0 ex3-direct-evalE :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
    ex3-direct-evalE =
      transport (λ ds → EvalEObs {{sig = sig}} (λ g → lookupOptList ds (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue []))
                (sym ex3-opt-eq)
                (OECon {{sig = sig}} (EvDefSome refl (EvAppBeta (EvDefSome refl EvLam) EvCon)) (OENil {{sig = sig}}))

---------------------------------------------------------------------------------------------------
          {- Example 4: Boolean Negation (`notBool : Bool → Bool`, `main = notBool true`) -}
---------------------------------------------------------------------------------------------------

module Ex4_NotBool where
  rs : RawSignature
  rs = MkRawSignature
    ( MkRawDefEntry "notBool" QOmega
        (REl rSet0 (RPi QOmega (rBoolTy 0) (rBoolTy 0)))
        (RFunctionDef
          (RLam (RCase 0 (RVar 0)
                  ( RBBranch 0 (RDataCon 0 1 [])
                  ∷ RBBranch 1 (RDataCon 0 0 [])
                  ∷ [] )
                  (rBoolTy 0))))
    ∷ MkRawDefEntry "main" QOmega
        (rBoolTy 0)
        (RFunctionDef (RApp (RDef 0) (RDataCon 0 0 [])))
    ∷ [] )
    (rawBoolData ∷ [])
    []

  open SC.Scoped rs
  open PC.WithRawSig rs

  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs

    @0 dBool : NameData
    dBool = ⟨ "Bool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 cTrue : NameDataCon dBool
    cTrue = ⟨ "true" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 cFalse : NameDataCon dBool
    cFalse = ⟨ "false" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

    @0 fNot : NameIn defScope
    fNot = ⟨ "notBool" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 fMain : NameIn defScope
    fMain = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs dBool cTrue cFalse fNot fMain

    sig : Signature
    sig = getRight scopeCheckSignature tt

    checkedRes : Either String (Σ[ s ∈ Signature ] WfFullSignature s)
    checkedRes = checkRawSignature fuel50

    ex4-check-ok : isRight checkedRes
    ex4-check-ok = tt

    wfsig : WfFullSignature sig
    wfsig = snd (getRight checkedRes ex4-check-ok)

    erasedRes : Either String (ErasedDefTab sig defScope id)
    erasedRes = eraseSignature sig fuel50

    ex4-erase-ok : isRight erasedRes
    ex4-erase-ok = tt

    etab : ErasedDefTab sig defScope id
    etab = getRight erasedRes ex4-erase-ok

    -- CONCRETE `TDefErased` (using `TECase` + `TEBBranch`!)
    @0 ex4-tdef : (f : NameIn defScope) → TDefErased {{sig = sig}} f (lookupErasedTab etab f)
    ex4-tdef (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      TDEFun fNot refl refl
        (TEConv {{sig = sig}}
          (TELam {{sig = sig}}
            (TECase {{sig = sig}} dBool refl
              (TyData {{sig = sig}} TyNil TyNil)
              (TEVar {{sig = sig}} (⟨ "x" ⟩ inHere) refl)
              (TEBsCons (TEBBranch cTrue  (TEDataCon {{sig = sig}} dBool cFalse TENil))
              (TEBsCons (TEBBranch cFalse (TEDataCon {{sig = sig}} dBool cTrue  TENil))
                        TEBsNil))))
          (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl))
    ex4-tdef (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      TDEFun fMain refl refl
        (TEApp {{sig = sig}}
          (TEDef {{sig = sig}} fNot refl)
          (TEDataCon {{sig = sig}} dBool cTrue TENil))
    ex4-tdef (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    @0 ex4-compat :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fuel50 singDataScope id
      in ConMaskCompatBodies cMasks0 bodies2
    ex4-compat = (tt , ((Left refl , tt) , ((Left refl , tt) , tt))) , ((tt , tt) , tt)

    @0 ex4-evalC : EvalCObs {{sig = sig}} (TDef fMain) (OVCon dBool cFalse [])
    ex4-evalC =
      OCCon cFalse refl
        (EvCDefSome refl
          (EvCAppBeta (EvCDefSome refl EvCLam)
            (EvCCaseBranch EvCDataCon refl EvCDataCon)))
        OCSNil

    @0 ex4-eqQ : getDefQty sig fMain ≡ QOmega
    ex4-eqQ = refl

    @0 ex4-eqM : defMaskOf (prodDefMasks sig fuel50 etab) fMain ≡ []
    ex4-eqM = refl

    @0 ex4-eqE : eraseSignature sig fuel50 ≡ Right etab
    ex4-eqE = getRight-eq erasedRes ex4-erase-ok

    @0 ex4-eqC-pair : Σ[ wf ∈ WfFullSignature sig ] (checkRawSignature fuel50 ≡ Right (sig , wf))
    ex4-eqC-pair = getRight-pair-at checkedRes ex4-check-ok sig refl

  optDefs : List (Maybe (ETerm mempty))
  optDefs = optimizeErasedSignature sig fuel50 etab

  opaque
    unfolding ScopeThings RScope ScopeCheckThings deriveTable sig etab ex4-evalC fMain

    @0 automatic-build : isRight (compileCertified fuel50)
    automatic-build = tt
    @0 ex4-certificate : Certificate {{sig = sig}} (lookupErasedTab etab)
    ex4-certificate = fromTable etab tt

  @0 ex4-prod-correct :
      EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cFalse [])
  ex4-prod-correct =
    production-compiler-correctness fuel50 {sig = sig} {wfsig = fst ex4-eqC-pair} {etab = etab}
      (snd ex4-eqC-pair) ex4-eqE
      fMain ex4-certificate ex4-eqQ ex4-eqM ex4-evalC

  opaque
    unfolding ScopeThings RScope dBool cTrue cFalse fNot fMain

    @0 ex4-opt-target : List (Maybe (ETerm mempty))
    ex4-opt-target =
        Just (ELam "x" (ECase dBool (EVar (⟨ "x" ⟩ inHere))
                (EBsCons (EBBranch (sing cTrue)  ([] ⟨ refl ⟩) (ECon dBool cFalse []))
                (EBsCons (EBBranch (sing cFalse) ([] ⟨ refl ⟩) (ECon dBool cTrue  []))
                         EBsNil))))
      ∷ Just (EApp (EDef fNot) (ECon dBool cTrue []))
      ∷ []

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab dBool cTrue cFalse fNot fMain ex4-opt-target

    @0 ex4-opt-eq : optDefs ≡ ex4-opt-target
    ex4-opt-eq = refl

  opaque
    unfolding ScopeThings RScope dBool cTrue cFalse fNot fMain ex4-opt-target

    @0 ex4-direct-evalE :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cFalse [])
    ex4-direct-evalE =
      transport (λ ds → EvalEObs {{sig = sig}} (λ g → lookupOptList ds (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cFalse []))
                (sym ex4-opt-eq)
                (OECon {{sig = sig}} (EvDefSome refl (EvAppBeta (EvDefSome refl EvLam) (EvCaseBranch EvCon refl refl EvCon))) (OENil {{sig = sig}}))

---------------------------------------------------------------------------------------------------
  {- Example 5: Indexed `Vec.head` (Impossible `vnil` Branch + Pass 2 + Pass 3 Field Stripping!) -}
---------------------------------------------------------------------------------------------------

module Ex5_VecHead where
  -- Datatypes:
  --   0: Nat   (0: zero, 1: suc)
  --   1: Bool  (0: true, 1: false)
  --   2: Vec (A : Set₀) : (n : Nat) → Set₀
  --        0: vnil  : Vec A zero
  --        1: vcons : (@0 n : Nat) → (x : A) → (xs : Vec A n) → Vec A (suc n)
  rawVecData : RawDataEntry
  rawVecData = MkRawDataEntry "Vec" rSet0
    ((QOmega , rType0) ∷ [])
    ((QOmega , rNatTy 0) ∷ [])
    ( MkRawConEntry "vnil" [] (RDataCon 0 0 [] ∷ [])
    ∷ MkRawConEntry "vcons"
        ( (Q0     , rNatTy 0)
        ∷ (QOmega , REl rSet0 (RVar 1))
        ∷ (QOmega , REl rSet0 (RData 2 (RVar 2 ∷ []) (RVar 1 ∷ [])))
        ∷ [] )
        (RDataCon 0 1 (RVar 2 ∷ []) ∷ [])
    ∷ [] )

  -- Definitions:
  --   0: vhead : (A : Set₀) → (@0 n : Nat) → Vec A (suc n) → A
  --      vhead A n xs = case xs of { vnil → absurd ; vcons m x xs' → x }
  --   1: main : Bool = vhead Bool zero (vcons zero true vnil)
  rs : RawSignature
  rs = MkRawSignature
    ( MkRawDefEntry "vhead" QOmega
        (REl rSet1
          (RPi QOmega rType0
            (REl rSet0
              (RPi Q0 (rNatTy 0)
                (REl rSet0
                  (RPi QOmega (REl rSet0 (RData 2 (RVar 1 ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ [])))
                              (REl rSet0 (RVar 2))))))))
        (RFunctionDef
          (RLam (RLam (RLam
            (RCase 2 (RVar 0)
              ( RBAbsurd 0
              ∷ RBBranch 1 (RVar 1)
              ∷ [] )
              (REl rSet0 (RVar 4)))))))
    ∷ MkRawDefEntry "main" QOmega
        (rBoolTy 1)
        (RFunctionDef
          (RApp (RApp (RApp (RDef 0) (RData 1 [] [])) (RDataCon 0 0 []))
                (RDataCon 2 1 (RDataCon 0 0 [] ∷ RDataCon 1 0 [] ∷ RDataCon 2 0 [] ∷ []))))
    ∷ [] )
    (rawNatData ∷ rawBoolData ∷ rawVecData ∷ [])
    []

  open SC.Scoped rs
  open PC.WithRawSig rs

  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs

    @0 dNat : NameData
    dNat = ⟨ "Nat" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 dBool : NameData
    dBool = ⟨ "Bool" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

    @0 dVec : NameData
    dVec = ⟨ "Vec" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

    @0 cZero : NameDataCon dNat
    cZero = ⟨ "zero" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 cSuc : NameDataCon dNat
    cSuc = ⟨ "suc" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

    @0 cTrue : NameDataCon dBool
    cTrue = ⟨ "true" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 cVNil : NameDataCon dVec
    cVNil = ⟨ "vnil" ⟩ (Zero ⟨ IsZeroR refl ⟩)

    @0 cVCons : NameDataCon dVec
    cVCons = ⟨ "vcons" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

    @0 fVHead : NameIn defScope
    fVHead = ⟨ "vhead" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 fMain : NameIn defScope
    fMain = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  checkedRes : Either String (Σ[ s ∈ Signature ] WfFullSignature s)
  checkedRes = checkRawSignature fuel50

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain

    -- 1. Production kernel verification (`checkRawSignature`, including proof-relevant unification
    --    for the impossible `vnil` branch!) SUCCEEDS!
    sig : Signature
    sig = getRight scopeCheckSignature tt

    ex5-check-ok : isRight checkedRes
    ex5-check-ok = tt

    wfsig : WfFullSignature sig
    wfsig = snd (getRight checkedRes ex5-check-ok)

    @0 ex5-fst-eq : fst (getRight checkedRes ex5-check-ok) ≡ sig
    ex5-fst-eq = refl

    -- 2. Production erasure (`eraseSignature`) SUCCEEDS!
    erasedRes : Either String (ErasedDefTab sig defScope id)
    erasedRes = eraseSignature sig fuel50

    ex5-erase-ok : isRight erasedRes
    ex5-erase-ok = tt

    etab : ErasedDefTab sig defScope id
    etab = getRight erasedRes ex5-erase-ok

    -- Pass 2 ACTUALLY strips BOTH `(A : Set₀)` AND `(@0 n : Nat)` from `vhead`!
    @0 ex5-mask-stripped : prodDefMasks sig fuel50 etab ≡ ((False ∷ False ∷ []) ∷ [] ∷ [])
    ex5-mask-stripped = refl

    -- Pass 3 ACTUALLY strips the `@0 n` field (field 0) from `vcons`!
    -- (`vcons` mask is `[False, True, True]`: `@0 n` dropped, `x` and `xs` kept!)
    @0 ex5-final-masks-eq :
      prodFinalFieldMasks sig fuel50 etab
        ≡ ( ( ([] ∷ (True ∷ []) ∷ [])
            ∷ ([] ∷ [] ∷ [])
            ∷ ([] ∷ (False ∷ True ∷ True ∷ []) ∷ [])
            ∷ [] )
          , [] )
    ex5-final-masks-eq = refl

    @0 ex5-con-mask-stripped :
      fst (prodFinalFieldMasks sig fuel50 etab)
        ≡ ( ([] ∷ (True ∷ []) ∷ [])
          ∷ ([] ∷ [] ∷ [])
          ∷ ([] ∷ (False ∷ True ∷ True ∷ []) ∷ [])
          ∷ [] )
    ex5-con-mask-stripped = cong fst ex5-final-masks-eq

    -- 4. CONCRETE `TDefErased` for `vhead` (impossible `vnil` branch via `TEBAbsurd` + `vcons` via `TEBBranch`!)
    --    and `main` (erasing `Bool : Set₀` via `TEBoxType`, `@0 zero` via `TEApp0`, and `@0 n` in `vcons` via `TECons0`!)
    @0 ex5-tdef : (f : NameIn defScope) → TDefErased {{sig = sig}} f (lookupErasedTab etab f)
    ex5-tdef (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      TDEFun fVHead refl refl
        (TEConv {{sig = sig}}
          (TELam {{sig = sig}}
            (TEConv {{sig = sig}}
              (TELam {{sig = sig}}
                (TEConv {{sig = sig}}
                  (TELam {{sig = sig}}
                    (TECase {{sig = sig}} dVec refl
                      (TyTVar {{sig = sig}})
                      (TEVar {{sig = sig}} (⟨ "x" ⟩ inHere) refl)
                      (TEBsCons (TEBAbsurd cVNil
                                  (UStop UStepsNil (UConflictCon dNat cZero cSuc refl (λ ()))))
                      (TEBsCons (TEBBranch cVCons
                                  (TEVar {{sig = sig}} (⟨ "f" ⟩ inThere inHere) refl))
                                TEBsNil))))
                  (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl)))
              (CType {{sig = sig}} (CSortTyp (LLMaxL LLZero LLZero) LLZero) CTRefl)))
          (CType {{sig = sig}} (CSortTyp (LLMaxL LLRefl LLZero) (LLMaxR1 LLRefl)) CTRefl))
    ex5-tdef (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      TDEFun fMain refl refl
        (TEApp {{sig = sig}}
          (TEApp0 {{sig = sig}}
            (TEApp {{sig = sig}}
              (TEDef {{sig = sig}} fVHead refl)
              (TEBoxType {{sig = sig}} (TyData {{sig = sig}} TyNil TyNil) (⟨ sig ⟨ refl ⟩ ⟩ (More {{None}} ⟨ refl ⟩))))
            (TyDataCon {{sig = sig}} TyNil))
          (TEDataCon {{sig = sig}} dVec cVCons {pars = TSCons (TData dBool TSNil TSNil) TSNil}
            (TECons0 (TyDataCon {{sig = sig}} TyNil)
            (TECons  (TEDataCon {{sig = sig}} dBool cTrue TENil)
            (TECons  (TEDataCon {{sig = sig}} dVec cVNil {pars = TSCons (TData dBool TSNil TSNil) TSNil} TENil)
                     TENil)))))
    ex5-tdef (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    -- Static usage certificate for both definitions. Only the function
    -- prefix of a discarded application is evaluated, never its result.
    @0 ex5-usage : (f : NameIn defScope) →
      QDefErased {{sig = sig}} (policy {{sig = sig}}) f (lookupErasedTab etab f)
    ex5-usage (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      QDEFun fVHead refl refl
        (QELam0 (QELam0 (QELamΩ (λ σ → uses {{sig = sig}} refl)
          (QECase dVec (QEVar _ refl)
            (QEBsCons (QEBAbsurd cVNil _)
              (QEBsCons (QEBBranch cVCons _ (QEVar _ refl)) QEBsNil))))))
    ex5-usage (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
      QDEFun fMain refl refl
        (QEApp
          (QEApp0 (closed-drop {{sig = sig}} {u = TApp (TDef fVHead) (TData dBool TSNil TSNil)} (drops (EvCAppBeta (EvCDefSome refl EvCLam) EvCLam) refl))
            (QEApp (QEDef fVHead refl) (QEBox tt)))
          (QEDataCon dVec cVCons (QECons0
            (QECons (QEDataCon dBool cTrue QENil)
              (QECons (QEDataCon dVec cVNil QENil) QENil)))))
    ex5-usage (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩))

    @0 ex5-certificate : Certificate {{sig = sig}} (lookupErasedTab etab)
    ex5-certificate = byUsage ex5-usage

    @0 ex5-cMasks0-eq :
      computeAllConMasks sig fuel50 singDataScope id
        ≡ ( ([] ∷ (True ∷ []) ∷ [])
          ∷ ([] ∷ [] ∷ [])
          ∷ ([] ∷ (False ∷ True ∷ True ∷ []) ∷ [])
          ∷ [] )
    ex5-cMasks0-eq = refl

  opaque
    unfolding ScopeThings RScope dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain

    @0 ex5-bodies2-target : List (Maybe (ETerm mempty))
    ex5-bodies2-target =
        Just (ELam "x" (ECase dVec (EVar (⟨ "x" ⟩ inHere))
                (EBsCons (EBAbsurd (sing cVNil) ([] ⟨ refl ⟩))
                (EBsCons (EBBranch (sing cVCons) ((Erased "f" ∷ Erased "f" ∷ Erased "f" ∷ []) ⟨ refl ⟩) (EVar (⟨ "f" ⟩ inThere inHere)))
                         EBsNil))))
      ∷ Just (EApp (EDef fVHead) (ECon dVec cVCons (EBox ∷ ECon dBool cTrue [] ∷ ECon dVec cVNil [] ∷ [])))
      ∷ []

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain ex5-bodies2-target

    @0 ex5-bodies2-eq :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
      in rewriteDefsWithMasks masks masks bodies1 ≡ ex5-bodies2-target
    ex5-bodies2-eq = refl

  opaque
    unfolding ScopeThings RScope ConMaskCompatBodies ConMaskCompat ConMaskCompatList ConMaskCompatBr ConMaskCompatBrs dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain ex5-bodies2-target

    @0 ex5-compat :
      let bodies1 = erasedTabToOptList etab
          mins    = collectMinAll (initMinArities bodies1) bodies1
          masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2 = rewriteDefsWithMasks masks masks bodies1
          cMasks0 = computeAllConMasks sig fuel50 singDataScope id
      in ConMaskCompatBodies cMasks0 bodies2
    ex5-compat =
      transport (λ cm → ConMaskCompatBodies cm
                          (let bodies1 = erasedTabToOptList etab
                               mins    = collectMinAll (initMinArities bodies1) bodies1
                               masks   = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
                           in rewriteDefsWithMasks masks masks bodies1))
                (sym ex5-cMasks0-eq)
                (transport (λ bs → ConMaskCompatBodies
                                     ( ([] ∷ (True ∷ []) ∷ [])
                                     ∷ ([] ∷ [] ∷ [])
                                     ∷ ([] ∷ (False ∷ True ∷ True ∷ []) ∷ [])
                                     ∷ [] ) bs)
                           (sym ex5-bodies2-eq)
                           ((tt , (tt , ((Right refl , tt) , tt))) , ((tt , (tt , (tt , (tt , tt)))) , tt)))

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab erasedRes ex5-check-ok ex5-erase-ok ex5-mask-stripped dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain

    -- 5. CONCRETE Core deep evaluation: `vhead Bool zero (vcons zero true vnil) ⇓ true`!
    @0 ex5-evalC : EvalCObs {{sig = sig}} (TDef fMain) (OVCon dBool cTrue [])
    ex5-evalC =
      OCCon cTrue refl
        (EvCDefSome refl
          (EvCAppBeta
            (EvCAppBeta
              (EvCAppBeta (EvCDefSome refl EvCLam) EvCLam)
              EvCLam)
            (EvCCaseBranch EvCDataCon refl EvCDataCon)))
        OCSNil

    @0 ex5-eqQ : getDefQty sig fMain ≡ QOmega
    ex5-eqQ = refl

    @0 ex5-eqM : defMaskOf (prodDefMasks sig fuel50 etab) fMain ≡ []
    ex5-eqM = cong (lookupMask (Suc Zero)) ex5-mask-stripped

    @0 ex5-eqE : eraseSignature sig fuel50 ≡ Right etab
    ex5-eqE = getRight-eq erasedRes ex5-erase-ok

  -- 3. Production 3-pass optimizer (`optimizeErasedSignature`) runs to completion!
  optDefs : List (Maybe (ETerm mempty))
  optDefs = optimizeErasedSignature sig fuel50 etab

  @0 ex5-eqC-pair : Σ[ wf ∈ WfFullSignature sig ] (checkRawSignature fuel50 ≡ Right (sig , wf))
  ex5-eqC-pair = getRight-pair-at checkedRes ex5-check-ok sig ex5-fst-eq

  -- 6. Instantiate `production-compiler-correctness` on `Ex5_VecHead`!
  @0 ex5-prod-correct :
      EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
  ex5-prod-correct =
    production-compiler-correctness fuel50 {sig = sig} {wfsig = fst ex5-eqC-pair} {etab = etab}
      (snd ex5-eqC-pair) ex5-eqE
      fMain ex5-certificate ex5-eqQ ex5-eqM ex5-evalC

  opaque
    unfolding ScopeThings RScope dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain

    -- 7. Exact 3-pass optimized `λ□` output & direct UNCONDITIONAL evaluation check!
    --    Notice: BOTH `(A : Set₀)` and `(@0 n : Nat)` stripped from `vhead` by Pass 2,
    --    AND `vcons`'s `@0 n` field stripped by Pass 3 (leaving only `[x, xs']`)!
    @0 ex5-opt-target : List (Maybe (ETerm mempty))
    ex5-opt-target =
        Just (ELam "x" (ECase dVec (EVar (⟨ "x" ⟩ inHere))
                (EBsCons (EBAbsurd (sing cVNil) ([] ⟨ refl ⟩))
                (EBsCons (EBBranch (sing cVCons) ((Erased "f" ∷ Erased "f" ∷ []) ⟨ refl ⟩) (EVar (⟨ "f" ⟩ inThere inHere)))
                         EBsNil))))
      ∷ Just (EApp (EDef fVHead) (ECon dVec cVCons (ECon dBool cTrue [] ∷ ECon dVec cVNil [] ∷ [])))
      ∷ []

  opaque
    unfolding ScopeThings RScope dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain ex5-bodies2-target ex5-opt-target

    @0 ex5-opt-eq : optDefs ≡ ex5-opt-target
    ex5-opt-eq =
      let bodies1  = erasedTabToOptList etab
          mins     = collectMinAll (initMinArities bodies1) bodies1
          masks    = computeAllDefMasks sig fuel50 singDefScope id bodies1 mins
          bodies2  = rewriteDefsWithMasks masks masks bodies1
          cmTarget = ( ([] ∷ (True ∷ []) ∷ [])
                     ∷ ([] ∷ [] ∷ [])
                     ∷ ([] ∷ (False ∷ True ∷ True ∷ []) ∷ [])
                     ∷ [] )
      in trans (cong (λ p → stripFieldsDefs (fst p) (snd p) bodies2) ex5-final-masks-eq)
               (cong (stripFieldsDefs cmTarget []) ex5-bodies2-eq)

  opaque
    unfolding ScopeThings RScope dNat dBool dVec cZero cSuc cTrue cVNil cVCons fVHead fMain ex5-opt-target

    @0 ex5-direct-evalE :
        EvalEObs {{sig = sig}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue [])
    ex5-direct-evalE =
      transport (λ ds → EvalEObs {{sig = sig}} (λ g → lookupOptList ds (value (proj₂ g))) (EDef fMain) (OVCon {{sig = sig}} dBool cTrue []))
                (sym ex5-opt-eq)
                (OECon {{sig = sig}} (EvDefSome refl (EvAppBeta (EvDefSome refl EvLam) (EvCaseBranch EvCon refl refl EvCon))) (OENil {{sig = sig}}))

    -- 8. UNCONDITIONAL lowering of Ex5_VecHead all the way to Unscoped Core-Haskell (`EvalHObs`)!
    @0 ex5-direct-evalH :
        EvalHObs {{sig = sig}}
          (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optDefs (value (proj₂ g)))))
          [] (HGlobal (nameInIdx fMain))
          (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
    ex5-direct-evalH = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex5-direct-evalE

    -- 9. End-to-end 6-stage Core-Haskell correctness on `Ex5_VecHead`!
    @0 ex5-core-haskell-correct :
        EvalHObs {{sig = sig}}
          (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList optDefs (value (proj₂ g)))))
          [] (HGlobal (nameInIdx fMain))
          (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
    ex5-core-haskell-correct =
      eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex5-prod-correct

  -- 10. Certified `eraseTypedSignature` succeeds on `Ex5_VecHead` (unified `vcons` + absurd `vnil` branch)!
  @0 ex5-typed-erasedRes : Either String (TErasedDefTab sig defScope id)
  ex5-typed-erasedRes = eraseTypedSignature sig fuel50 (fst ex5-eqC-pair)

  opaque
    unfolding ScopeThings RScope ScopeCheckThings eraseTypedSignature ex5-check-ok ex5-fst-eq

    @0 ex5-typed-erase-ok : isRight ex5-typed-erasedRes
    ex5-typed-erase-ok = tt

-- Direct checks on the derivation-driven erasure used by the executable.
-- Each checked output agrees with the corresponding optimized example
-- and evaluates in the Core-Haskell semantics without CoreMetaHyp.
module CheckedOutput1 where
  open Ex1_IdBool
  open SC.Scoped rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab wfsig
    @0 success : isRight (eraseSignatureFromWf sig fuel50 wfsig)
    success = tt

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature sig fuel50 (getRight (eraseSignatureFromWf sig fuel50 wfsig) success)

    @0 agrees : output ≡ optDefs
    agrees = refl

  @0 observed :
      EvalHObs {{sig = sig}}
        (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g)))))
        [] (HGlobal (nameInIdx fMain))
        (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
  observed rewrite agrees = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex1-prod-correct

module CheckedOutput2 where
  open Ex2_PolyId
  open SC.Scoped rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab wfsig
    @0 success : isRight (eraseSignatureFromWf sig fuel50 wfsig)
    success = tt

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature sig fuel50 (getRight (eraseSignatureFromWf sig fuel50 wfsig) success)

    @0 agrees : output ≡ optDefs
    agrees = refl

  @0 observed :
      EvalHObs {{sig = sig}}
        (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g)))))
        [] (HGlobal (nameInIdx fMain))
        (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
  observed rewrite agrees = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex2-prod-correct

module CheckedOutput3 where
  open Ex3_Const0
  open SC.Scoped rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab wfsig
    @0 success : isRight (eraseSignatureFromWf sig fuel50 wfsig)
    success = tt

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature sig fuel50 (getRight (eraseSignatureFromWf sig fuel50 wfsig) success)

    @0 agrees : output ≡ optDefs
    agrees = refl

  @0 observed :
      EvalHObs {{sig = sig}}
        (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g)))))
        [] (HGlobal (nameInIdx fMain))
        (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
  observed rewrite agrees = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex3-prod-correct

module CheckedOutput4 where
  open Ex4_NotBool
  open SC.Scoped rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab wfsig
    @0 success : isRight (eraseSignatureFromWf sig fuel50 wfsig)
    success = tt

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature sig fuel50 (getRight (eraseSignatureFromWf sig fuel50 wfsig) success)

    @0 agrees : output ≡ optDefs
    agrees = refl

  @0 observed :
      EvalHObs {{sig = sig}}
        (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g)))))
        [] (HGlobal (nameInIdx fMain))
        (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cFalse []))
  observed rewrite agrees = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex4-prod-correct

module CheckedOutput5 where
  open Ex5_VecHead
  open SC.Scoped rs
  private instance
    @0 ig : Globals
    ig = buildGlobals rs

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig etab wfsig
    @0 success : isRight (eraseSignatureFromWf sig fuel50 wfsig)
    success = tt

    @0 output : List (Maybe (ETerm mempty))
    output = optimizeErasedSignature sig fuel50 (getRight (eraseSignatureFromWf sig fuel50 wfsig) success)

    @0 agrees : output ≡ optDefs
    agrees = refl

  @0 observed :
      EvalHObs {{sig = sig}}
        (lowerSigToH singDefScope (lowerSig (λ g → lookupOptList output (value (proj₂ g)))))
        [] (HGlobal (nameInIdx fMain))
        (lowerObs {{sig = sig}} (OVCon {{sig = sig}} dBool cTrue []))
  observed rewrite agrees = eTerm-to-core-haskell-preserves-obs {{sig = sig}} singDefScope ex5-prod-correct
