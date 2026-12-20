-- | End-to-end Haskell test suite for the Verified Compilation & Kernel Boundary:
--   1. Positive tests passing both Tier 1 (Agda-verified ScopeCheck/WellFormed)
--      and Tier 2 (Independent minimal Haskell derivation validator).
--   2. Adversarial RawSignature negative tests rejected by Tier 1.
--   3. Forged-derivation negative tests proving Tier 2 independently catches
--      corrupted / miscompiled derivations (even if agda2hs were compromised).
module Main where

import Data.List (isInfixOf)
import System.Exit (exitFailure, exitSuccess)

import Agda.Core.Name (PosRanks(..), PrimType(..), Literal(..), Qty(..))
import Agda.Core.Prelude qualified as Core
import Agda.Core.Raw
import Agda.Core.Checkers.ScopeCheck qualified as SC
import Agda.Core.Checkers.Converter qualified as Conv
import Agda.Core.Checkers.TypeCheck qualified as Typing
import Agda.Core.Syntax.Context qualified as Ctx
import Agda.Core.TCM.TCM qualified as TC
import Agda.Core.Rules.Conversion qualified as C
import Agda.Core.Rules.Erasure qualified as ER
import Agda.Core.Rules.Positivity qualified as P
import Agda.Core.Rules.Termination qualified as TM
import Agda.Core.Rules.Typing qualified as T
import Agda.Core.Rules.Unification qualified as U
import Agda.Core.Rules.WellFormed qualified as W
import Agda.Core.Syntax.Erased qualified as E
import Agda.Core.Syntax.Term qualified as S
import Agda.Core.Verify (verifyFullSignature, verifyErasedSignature, verifySPType)
import Scope.In (Index(..))

fuel :: Core.Fuel
fuel = Core.More fuel

-- Helpers (default QOmega builders for non-@0 tests)
mkDef :: String -> RawType -> RawSigDef -> RawDefEntry
mkDef nm = MkRawDefEntry nm QOmega

mkData :: String -> RawSort -> [RawType] -> [RawType] -> [RawConEntry] -> RawDataEntry
mkData nm s ps ixs = MkRawDataEntry nm s (map (QOmega,) ps) (map (QOmega,) ixs)

mkCon :: String -> [RawType] -> [RawTerm] -> RawConEntry
mkCon nm fs = MkRawConEntry nm (map (QOmega,) fs)

mkRec :: String -> RawSort -> Bool -> Bool -> [RawType] -> [RawType] -> RawRecEntry
mkRec nm s eta co ps fs = MkRawRecEntry nm s eta co (map (QOmega,) ps) (map (QOmega,) fs)

rPi :: RawType -> RawType -> RawTerm
rPi = RPi QOmega

s0, s1 :: RawSort
s0 = RSTyp RLZero
s1 = RSTyp (RLSuc RLZero)

rawLevelTy :: RawType
rawLevelTy = REl s0 RLevel

rawBoolData :: RawDataEntry
rawBoolData = mkData "Bool" s0 [] []
  [ mkCon "true"  [] []
  , mkCon "false" [] []
  ]

rawBoolTy :: RawType
rawBoolTy = REl s0 (RData 0 [] [])

rawTrue, rawFalse :: RawTerm
rawTrue  = RDataCon 0 0 []
rawFalse = RDataCon 0 1 []

rawNotValid :: RawDefEntry
rawNotValid = mkDef "not"
  (REl s0 (rPi rawBoolTy rawBoolTy))
  (RFunctionDef (RLam (RCase 0 (RVar 0)
    [ RBBranch 0 rawFalse
    , RBBranch 1 rawTrue
    ]
    rawBoolTy)))

sigValidBool :: RawSignature
sigValidBool = MkRawSignature [rawNotValid] [rawBoolData] []

-- Mirror NeutralCompletenessAudit. Both indices start with next, so the
-- absurd branch needs injectivity before a conflict can be detected.
sigNestedIndices :: Bool -> RawSignature
sigNestedIndices secondReachable = MkRawSignature [getLevel] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    next n = RDataCon 0 1 [n]
    one = next (RDataCon 0 0 [])
    secondIndex = if secondReachable then one else next one
    family = mkData "D" s0 [] [natTy]
      [mkCon "one" [rawLevelTy] [one], mkCon "other" [] [secondIndex]]
    getLevel = mkDef "getLevel"
      (REl s0 (rPi (REl s0 (RData 1 [] [one])) rawLevelTy))
      (RFunctionDef (RLam (RCase 1 (RVar 0)
        [RBBranch 0 (RVar 0), RBAbsurd 1] rawLevelTy)))

-- The branch computes wrap f at D f. Unification must substitute the
-- actual index into both the argument and the dependent return type.
sigRefinedField :: RawSignature
sigRefinedField = MkRawSignature [copy] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    one = RDataCon 0 1 [RDataCon 0 0 []]
    box i = REl s0 (RData 1 [] [i])
    family = mkData "D" s0 [] [natTy] [mkCon "wrap" [natTy] [RVar 0]]
    copy = mkDef "copy" (REl s0 (rPi (box one) (box one)))
      (RFunctionDef (RLam (RCase 1 (RVar 0)
        [RBBranch 0 (RDataCon 1 0 [RVar 0])] (box (RVar 1)))))

-- First solve f = next y, then cancel next and solve base = y.
-- The resulting field must be next base in the smaller context.
sigIndexChain :: Bool -> RawSignature
sigIndexChain wrongField = MkRawSignature [copy] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    base = RDataCon 0 0 []
    next n = RDataCon 0 1 [n]
    box i j = REl s0 (RData 1 [] [i, j])
    atY i = box (next (RVar i)) (next (RVar i))
    family = mkData "D" s0 [] [natTy, natTy]
      [mkCon "wrap" [natTy] [RVar 0, next base]]
    field = if wrongField then base else RVar 0
    copy = mkDef "copy" (REl s0 (rPi natTy (REl s0 (rPi (atY 0) (atY 1)))))
      (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
        [RBBranch 0 (RDataCon 1 0 [field])] (box (RVar 2) (RVar 1))))))

-- In y, v : D y, f the equation next f = y moves f across v and y
-- before eliminating y. The return type must become D (next f).
sigTwoSwaps :: Bool -> RawSignature
sigTwoSwaps wrongField = MkRawSignature [copy] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    box i = REl s0 (RData 1 [] [RVar i])
    family = mkData "D" s0 [] [natTy]
      [mkCon "wrap" [natTy] [RDataCon 0 1 [RVar 0]]]
    field = if wrongField then RDataCon 0 0 [] else RVar 0
    copy = mkDef "copy" (REl s0 (rPi natTy (REl s0 (rPi (box 0) (box 1)))))
      (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
        [RBBranch 0 (RDataCon 1 0 [field])] (box 1)))))

-- After two swaps and y := next f, the second comparison is
-- f = next f. Repeating next f in both indices makes wrap reachable.
sigSwapCycle :: Bool -> RawSignature
sigSwapCycle reachable = MkRawSignature [split] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    nextF = RDataCon 0 1 [RVar 0]
    lastIndex = if reachable then nextF else RVar 0
    family = mkData "D" s0 [] [natTy, natTy]
      [mkCon "wrap" [natTy] [nextF, lastIndex]]
    diagonal = REl s0 (RData 1 [] [RVar 0, RVar 0])
    split = mkDef "split" (REl s0 (rPi natTy (REl s0 (rPi diagonal rawLevelTy))))
      (RFunctionDef (RLam (RLam (RCase 1 (RVar 0) [RBAbsurd 0] rawLevelTy))))

-- Both indices agree at x = 0. Only max 0 (suc x) agrees for all x.
sigOpenLevels :: RawBranch -> RawSignature
sigOpenLevels second = MkRawSignature [split] [family] []
  where
    sx = RLSuc (RVar 0)
    family = mkData "D" s0 [rawLevelTy] [rawLevelTy]
      [mkCon "same" [] [RLMax RLZero sx], mkCon "other" [] [RLSuc RLZero]]
    atX = REl s0 (RData 0 [RVar 0] [sx])
    split = mkDef "split" (REl s0 (rPi rawLevelTy (REl s0 (rPi atX rawLevelTy))))
      (RFunctionDef (RLam (RLam (RCase 0 (RVar 0)
        [RBBranch 0 RLZero, second] rawLevelTy))))

-- max 0 0 compares equal to 0. The comparison suc 0 = 0 is stuck,
-- so its ordinary branch must type check and cannot be marked absurd.
sigLevelIndices :: RawBranch -> RawSignature
sigLevelIndices second = MkRawSignature [split] [family] []
  where
    family = mkData "D" s0 [] [rawLevelTy]
      [mkCon "same" [] [RLMax RLZero RLZero], mkCon "other" [] [RLSuc RLZero]]
    atZero = REl s0 (RData 0 [] [RLZero])
    split = mkDef "split" (REl s0 (rPi atZero rawLevelTy))
      (RFunctionDef (RLam (RCase 0 (RVar 0)
        [RBBranch 0 RLZero, second] rawLevelTy)))

-- The first comparison eliminates y after two swaps. A later level
-- mismatch discards that partial solution, so the body may still use y.
sigDelayedStuck :: RawBranch -> RawSignature
sigDelayedStuck branch = MkRawSignature [split] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    family = mkData "D" s0 [] [natTy, rawLevelTy]
      [mkCon "wrap" [natTy] [RDataCon 0 1 [RVar 0], RLSuc RLZero]]
    atZero = REl s0 (RData 1 [] [RVar 0, RLZero])
    split = mkDef "split" (REl s0 (rPi natTy (REl s0 (rPi atZero natTy))))
      (RFunctionDef (RLam (RLam (RCase 1 (RVar 0) [branch] natTy))))

-- Solve g = y, delete y = y and solve f = next base. The last
-- equation exposes a conflict only when the last index repeats f.
sigDelayedConflict :: Bool -> RawSignature
sigDelayedConflict reachable = MkRawSignature [split] [nat, family] []
  where
    natTy = REl s0 (RData 0 [] [])
    nat = mkData "N" s0 [] []
      [mkCon "base" [] [], mkCon "next" [natTy] []]
    base = RDataCon 0 0 []
    one = RDataCon 0 1 [base]
    atY = REl s0 (RData 1 [] [RVar 0, RVar 0, one, base])
    lastIndex = if reachable then base else RVar 1
    family = mkData "D" s0 [] (replicate 4 natTy)
      [ mkCon "ok" [natTy] [RVar 0, RVar 0, one, base]
      , mkCon "diag" [natTy, natTy] [RVar 0, RVar 0, RVar 1, lastIndex] ]
    split = mkDef "split" (REl s0 (rPi natTy (REl s0 (rPi atY rawLevelTy))))
      (RFunctionDef (RLam (RLam (RCase 1 (RVar 0)
        [RBBranch 0 RLZero, RBAbsurd 1] rawLevelTy))))

-- Equality datatype: data _≡_ (A : Set 0) (x : A) : (y : A) → Set 0 where refl : x ≡ x
rawEqData :: RawDataEntry
rawEqData = mkData "Eq" s0
  [ REl s1 (RSort s0)                -- A : Set 0
  , REl s0 (RVar 0)                  -- x : A
  ]
  [ REl s0 (RVar 1)                  -- y : A (par x=0, A=1)
  ]
  [ mkCon "refl" [] [RVar 0] -- refl : Eq A x x
  ]

-- Empty eta record: record Unit : Set 0 where eta-equality
rawUnitRec :: Bool -> RawRecEntry
rawUnitRec eta = mkRec "Unit" s0 eta False [] []

-- etaUnit : (x y : Unit) → Eq Unit x y  =  λ x y → refl
rawEtaUnitDef :: RawDefEntry
rawEtaUnitDef =
  let unitTy = REl s0 (RRec 0 [])
      eqXY   = REl s0 (RData 0 [RRec 0 [], RVar 1] [RVar 0])
  in mkDef "etaUnit"
       (REl s0 (rPi unitTy (REl s0 (rPi unitTy eqXY))))
       (RFunctionDef (RLam (RLam (RDataCon 0 0 []))))

sigEtaUnit :: Bool -> RawSignature
sigEtaUnit eta = MkRawSignature [rawEtaUnitDef] [rawEqData] [rawUnitRec eta]

-- Test runner
data TestResult = Pass String | Fail String String

expectPassBoth :: String -> RawSignature -> TestResult
expectPassBoth name sig = case SC.checkRawSignature sig fuel of
  Left err -> Fail name ("Tier 1 unexpectedly rejected: " <> err)
  Right (_, wf) -> case verifyFullSignature sig wf of
    Left err -> Fail name ("Tier 2 unexpectedly rejected valid derivation: " <> err)
    Right () -> Pass name

expectRejectTier1 :: String -> RawSignature -> TestResult
expectRejectTier1 name sig = case SC.checkRawSignature sig fuel of
  Left _  -> Pass name
  Right _ -> Fail name "Tier 1 unexpectedly ACCEPTED invalid signature!"

expectRejectTier2 :: String -> RawSignature -> SC.WfFullSignature -> TestResult
expectRejectTier2 name sig forgedWf = case verifyFullSignature sig forgedWf of
  Left _   -> Pass name
  Right () -> Fail name "Tier 2 unexpectedly ACCEPTED forged derivation!"

proofIndexData :: [RawDataEntry]
proofIndexData =
  [ mkData "P" (RSProp RLZero) [] [] [mkCon "p" [] [], mkCon "q" [] []]
  , mkData "D" s0 [] [REl (RSProp RLZero) (RData 0 [] [])] [mkCon "c" [] [RDataCon 0 0 []]]
  , mkData "Empty" s0 [] [] []
  ]

badProofIndex :: RawSignature
badProofIndex =
  let domain = REl s0 (RData 1 [] [RDataCon 0 1 []])
      empty = REl s0 (RData 2 [] [])
      bogus = mkDef "bad" (REl (RSTyp (RLMax RLZero RLZero)) (rPi domain empty))
        (RFunctionDef (RLam (RCase 1 (RVar 0) [RBAbsurd 0] empty)))
  in MkRawSignature [bogus] proofIndexData []

-- Replay the old constructor-conflict certificate against the independent verifier.
forgedProofIndex :: TestResult
forgedProofIndex = case SC.checkRawSignature (MkRawSignature [] proofIndexData []) fuel of
  Left err -> Fail name err
  Right (_, SC.MkWfFullSignature pr dt _ ct rt _ _) ->
    let one = Suc Zero
        two = Suc one
        empty = T.TyData two T.TyNil T.TyNil
        conflict = U.UStop U.UStepsNil (U.UConflictCon Zero Zero one)
        def = W.MkWfFunDef Zero
          (T.TyPi T.TyLZero T.TyLZero (T.TyData one T.TyNil (T.TyCons (T.TyDataCon Zero one T.TyNil) T.TyNil)) empty)
          (T.TyLam (T.TyCase one S.BsNil (S.El (S.STyp S.TLZero) (S.TData two S.TSNil S.TSNil))
            empty (T.TyBsCons (T.TyBAbsurd Zero conflict) T.TyBsNil) (T.TyTVar Zero)))
        term = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
          (TM.TCCaseVar one [()] Zero (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData two TM.TCSNil TM.TCSNil))
            (TM.TCBsCons (TM.TCBAbsurd Zero []) TM.TCBsNil))))) SC.WTTNil)
        wf = SC.MkWfFullSignature pr dt (SC.WDRTCons P.WDRFun SC.WDRTNil) ct rt (SC.WDFTCons def SC.WDFTNil) term
    in case verifyFullSignature badProofIndex wf of
      Left err | "proof-irrelevant indices" `isInfixOf` err -> Pass name
      Left err -> Fail name ("unexpected rejection: " <> err)
      Right () -> Fail name "accepted a conflict between proofs"
  where name = "forged T2: proof index cannot make c unreachable"

-- Exercise conversion directly. The old neutral fast path used the
-- proof domain of idP to equate two unrelated primitive types.
neutralTests :: [TestResult]
neutralTests =
  let p = REl (RSProp RLZero) (RData 0 [] [])
      typ = REl (RSProp (RLMax RLZero RLZero)) (rPi p p)
      idP = mkDef "idP" typ (RFunctionDef (RLam (RVar 0)))
      alias = mkDef "StringAlias" (REl s1 (RSort s0)) (RFunctionDef (RPrimTy PTString))
      raw = MkRawSignature [idP, alias] proofIndexData []
      test name ctx lhs rhs expected = case SC.checkRawSignature raw fuel of
        Left err -> Fail name ("setup: " <> err)
        Right (sig, _) -> case TC.runTCM (Conv.convertTypeTermCheck fuel ctx lhs rhs) (TC.MkTCEnv sig fuel) of
          Left err | expected -> Fail name err
                   | otherwise -> Pass name
          Right _ | expected -> Pass name
                  | otherwise -> Fail name "accepted incompatible types"
      str = S.TPrimTy PTString
      char = S.TPrimTy PTChar
      call = S.TApp (S.TDef Zero)
      local = S.TApp (S.TVar Zero)
      domain = S.El (S.SProp S.TLZero) (S.TData Zero S.TSNil S.TSNil)
      lctx = Ctx.CtxLet Ctx.CtxEmpty (S.TLam (S.TVar Zero))
        (S.El (S.SProp (S.TLMax S.TLZero S.TLZero)) (S.TPi QOmega domain domain))
  in [test "negative T1: global identity is not neutral" Ctx.CtxEmpty (call str) (call char) False
     ,test "negative T1: let identity is not neutral" lctx (local str) (local char) False
     ,test "positive T1: conversion still unfolds type aliases" Ctx.CtxEmpty (S.TDef (Suc Zero)) str True]

forgedNeutral :: TestResult
forgedNeutral =
  let name = "forged T2: reducible type alias as CNDef"
      alias = mkDef "Alias" (REl s1 (RSort s0)) (RFunctionDef (RData 0 [] []))
      ty = REl s0 (RDef 0)
      value = mkDef "value" ty (RFunctionDef rawTrue)
      copy = mkDef "copy" ty (RFunctionDef (RDef 1))
      raw = MkRawSignature [alias, value, copy] [rawBoolData] []
  in case SC.checkRawSignature raw fuel of
    Right (_, SC.MkWfFullSignature pr dt ranks ct rt
        (SC.WDFTCons a (SC.WDFTCons b (SC.WDFTCons (W.MkWfFunDef idx w _) SC.WDFTNil))) term) ->
      let fake = T.TyConv (T.TyDef (Suc Zero)) (C.CType C.CSortRefl (C.CTNeu (C.CNDef Zero)))
          defs = SC.WDFTCons a (SC.WDFTCons b (SC.WDFTCons (W.MkWfFunDef idx w fake) SC.WDFTNil))
      in case verifyFullSignature raw (SC.MkWfFullSignature pr dt ranks ct rt defs term) of
        Left err | "CNDef cannot" `isInfixOf` err -> Pass name
        Left err -> Fail name ("unexpected rejection: " <> err)
        Right () -> Fail name "accepted a forged neutral head"
    Left err -> Fail name ("setup: " <> err)
    Right _ -> Fail name "unexpected definition table"

-- Exercise the workers directly. A top-level formation check would
-- reject these inputs before the introduction rule sees them.
introductionTests :: [TestResult]
introductionTests =
  let raw = MkRawSignature []
        [mkData "D" s0 [rawLevelTy] [] [mkCon "k" [] []]]
        [mkRec "R" s0 False False [rawLevelTy] []]
      l = S.STyp S.TLZero
      lev = S.El l S.TLevel
      bad = S.El l S.TLZero
      ps x = S.TSCons x S.TSNil
      dat x = S.El l (S.TData Zero (ps x) S.TSNil)
      recTy x = S.El l (S.TRec Zero (ps x))
      fun a b = S.El (S.STyp (S.TLMax S.TLZero S.TLZero)) (S.TPi QOmega a b)
      k = S.TDataCon Zero Zero S.TSNil
      r = S.TRecCon Zero S.TSNil
      lam = S.TLam S.TLZero
  in case SC.checkRawSignature raw fuel of
    Left err -> [Fail "introduction rule setup" err]
    Right (sig, _) ->
      let check name wanted u ty =
            case TC.runTCM (Typing.checkTypeF fuel Ctx.CtxEmpty u ty) (TC.MkTCEnv sig fuel) of
              Right _ | wanted -> Pass name
                      | otherwise -> Fail name "accepted a malformed introduction"
              Left err | wanted -> Fail name err
                       | otherwise -> Pass name
      in [ check "constructor accepts typed parameter" True k (dat S.TLZero)
         , check "constructor rejects untyped parameter" False k (dat S.TLevel)
         , check "record accepts typed parameter" True r (recTy S.TLZero)
         , check "record rejects untyped parameter" False r (recTy S.TLevel)
         , check "lambda accepts formed domain" True lam (fun lev lev)
         , check "lambda rejects malformed unused domain" False lam (fun bad lev)
         , check "lambda rejects malformed reducible codomain" False lam
             (fun lev (S.El l (S.TLet (S.TApp S.TLZero S.TLZero) S.TLevel)))
         ]

-- Bypass TAnn. Check an external target and infer a variable whose
-- context entry has the same type. Reduction drops the unused value.
publicSortTests :: [TestResult]
publicSortTests =
  case SC.checkRawSignature (MkRawSignature [] [] []) fuel of
    Left err -> [Fail "public sort setup" err]
    Right (sig, _) ->
      let env = TC.MkTCEnv sig fuel
          target v = S.El (S.STyp (S.TLet v S.TLZero)) S.TLevel
          invalid = target (S.TApp S.TLZero S.TLZero)
          valid = target S.TLZero
          omega = S.El (S.SInf 1) (S.TSort (S.SInf 0))
          inferPi a b = TC.runTCM (Typing.inferType Ctx.CtxEmpty (S.TPi QOmega a b)) env
          check a = TC.runTCM (Typing.checkType Ctx.CtxEmpty S.TLZero a) env
          inferVar a = TC.runTCM
            (Typing.inferType (Ctx.CtxExtend Ctx.CtxEmpty a) (S.TVar Zero)) env
          expect name wanted result = case result of
            Left err | wanted -> Fail name err
                     | otherwise -> Pass name
            Right _ | wanted -> Pass name
                    | otherwise -> Fail name "accepted a malformed level"
      in [ expect "public check rejects malformed expected level" False (check invalid)
         , expect "public check accepts reducible expected level" True (check valid)
         , expect "public inference rejects malformed result level" False (inferVar invalid)
         , expect "public inference accepts reducible result level" True (inferVar valid)
         , expect "Pi rejects hidden domain level" False (inferPi invalid omega)
         , expect "Pi rejects hidden codomain level" False (inferPi omega invalid)
         , expect "Pi accepts reducible domain level" True (inferPi valid omega)
         , expect "Pi accepts reducible codomain level" True (inferPi omega valid)
         ]

forgedPiTests :: [TestResult]
forgedPiTests =
  [ let name = "Pi level evidence " <> show (tamper, wrap)
        raw = MkRawSignature [mkDef "id" (REl (RSTyp (RLMax RLZero RLZero)) (rPi rawLevelTy rawLevelTy))
                              (RFunctionDef (RLam (RVar 0)))] [] []
    in case SC.checkRawSignature raw fuel of
      Right (_, SC.MkWfFullSignature pr dt ranks ct rt
        (SC.WDFTCons (W.MkWfFunDef idx (T.TyConv (T.TyPi l k d e) cv) body) SC.WDFTNil) term) ->
        let proof = case tamper of
              Nothing    -> T.TyPi l k d e
              Just True  -> T.TyPi T.TyLevel k d e
              Just False -> T.TyPi l T.TyLevel d e
            w = if wrap then T.TyConv proof cv else proof
            defs = SC.WDFTCons (W.MkWfFunDef idx w body) SC.WDFTNil
            cert = SC.MkWfFullSignature pr dt ranks ct rt defs term
        in case tamper of
          Just _  -> expectRejectTier2 name raw cert
          Nothing -> either (Fail name) (const (Pass name)) (verifyFullSignature raw cert)
      _ -> Fail name "unexpected certificate shape"
  | tamper <- [Nothing, Just True, Just False], wrap <- [True, False] ]

allTests :: [TestResult]
allTests = forgedPiTests ++ publicSortTests ++ introductionTests ++ neutralTests ++ [forgedNeutral] ++
  -- 1. Positive tests (Tier 1 + Tier 2)
  [ expectPassBoth "positive: Bool + not" sigValidBool
  , expectPassBoth "positive: nested constructor match and conflict" (sigNestedIndices False)
  , expectRejectTier1 "negative T1: reachable nested index marked absurd" (sigNestedIndices True)
  , expectPassBoth "positive: refine a field in the body and motive" sigRefinedField
  , expectPassBoth "positive: compose both index cuts through next" (sigIndexChain False)
  , expectRejectTier1 "negative T1: wrong field after two index cuts" (sigIndexChain True)
  , expectPassBoth "positive: dependent return after two swaps" (sigTwoSwaps False)
  , expectRejectTier1 "negative T1: wrong field after two swaps" (sigTwoSwaps True)
  , expectPassBoth "positive: cycle exposed by two swaps" (sigSwapCycle False)
  , expectRejectTier1 "negative T1: reachable diagonal after two swaps" (sigSwapCycle True)
  , expectPassBoth "positive: open level conversion and fallback" (sigOpenLevels (RBBranch 1 RLZero))
  , expectRejectTier1 "negative T1: open level fallback marked absurd" (sigOpenLevels (RBAbsurd 1))
  , expectRejectTier1 "negative T1: wrong type at open level fallback" (sigOpenLevels (RBBranch 1 RLevel))
  , expectPassBoth "positive: convertible and stuck level indices" (sigLevelIndices (RBBranch 1 RLZero))
  , expectRejectTier1 "negative T1: stuck level index marked absurd" (sigLevelIndices (RBAbsurd 1))
  , expectRejectTier1 "negative T1: ill-typed body at stuck level index" (sigLevelIndices (RBBranch 1 RLevel))
  , expectPassBoth "positive: original binder after delayed stuck" (sigDelayedStuck (RBBranch 0 (RVar 2)))
  , expectRejectTier1 "negative T1: delayed stuck marked absurd" (sigDelayedStuck (RBAbsurd 0))
  , expectRejectTier1 "negative T1: wrong binder after delayed stuck" (sigDelayedStuck (RBBranch 0 (RVar 1)))
  , expectPassBoth "positive: delayed conflict after variable pair" (sigDelayedConflict False)
  , expectRejectTier1 "negative T1: reachable branch after variable pair" (sigDelayedConflict True)
  , expectPassBoth "positive: 0-field eta Unit record + etaUnit" (sigEtaUnit True)

  -- The expected type reduces to Level, but its unused binding is ill typed.
  , let badTy = REl s0 (RLet (RApp RLZero RLZero) RLevel)
    in expectRejectTier1 "negative T1: malformed annotation hidden by reduction" $
      MkRawSignature [mkDef "badAnn" rawLevelTy (RFunctionDef (RAnn RLZero badTy))] [] []
  , let badTy = REl s0 (RLet (RApp RLZero RLZero) RLevel)
    in expectRejectTier1 "negative T1: malformed inferred annotation in let" $
      MkRawSignature [mkDef "badLet" rawLevelTy
        (RFunctionDef (RLet (RAnn RLZero badTy) RLZero))] [] []
  , let goodTy = REl s0 (RLet RLZero RLevel)
    in expectPassBoth "positive: formed reducible annotation" $
      MkRawSignature [mkDef "goodAnn" rawLevelTy (RFunctionDef (RAnn RLZero goodTy))] [] []
  , let badTy = REl (RSTyp (RLet (RApp RLZero RLZero) RLZero)) RLevel
    in expectRejectTier1 "negative T1: malformed universe in annotation" $
      MkRawSignature [mkDef "badSort" rawLevelTy (RFunctionDef (RAnn RLZero badTy))] [] []
  , let badTy = REl (RSTyp (RLet (RApp RLZero RLZero) RLZero)) RLevel
    in expectRejectTier1 "negative T1: malformed inferred universe in let" $
      MkRawSignature [mkDef "badSortLet" rawLevelTy
        (RFunctionDef (RLet (RAnn RLZero badTy) RLZero))] [] []
  , let goodTy = REl (RSTyp (RLet RLZero RLZero)) RLevel
    in expectPassBoth "positive: well-typed reducible annotation level" $
      MkRawSignature [mkDef "goodSort" rawLevelTy (RFunctionDef (RAnn RLZero goodTy))] [] []
  , let name = "forged T2: invalid formation evidence for annotation"
        raw = MkRawSignature [mkDef "ann" rawLevelTy (RFunctionDef (RAnn RLZero rawLevelTy))] [] []
    in case SC.checkRawSignature raw fuel of
      Right (_, SC.MkWfFullSignature pr dt ranks ct rt
        (SC.WDFTCons (W.MkWfFunDef idx w (T.TyConv (T.TyAnn dl _ d) cv)) SC.WDFTNil) term) ->
        let fake = T.TyConv (T.TyAnn dl T.TyLZero d) cv
            defs = SC.WDFTCons (W.MkWfFunDef idx w fake) SC.WDFTNil
        in expectRejectTier2 name raw (SC.MkWfFullSignature pr dt ranks ct rt defs term)
      _ -> Fail name "unexpected certificate shape"

  , let name = "forged T2: invalid level evidence for annotation"
        raw = MkRawSignature [mkDef "ann" rawLevelTy (RFunctionDef (RAnn RLZero rawLevelTy))] [] []
    in case SC.checkRawSignature raw fuel of
      Right (_, SC.MkWfFullSignature pr dt ranks ct rt
        (SC.WDFTCons (W.MkWfFunDef idx w (T.TyConv (T.TyAnn _ da d) cv)) SC.WDFTNil) term) ->
        let fake = T.TyConv (T.TyAnn T.TyLevel da d) cv
            defs = SC.WDFTCons (W.MkWfFunDef idx w fake) SC.WDFTNil
        in expectRejectTier2 name raw (SC.MkWfFullSignature pr dt ranks ct rt defs term)
      _ -> Fail name "unexpected certificate shape"

  , let name = "forged T2: invalid level evidence without outer conversion"
        raw = MkRawSignature [mkDef "ann" rawLevelTy (RFunctionDef (RAnn RLZero rawLevelTy))] [] []
    in case SC.checkRawSignature raw fuel of
      Right (_, SC.MkWfFullSignature pr dt ranks ct rt
        (SC.WDFTCons (W.MkWfFunDef idx w (T.TyConv (T.TyAnn _ da d) _)) SC.WDFTNil) term) ->
        let fake = T.TyAnn T.TyLevel da d
            defs = SC.WDFTCons (W.MkWfFunDef idx w fake) SC.WDFTNil
        in expectRejectTier2 name raw (SC.MkWfFullSignature pr dt ranks ct rt defs term)
      _ -> Fail name "unexpected certificate shape"

  -- 2. Adversarial RawSignature negative tests (Tier 1 must reject)
  , expectRejectTier1 "negative T1: missing case branch" $
      MkRawSignature
        [ mkDef "bad" (REl s0 (rPi rawBoolTy rawBoolTy))
            (RFunctionDef (RLam (RCase 0 (RVar 0) [RBBranch 0 rawFalse] rawBoolTy))) ]
        [rawBoolData] []

  , expectRejectTier1 "negative T1: swapped case branch order" $
      MkRawSignature
        [ mkDef "bad" (REl s0 (rPi rawBoolTy rawBoolTy))
            (RFunctionDef (RLam (RCase 0 (RVar 0) [RBBranch 1 rawTrue, RBBranch 0 rawFalse] rawBoolTy))) ]
        [rawBoolData] []

  , expectRejectTier1 "negative T1: out-of-bounds de Bruijn variable" $
      MkRawSignature
        [ mkDef "bad" (REl s0 (rPi rawBoolTy rawBoolTy))
            (RFunctionDef (RLam (RVar 5))) ]
        [rawBoolData] []

  , expectRejectTier1 "negative T1: out-of-bounds definition index" $
      MkRawSignature
        [ mkDef "bad" rawBoolTy (RFunctionDef (RDef 99)) ]
        [rawBoolData] []

  , expectRejectTier1 "negative T1: wrong TermS arity in RData" $
      MkRawSignature
        [ mkDef "bad" (REl s1 (RSort s0))
            (RFunctionDef (RData 0 [rawTrue] [])) ]
        [rawBoolData] []

  , expectRejectTier1 "negative T1: direct non-strictly-positive datatype" $
      let badData = mkData "Bad" s0 [] []
            [ mkCon "mk"
                [ REl s0 (rPi (REl s0 (RData 1 [] [])) rawBoolTy) ]
                []
            ]
      in MkRawSignature [] [rawBoolData, badData] []

  , expectRejectTier1 "negative T1: alias-hidden non-strictly-positive datatype" $
      let negDef = mkDef "Neg"
            (REl s1 (rPi (REl s1 (RSort s0)) (REl s1 (RSort s0))))
            (RFunctionDef (RLam (rPi (REl s0 (RVar 0)) rawBoolTy)))
          badData = mkData "BadAli" s0 [] []
            [ mkCon "mk"
                [ REl s0 (RApp (RDef 0) (RData 1 [] [])) ]
                []
            ]
      in MkRawSignature [negDef] [rawBoolData, badData] []

  , expectRejectTier1 "negative T1: universe violation (Set 0 field in Set 0 datatype)" $
      let badUni = mkData "BadUni" s0 [] []
            [ mkCon "mk" [ REl s1 (RSort s0) ] [] ]
      in MkRawSignature [] [badUni] []

  , expectRejectTier1 "negative T1: non-eta Unit record rejects etaUnit" (sigEtaUnit False)

  -- 3. Adversarial forged-derivation negative tests (Tier 2 must catch!)
  , let -- Forged SortLeq: claim Set 1 <= Set 0 for BadUni!
        badUniSig = MkRawSignature []
          [ mkData "BadUni" s0 [] []
              [ mkCon "mk" [ REl s1 (RSort s0) ] [] ]
          ] []
        forgedWf = SC.MkWfFullSignature
          (MkPosRanks [0] [] [])
          (SC.WDTCons (W.MkWfDatatype Zero W.WfTelEmpty (W.WfSortTyp T.TyLZero) W.WfTelEmpty) SC.WDTNil)
          SC.WDRTNil
          (SC.WACTCons
            (SC.WCTCons
              (W.MkWfDataConstructor Zero Zero
                (W.WfTelBExtend (T.TyType T.TyLZero) (W.SLeqTyp (C.LLSucL C.LLZero)) W.WfTelBEmpty)
                (P.SPTelExtend (P.SPNoOcc (P.NoOccSortTyp P.NoOccLZero)) P.SPTelEmpty)
                T.TyNil)
              SC.WCTNil)
            SC.WACTNil)
          SC.WRTNil
          SC.WDFTNil
          (SC.MkWfTermination [] SC.WTTNil)
    in expectRejectTier2 "forged T2: SortLeq(lsuc lzero <= lzero) universe bypass" badUniSig forgedWf

  , let -- Take a genuine Tier 1 derivation for etaUnit (with eta=True),
        -- then flip rawRecEta to False and feed to Tier 2!
        forgedEtaResult = case SC.checkRawSignature (sigEtaUnit True) fuel of
          Left err -> Fail "forged T2: CRecEta on non-eta record" ("setup failed: " <> err)
          Right (_, validWf) ->
            expectRejectTier2 "forged T2: CRecEta on non-eta record" (sigEtaUnit False) validWf
    in forgedEtaResult

  , let -- Forged CRefl equating true == false inside a bogus proof `bad : Eq Bool true false = refl`
        badEqSig = MkRawSignature
          [ mkDef "bad"
              (REl s0 (RData 1 [RData 0 [] [], rawTrue] [rawFalse]))
              (RFunctionDef (RDataCon 1 0 []))
          ]
          [rawBoolData, rawEqData] []
        forgedEqWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData, rawEqData] []) fuel of
          Left err -> Fail "forged T2: CRefl equating true and false" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let bogusDef = W.MkWfFunDef Zero
                  (T.TyData (Suc Zero)
                    (T.TyCons (T.TyData Zero T.TyNil T.TyNil)
                      (T.TyCons (T.TyDataCon Zero Zero T.TyNil) T.TyNil))
                    (T.TyCons (T.TyDataCon Zero (Suc Zero) T.TyNil) T.TyNil))
                  (T.TyConv (T.TyDataCon (Suc Zero) Zero T.TyNil)
                    (C.CType C.CSortRefl
                      (C.CTData (Suc Zero)
                        (C.CSCons C.CRefl (C.CSCons C.CRefl C.CSNil))
                        (C.CSCons C.CRefl C.CSNil))))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLBody (TM.TCDataCon (Suc Zero) Zero TM.TCSNil))) SC.WTTNil)
            in expectRejectTier2 "forged T2: CRefl equating true and false" badEqSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons bogusDef SC.WDFTNil) okTerm)
    in forgedEqWf

  , let -- Forged NoOccData claiming negative self-occurrence `Bad -> Bool` has no occurrence of `Bad`!
        badPosSig = MkRawSignature []
          [ rawBoolData
          , mkData "Bad" s0 [] []
              [ mkCon "mk"
                  [ REl s0 (rPi (REl s0 (RData 1 [] [])) rawBoolTy) ]
                  []
              ]
          ] []
        forgedPosWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData] []) fuel of
          Left err -> Fail "forged T2: NoOccData hiding negative self-occurrence" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature _ (SC.WDTCons d0 SC.WDTNil) _ (SC.WACTCons c0 SC.WACTNil) _ _ _) ->
            let forgedData = W.MkWfDatatype (Suc Zero) W.WfTelEmpty (W.WfSortTyp T.TyLZero) W.WfTelEmpty
                forgedCon  = W.MkWfDataConstructor (Suc Zero) Zero
                  (W.WfTelBExtend
                    (T.TyPi T.TyLZero T.TyLZero (T.TyData (Suc Zero) T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                    (W.SLeqTyp C.LLRefl) W.WfTelBEmpty)
                  (P.SPTelExtend
                    (P.SPPi (P.NoOccData (Suc Zero) P.NoOccNil P.NoOccNil)
                            (P.SPNoOcc (P.NoOccData Zero P.NoOccNil P.NoOccNil)))
                    P.SPTelEmpty)
                  T.TyNil
            in expectRejectTier2 "forged T2: NoOccData hiding negative self-occurrence" badPosSig
                 (SC.MkWfFullSignature
                   (MkPosRanks [0, 1] [] [])
                   (SC.WDTCons d0 (SC.WDTCons forgedData SC.WDTNil))
                   SC.WDRTNil
                   (SC.WACTCons c0 (SC.WACTCons (SC.WCTCons forgedCon SC.WCTNil) SC.WACTNil))
                   SC.WRTNil SC.WDFTNil (SC.MkWfTermination [] SC.WTTNil))
          Right _ -> Fail "forged T2: NoOccData hiding negative self-occurrence" "unexpected table shape"
    in forgedPosWf

  -- 4. Indexed datatypes & proof-relevant unification tests (Iteration 5)
  , let name = "negative T1: proof index cannot make c unreachable"
    in case SC.checkRawSignature badProofIndex fuel of
      Left err | "absurd branch is actually reachable" `isInfixOf` err -> Pass name
      Left err -> Fail name ("unexpected rejection: " <> err)
      Right _ -> Fail name "accepted a reachable absurd branch"
  , forgedProofIndex
  , expectPassBoth "positive: c inhabits D q by proof irrelevance" $
      MkRawSignature [mkDef "witness" (REl s0 (RData 1 [] [RDataCon 0 1 []]))
        (RFunctionDef (RDataCon 1 0 []))] proofIndexData []

  , let -- Nat = data 0 (zero=0, suc=1), Bot = data 1 (empty), Eq = data 2 (refl=0)
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        rawBotData = mkData "Bot" s0 [] [] []
        -- cycleAbsurd : (n : Nat) → Eq Nat n (suc n) → Bot
        rawCycleDef = mkDef "cycleAbsurd"
          (REl s0 (rPi (REl s0 (RData 0 [] []))
            (REl s0 (rPi (REl s0 (RData 2 [RData 0 [] [], RVar 0] [RDataCon 0 1 [RVar 0]]))
              (REl s0 (RData 1 [] []))))))
          (RFunctionDef (RLam (RLam
            (RCase 2 (RVar 0) [RBAbsurd 0] (REl s0 (RData 1 [] []))))))
    in expectPassBoth "positive: cycleAbsurd (UCycleL + RBAbsurd)" $
         MkRawSignature [rawCycleDef] [rawNatData, rawBotData, rawEqData] []

  , let -- Negative T1: bogus RBAbsurd on a REACHABLE branch (`not` marking `true` absurd!)
        bogusAbsurd = mkDef "badAbsurd"
          (REl s0 (rPi rawBoolTy rawBoolTy))
          (RFunctionDef (RLam (RCase 0 (RVar 0) [RBAbsurd 0, RBBranch 1 rawTrue] rawBoolTy)))
    in expectRejectTier1 "negative T1: bogus RBAbsurd on reachable Bool.true branch" $
         MkRawSignature [bogusAbsurd] [rawBoolData] []

  , let -- Negative T1: bogus RBAbsurd on reachable `Eq Bool true true → Bool`!
        bogusEqAbsurd = mkDef "badEqAbsurd"
          (REl s0 (rPi (REl s0 (RData 1 [RData 0 [] [], rawTrue] [rawTrue])) rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBAbsurd 0] rawBoolTy)))
    in expectRejectTier1 "negative T1: bogus RBAbsurd on reachable Eq true true" $
         MkRawSignature [bogusEqAbsurd] [rawBoolData, rawEqData] []

  , let -- Forged T2: UConflictCon claiming Bool.true /= Bool.true on `Eq Bool true true → Bool`!
        badConflictSig = MkRawSignature
          [ mkDef "forgedConflict"
              (REl s0 (rPi (REl s0 (RData 1 [RData 0 [] [], rawTrue] [rawTrue])) rawBoolTy))
              (RFunctionDef (RLam (RCase 1 (RVar 0) [RBAbsurd 0] rawBoolTy)))
          ]
          [rawBoolData, rawEqData] []
        forgedConflictWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData, rawEqData] []) fuel of
          Left err -> Fail "forged T2: UConflictCon claiming true /= true" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let forgedDef = W.MkWfFunDef Zero
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData (Suc Zero)
                            (T.TyCons (T.TyData Zero T.TyNil T.TyNil)
                              (T.TyCons (T.TyDataCon Zero Zero T.TyNil) T.TyNil))
                            (T.TyCons (T.TyDataCon Zero Zero T.TyNil) T.TyNil))
                          (T.TyData Zero T.TyNil T.TyNil))
                  (T.TyLam
                    (T.TyCase (Suc Zero) S.BsNil (S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil))
                      (T.TyData Zero T.TyNil T.TyNil)
                      (T.TyBsCons (T.TyBAbsurd Zero (U.UStop U.UStepsNil (U.UConflictCon Zero Zero Zero))) T.TyBsNil)
                      (T.TyTVar Zero)))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
                  (TM.TCCaseVar (Suc Zero) [()] Zero
                    (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData Zero TM.TCSNil TM.TCSNil))
                    (TM.TCBsCons (TM.TCBAbsurd Zero []) TM.TCBsNil))))) SC.WTTNil)
            in expectRejectTier2 "forged T2: UConflictCon claiming true /= true" badConflictSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons forgedDef SC.WDFTNil) okTerm)
    in forgedConflictWf

  -- 5. Universe polymorphism & Max-Plus level algebra tests (Iteration 6)
  , let -- Universe-polymorphic identity: id : (a : Level) → (A : Set a) → A → A  (type lives in Setω = RSInf 0)
        polyId = mkDef "id"
          (REl (RSInf 0) (rPi rawLevelTy
            (REl (RSTyp (RLSuc (RVar 0))) (rPi (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
              (REl (RSTyp (RVar 1)) (rPi (REl (RSTyp (RVar 1)) (RVar 0))
                (REl (RSTyp (RVar 2)) (RVar 1))))))))
          (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
    in expectPassBoth "positive: universe-polymorphic id (Setω)" $
         MkRawSignature [polyId] [] []

  , let -- Universe-polymorphic Eq: data Eq (a : Level) (A : Set a) (x : A) : A → Set a
        polyEqData = mkData "Eq" (RSTyp (RVar 2))
          [ rawLevelTy                                          -- a : Level
          , REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))) -- A : Set a
          , REl (RSTyp (RVar 1)) (RVar 0)                       -- x : A
          ]
          [ REl (RSTyp (RVar 2)) (RVar 1) ]                     -- y : A
          [ mkCon "refl" [] [RVar 0] ]
        -- Max-Plus algebra test: (a b : Level) → Eq lzero Level (lsuc (a ⊔ b)) (lsuc b ⊔ lsuc a) = λ a b → refl
        levelAlgDef = mkDef "maxSucComm"
          (REl s0 (rPi rawLevelTy (REl s0 (rPi rawLevelTy
            (REl s0 (RData 0
              [ RLZero
              , RLevel
              , RLSuc (RLMax (RVar 1) (RVar 0))
              ]
              [ RLMax (RLSuc (RVar 0)) (RLSuc (RVar 1)) ]))))))
          (RFunctionDef (RLam (RLam (RDataCon 0 0 []))))
    in expectPassBoth "positive: poly Eq + Max-Plus lsuc(a⊔b) ≡ lsuc b ⊔ lsuc a" $
         MkRawSignature [levelAlgDef] [polyEqData] []

  , let -- Negative T1: datatype claiming Setω field fits inside Set a!
        badPolyData = mkData "BadPoly" (RSTyp (RVar 0))
          [ rawLevelTy ] []
          [ mkCon "mk"
              [ REl (RSInf 0) (rPi rawLevelTy (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))) ]
              []
          ]
    in expectRejectTier1 "negative T1: Setω field inside Set a datatype" $
         MkRawSignature [] [badPolyData] []

  , let -- Negative T1: bogus level equality lsuc a ≡ a via refl!
        polyEqData = mkData "Eq" (RSTyp (RVar 2))
          [ rawLevelTy
          , REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0)))
          , REl (RSTyp (RVar 1)) (RVar 0)
          ]
          [ REl (RSTyp (RVar 2)) (RVar 1) ]
          [ mkCon "refl" [] [RVar 0] ]
        badLevelEq = mkDef "badLevel"
          (REl s0 (rPi rawLevelTy
            (REl s0 (RData 0 [RLZero, RLevel, RLSuc (RVar 0)] [RVar 0]))))
          (RFunctionDef (RLam (RDataCon 0 0 [])))
    in expectRejectTier1 "negative T1: invalid level equation lsuc a ≡ a rejected" $
         MkRawSignature [badLevelEq] [polyEqData] []

  , let -- Forged T2: claim lsuc a <= a via bogus LLRefl inside CLevel!
        polyEqData = mkData "Eq" (RSTyp (RVar 2))
          [ rawLevelTy
          , REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0)))
          , REl (RSTyp (RVar 1)) (RVar 0)
          ]
          [ REl (RSTyp (RVar 2)) (RVar 1) ]
          [ mkCon "refl" [] [RVar 0] ]
        badLevelSig = MkRawSignature
          [ mkDef "forgedLevel"
              (REl s0 (rPi rawLevelTy
                (REl s0 (RData 0 [RLZero, RLevel, RLSuc (RVar 0)] [RVar 0]))))
              (RFunctionDef (RLam (RDataCon 0 0 [])))
          ]
          [polyEqData] []
        forgedLevelWf = case SC.checkRawSignature (MkRawSignature [] [polyEqData] []) fuel of
          Left err -> Fail "forged T2: LevelLeq claiming lsuc a <= a" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let forgedDef = W.MkWfFunDef Zero
                  (T.TyPi T.TyLZero T.TyLZero T.TyLevel
                    (T.TyData Zero
                      (T.TyCons T.TyLZero
                        (T.TyCons T.TyLevel
                          (T.TyCons (T.TyLSuc (T.TyTVar Zero)) T.TyNil)))
                      (T.TyCons (T.TyTVar Zero) T.TyNil)))
                  (T.TyLam
                    (T.TyConv (T.TyDataCon Zero Zero T.TyNil)
                      (C.CType C.CSortRefl
                        (C.CTData Zero
                          (C.CSCons C.CRefl (C.CSCons C.CRefl (C.CSCons C.CRefl C.CSNil)))
                          (C.CSCons (C.CLevel (C.LLSucL C.LLRefl) (C.LLSucR C.LLRefl)) C.CSNil)))))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody (TM.TCDataCon Zero Zero TM.TCSNil)))) SC.WTTNil)
            in expectRejectTier2 "forged T2: LevelLeq claiming lsuc a <= a" badLevelSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons forgedDef SC.WDFTNil) okTerm)
    in forgedLevelWf

  -- 6. Size-Change Termination tests (Iteration 7)
  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        nat2ToNat = REl s0 (rPi natTy natToNat)
        rZero = RDataCon 0 0 []
        rSuc x = RDataCon 0 1 [x]
        -- countdown2 (suc b) a = countdown2 a b  (classic LJBA 2001 SCP benchmark!)
        cd2Def = mkDef "countdown2" nat2ToNat
          (RFunctionDef (RLam (RLam
            (RCase 0 (RVar 1)
              [ RBBranch 0 rZero
              , RBBranch 1 (RApp (RApp (RDef 0) (RVar 1)) (RVar 0))
              ]
              natTy))))
    in expectPassBoth "positive: countdown2 (SCP argument-swap M^2 has OLt diag)" $
         MkRawSignature [cd2Def] [rawNat] []

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        -- loop n = loop n
        loopDef = mkDef "loop" natToNat
          (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
    in expectRejectTier1 "negative T1: loop n = loop n rejected by termination checker" $
         MkRawSignature [loopDef] [rawNat] []

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        -- badPred zero = zero; badPred (suc n) = badPred (suc n)
        badPredDef = mkDef "badPred" natToNat
          (RFunctionDef (RLam (RCase 0 (RVar 0)
            [ RBBranch 0 (RDataCon 0 0 [])
            , RBBranch 1 (RApp (RDef 0) (RDataCon 0 1 [RVar 0]))
            ]
            natTy)))
    in expectRejectTier1 "negative T1: badPred (suc n) = badPred (suc n) rejected" $
         MkRawSignature [badPredDef] [rawNat] []

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        -- loop0 : Nat; loop0 = loop0
        loop0Def = mkDef "loop0" natTy (RFunctionDef (RDef 0))
    in expectRejectTier1 "negative T1: 0-arity loop0 = loop0 rejected" $
         MkRawSignature [loop0Def] [rawNat] []

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        -- apply f x = f x; loopHO n = apply loopHO n
        applyDef = mkDef "apply" (REl s0 (rPi natToNat natToNat))
          (RFunctionDef (RLam (RLam (RApp (RVar 1) (RVar 0)))))
        loopHODef = mkDef "loopHO" natToNat
          (RFunctionDef (RLam (RApp (RApp (RDef 0) (RDef 1)) (RVar 0))))
    in expectRejectTier1 "negative T1: higher-order loopHO n = apply loopHO n rejected" $
         MkRawSignature [applyDef, loopHODef] [rawNat] []

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        -- Forged T2: loop n = loop n claiming [[OLe]] terminates!
        loopSig = MkRawSignature
          [ mkDef "loop" natToNat (RFunctionDef (RLam (RApp (RDef 0) (RVar 0)))) ]
          [rawNat] []
        forgedLoopWf = case SC.checkRawSignature (MkRawSignature [] [rawNat] []) fuel of
          Left err -> Fail "forged T2: non-terminating loop [[OLe]]" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let tyLoop = W.MkWfFunDef Zero
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                  (T.TyLam (T.TyApp (S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil)) (T.TyDef Zero) (T.TyTVar Zero)))
                forgedEdge = TM.MkCallEdge 0 (Suc (Suc Zero)) 0 [[TM.OLe, TM.OUn], [TM.OUn, TM.OLe]]
                forgedTerm = SC.MkWfTermination [forgedEdge]
                  (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
                    (TM.TCFunCall Zero (TM.TCLCons (TM.TCVar Zero) TM.TCLNil))))) SC.WTTNil)
            in expectRejectTier2 "forged T2: non-terminating loop [[OLe]]" loopSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons tyLoop SC.WDFTNil) forgedTerm)
    in forgedLoopWf

  , let rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        natToNat = REl s0 (rPi natTy natTy)
        -- Forged T2: mutual loop f n = g n; g n = f n omitting transitive closure edges f->f, g->g!
        mutSig = MkRawSignature
          [ mkDef "f" natToNat (RFunctionDef (RLam (RApp (RDef 1) (RVar 0))))
          , mkDef "g" natToNat (RFunctionDef (RLam (RApp (RDef 0) (RVar 0))))
          ]
          [rawNat] []
        forgedMutWf = case SC.checkRawSignature (MkRawSignature [] [rawNat] []) fuel of
          Left err -> Fail "forged T2: non-closed mutual loop graph" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let tyF = W.MkWfFunDef Zero
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                  (T.TyLam (T.TyApp (S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil)) (T.TyDef (Suc Zero)) (T.TyTVar Zero)))
                tyG = W.MkWfFunDef (Suc Zero)
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                  (T.TyLam (T.TyApp (S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil)) (T.TyDef Zero) (T.TyTVar Zero)))
                eFG = TM.MkCallEdge 0 (Suc (Suc Zero)) 1 [[TM.OLe, TM.OUn], [TM.OUn, TM.OLe]]
                eGF = TM.MkCallEdge 1 (Suc (Suc Zero)) 0 [[TM.OLe, TM.OUn], [TM.OUn, TM.OLe]]
                forgedTerm = SC.MkWfTermination [eFG, eGF]
                  (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
                    (TM.TCFunCall (Suc Zero) (TM.TCLCons (TM.TCVar Zero) TM.TCLNil)))))
                    (SC.WTTCons (TM.DCCFun (Suc Zero) (TM.PLLam (TM.PLBody
                      (TM.TCFunCall Zero (TM.TCLCons (TM.TCVar Zero) TM.TCLNil)))))
                      SC.WTTNil))
            in expectRejectTier2 "forged T2: non-closed mutual loop graph" mutSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun (SC.WDRTCons P.WDRFun SC.WDRTNil)) cTab rTab (SC.WDFTCons tyF (SC.WDFTCons tyG SC.WDFTNil)) forgedTerm)
    in forgedMutWf

  -- 7. Definitional Proof Irrelevance (`Prop ℓ` & `Propω`) tests (Iteration 8)
  , let -- Squash : (A : Set) → Prop; squash : A → Squash A
        -- squashIrr : (x y : Bool) → Eq Bool (squash x) (squash y) = refl!
        p0 = RSProp RLZero
        rawSquashData = mkData "Squash" p0
          [ REl s1 (RSort s0) ] []
          [ mkCon "squash" [ REl s0 (RVar 0) ] [] ]
        -- Poly Eq (data 2): (a : Level) (A : Set a) (x : A) : A → Set a (wait: Eq over Prop needs Prop param! Use Prop-parameterized EqP!)
        rawEqPropData = mkData "EqP" s0
          [ REl s1 (RSort p0)       -- P : Prop 0
          , REl p0 (RVar 0)         -- x : P
          ]
          [ REl p0 (RVar 1) ]       -- y : P
          [ mkCon "reflP" [] [RVar 0] ]
        squashBool = RData 1 [RData 0 [] []] []
        squashIrrDef = mkDef "squashIrr"
          (REl s0 (rPi rawBoolTy (REl s0 (rPi rawBoolTy
            (REl s0 (RData 2 [squashBool, RDataCon 1 0 [RVar 1]] [RDataCon 1 0 [RVar 0]]))))))
          (RFunctionDef (RLam (RLam (RDataCon 2 0 []))))
    in expectPassBoth "positive: Squash + CPropIrrel (squash x ≡ squash y)" $
         MkRawSignature [squashIrrDef] [rawBoolData, rawSquashData, rawEqPropData] []

  , let -- Positive: ⊥ᵖ : Prop eliminates into Bool : Set (0 constructors → allBranchesAbsurd = True!)
        p0 = RSProp RLZero
        rawBotP = mkData "BotP" p0 [] [] []
        exfalsoP = mkDef "exfalsoP"
          (REl s0 (rPi (REl p0 (RData 1 [] [])) rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [] rawBoolTy)))
    in expectPassBoth "positive: empty Prop (⊥ᵖ) large-eliminates into Set" $
         MkRawSignature [exfalsoP] [rawBoolData, rawBotP] []

  , let -- Negative T1: unsquash : Squash Bool → Bool MUST BE REJECTED (Prop→Set non-absurd elimination)!
        p0 = RSProp RLZero
        rawSquashData = mkData "Squash" p0
          [ REl s1 (RSort s0) ] []
          [ mkCon "squash" [ REl s0 (RVar 0) ] [] ]
        unsquashDef = mkDef "unsquash"
          (REl s0 (rPi (REl p0 (RData 1 [RData 0 [] []] [])) rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 0)] rawBoolTy)))
    in expectRejectTier1 "negative T1: unsquash (Squash Bool → Bool) Prop->Set rejected" $
         MkRawSignature [unsquashDef] [rawBoolData, rawSquashData] []

  , let -- Negative T1: BadBox : Prop with relevant Bool : Set field MUST BE REJECTED!
        p0 = RSProp RLZero
        badBoxRec = mkRec "BadBox" p0 True False [] [rawBoolTy]
    in expectRejectTier1 "negative T1: Prop record with relevant Set field rejected" $
         MkRawSignature [] [rawBoolData] [badBoxRec]

  , let -- Forged T2: CPropIrrel applied to relevant Bool (claiming true == false in Set!)
        badEqSig = MkRawSignature
          [ mkDef "badIrr"
              (REl s0 (RData 1 [RData 0 [] [], rawTrue] [rawFalse]))
              (RFunctionDef (RDataCon 1 0 []))
          ]
          [rawBoolData, rawEqData] []
        forgedIrrWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData, rawEqData] []) fuel of
          Left err -> Fail "forged T2: CPropIrrel on Set Bool" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let bogusDef = W.MkWfFunDef Zero
                  (T.TyData (Suc Zero)
                    (T.TyCons (T.TyData Zero T.TyNil T.TyNil)
                      (T.TyCons (T.TyDataCon Zero Zero T.TyNil) T.TyNil))
                    (T.TyCons (T.TyDataCon Zero (Suc Zero) T.TyNil) T.TyNil))
                  (T.TyConv (T.TyDataCon (Suc Zero) Zero T.TyNil)
                    (C.CType C.CSortRefl
                      (C.CTData (Suc Zero)
                        (C.CSCons C.CRefl (C.CSCons C.CRefl C.CSNil))
                        (C.CSCons C.CPropIrrel C.CSNil))))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLBody (TM.TCDataCon (Suc Zero) Zero TM.TCSNil))) SC.WTTNil)
            in expectRejectTier2 "forged T2: CPropIrrel on Set Bool" badEqSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons bogusDef SC.WDFTNil) okTerm)
    in forgedIrrWf

  , let -- Forged T2: TyCase large-eliminating Squash Bool : Prop into Bool : Set!
        p0 = RSProp RLZero
        rawSquashData = mkData "Squash" p0
          [ REl s1 (RSort s0) ] []
          [ mkCon "squash" [ REl s0 (RVar 0) ] [] ]
        badUnsquashSig = MkRawSignature
          [ mkDef "unsquash"
              (REl s0 (rPi (REl p0 (RData 1 [RData 0 [] []] [])) rawBoolTy))
              (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 0)] rawBoolTy)))
          ]
          [rawBoolData, rawSquashData] []
        forgedPropElimWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData, rawSquashData] []) fuel of
          Left err -> Fail "forged T2: Prop->Set TyCase on Squash" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let bogusDef = W.MkWfFunDef Zero
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData (Suc Zero) (T.TyCons (T.TyData Zero T.TyNil T.TyNil) T.TyNil) T.TyNil)
                          (T.TyData Zero T.TyNil T.TyNil))
                  (T.TyLam
                    (T.TyCase (Suc Zero) S.BsNil (S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil))
                      (T.TyData Zero T.TyNil T.TyNil)
                      (T.TyBsCons (T.TyBBranch Zero (S.TVar Zero) (T.TyTVar Zero)) T.TyBsNil)
                      (T.TyTVar Zero)))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
                  (TM.TCCaseVar (Suc Zero) [] Zero
                    (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData Zero TM.TCSNil TM.TCSNil))
                    (TM.TCBsCons (TM.TCBBranch Zero [()] (TM.TCVar Zero)) TM.TCBsNil))))) SC.WTTNil)
            in expectRejectTier2 "forged T2: Prop->Set TyCase on Squash" badUnsquashSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons bogusDef SC.WDFTNil) okTerm)
    in forgedPropElimWf

  -- 8. Mutual Strict Positivity (Datatypes + Records) & First-Class Literals (Iteration 9)
  , let -- Mutual positive indexed datatypes: Nat (0), Even (1), Odd (2)
        rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        rawEven = mkData "Even" s0 [] [natTy]
          [ mkCon "eZero" [] [RDataCon 0 0 []]
          , mkCon "eSuc"  [natTy, REl s0 (RData 2 [] [RVar 0])] [RDataCon 0 1 [RVar 1]]
          ]
        rawOdd = mkData "Odd" s0 [] [natTy]
          [ mkCon "oSuc"  [natTy, REl s0 (RData 1 [] [RVar 0])] [RDataCon 0 1 [RVar 1]]
          ]
        -- even2 : Even (suc (suc zero)) = eSuc (suc zero) (oSuc zero eZero)
        even2Def = mkDef "even2"
          (REl s0 (RData 1 [] [RDataCon 0 1 [RDataCon 0 1 [RDataCon 0 0 []]]]))
          (RFunctionDef (RDataCon 1 1
            [ RDataCon 0 1 [RDataCon 0 0 []]
            , RDataCon 2 0 [RDataCon 0 0 [], RDataCon 1 0 []]
            ]))
    in expectPassBoth "positive: mutual indexed datatypes Even/Odd + even2" $
         MkRawSignature [even2Def] [rawNat, rawEven, rawOdd] []

  , let -- Mutual NEGATIVE datatype cycle: BadA = (BadB -> Bool) -> BadA, BadB = BadA -> BadB
        badA = mkData "BadA" s0 [] []
          [ mkCon "mkA" [REl s0 (rPi (REl s0 (RData 2 [] [])) rawBoolTy)] [] ]
        badB = mkData "BadB" s0 [] []
          [ mkCon "mkB" [REl s0 (RData 1 [] [])] [] ]
    in expectRejectTier1 "negative T1: mutual negative datatype cycle BadA/BadB rejected" $
         MkRawSignature [] [rawBoolData, badA, badB] []

  , let -- Negative self-referential record: record BadRec where field f : BadRec -> Bool
        badRec = mkRec "BadRec" s0 False False []
          [ REl s0 (rPi (REl s0 (RRec 0 [])) rawBoolTy) ]
    in expectRejectTier1 "negative T1: negative self-referential record BadRec rejected" $
         MkRawSignature [] [rawBoolData] [badRec]

  , let -- Mutual record + datatype negative cycle: Box = { f : Bad -> Bool }, Bad = mk : Box -> Bad
        badBox = mkRec "Box" s0 False False []
          [ REl s0 (rPi (REl s0 (RData 1 [] [])) rawBoolTy) ]
        badData = mkData "Bad" s0 [] []
          [ mkCon "mk" [REl s0 (RRec 0 [])] [] ]
    in expectRejectTier1 "negative T1: mutual record+datatype negative cycle Box/Bad rejected" $
         MkRawSignature [] [rawBoolData, badData] [badBox]

  , let -- Forged T2: mutual negative cycle BadA/BadB with bogus PosRanks [0, 1, 1]
        badA = mkData "BadA" s0 [] []
          [ mkCon "mkA" [REl s0 (rPi (REl s0 (RData 2 [] [])) rawBoolTy)] [] ]
        badB = mkData "BadB" s0 [] []
          [ mkCon "mkB" [REl s0 (RData 1 [] [])] [] ]
        badMutSig = MkRawSignature [] [rawBoolData, badA, badB] []
        forgedMutPosWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData] []) fuel of
          Left err -> Fail "forged T2: mutual negative BadA/BadB with equal ranks" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature _ (SC.WDTCons d0 SC.WDTNil) _ (SC.WACTCons c0 SC.WACTNil) _ _ _) ->
            let wfA  = W.MkWfDatatype (Suc Zero) W.WfTelEmpty (W.WfSortTyp T.TyLZero) W.WfTelEmpty
                wfB  = W.MkWfDatatype (Suc (Suc Zero)) W.WfTelEmpty (W.WfSortTyp T.TyLZero) W.WfTelEmpty
                conA = W.MkWfDataConstructor (Suc Zero) Zero
                  (W.WfTelBExtend
                    (T.TyPi T.TyLZero T.TyLZero (T.TyData (Suc (Suc Zero)) T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                    (W.SLeqTyp C.LLRefl) W.WfTelBEmpty)
                  (P.SPTelExtend
                    (P.SPPi (P.NoOccData (Suc (Suc Zero)) P.NoOccNil P.NoOccNil)
                            (P.SPNoOcc (P.NoOccData Zero P.NoOccNil P.NoOccNil)))
                    P.SPTelEmpty)
                  T.TyNil
                conB = W.MkWfDataConstructor (Suc (Suc Zero)) Zero
                  (W.WfTelBExtend
                    (T.TyData (Suc Zero) T.TyNil T.TyNil)
                    (W.SLeqTyp C.LLRefl) W.WfTelBEmpty)
                  (P.SPTelExtend
                    (P.SPData (Suc Zero) P.NoOccNil P.NoOccNil)
                    P.SPTelEmpty)
                  T.TyNil
            in expectRejectTier2 "forged T2: mutual negative BadA/BadB with equal ranks" badMutSig
                 (SC.MkWfFullSignature
                   (MkPosRanks [0, 1, 1] [] [])
                   (SC.WDTCons d0 (SC.WDTCons wfA (SC.WDTCons wfB SC.WDTNil)))
                   SC.WDRTNil
                   (SC.WACTCons c0 (SC.WACTCons (SC.WCTCons conA SC.WCTNil) (SC.WACTCons (SC.WCTCons conB SC.WCTNil) SC.WACTNil)))
                   SC.WRTNil SC.WDFTNil (SC.MkWfTermination [] SC.WTTNil))
          Right _ -> Fail "forged T2: mutual negative BadA/BadB with equal ranks" "unexpected table shape"
    in forgedMutPosWf

  , let -- Positive: First-class primitive types & literals (Char, String, Word64, Float) + definitional eq!
        charTy = REl s0 (RPrimTy PTChar)
        strTy  = REl s0 (RPrimTy PTString)
        w64Ty  = REl s0 (RPrimTy PTWord64)
        fltTy  = REl s0 (RPrimTy PTFloat)
        defs =
          [ mkDef "c1" charTy (RFunctionDef (RLit (LChar 'a')))
          , mkDef "s1" strTy  (RFunctionDef (RLit (LString "hello")))
          , mkDef "w1" w64Ty  (RFunctionDef (RLit (LWord64 42)))
          , mkDef "f1" fltTy  (RFunctionDef (RLit (LFloat "3.14")))
          , mkDef "eqChar"
              (REl s0 (RData 0 [RPrimTy PTChar, RDef 0] [RLit (LChar 'a')]))
              (RFunctionDef (RDataCon 0 0 []))
          , mkDef "eqStr"
              (REl s0 (RData 0 [RPrimTy PTString, RDef 1] [RLit (LString "hello")]))
              (RFunctionDef (RDataCon 0 0 []))
          ]
    in expectPassBoth "positive: primitive literals Char/String/Word64/Float + refl eq" $
         MkRawSignature defs [rawEqData] []

  , let -- Negative T1: unequal String literals ("hello" == "world") rejected!
        badLitEq = mkDef "badStrEq"
          (REl s0 (RData 0 [RPrimTy PTString, RLit (LString "hello")] [RLit (LString "world")]))
          (RFunctionDef (RDataCon 0 0 []))
    in expectRejectTier1 "negative T1: unequal String literals rejected" $
         MkRawSignature [badLitEq] [rawEqData] []

  -- 9. Coinductive Records & Guarded Corecursion tests (Iteration 10)
  , let -- Positive: coinductive Stream (rec 0) + zeros, repeat, natsFrom, mutual alt01/alt10!
        rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        rZero = RDataCon 0 0 []
        rSuc x = RDataCon 0 1 [x]
        rawStreamRec = mkRec "Stream" s0 False True
          [ REl s1 (RSort s0) ]                 -- A : Set
          [ REl s0 (RVar 0)                     -- head : A
          , REl s0 (RRec 0 [RVar 1])            -- tail : Stream A
          ]
        streamNatTy = REl s0 (RRec 0 [RData 0 [] []])
        defs =
          [ mkDef "zeros" streamNatTy
              (RFunctionDef (RRecCon 0 [rZero, RDef 0]))
          , mkDef "natsFrom" (REl s0 (rPi natTy streamNatTy))
              (RFunctionDef (RLam (RRecCon 0 [RVar 0, RApp (RDef 1) (rSuc (RVar 0))])))
          , mkDef "alt01" streamNatTy
              (RFunctionDef (RRecCon 0 [rZero, RDef 3]))
          , mkDef "alt10" streamNatTy
              (RFunctionDef (RRecCon 0 [rSuc rZero, RDef 2]))
          ]
    in expectPassBoth "positive: coinductive Stream + zeros, natsFrom, mutual alt01/alt10" $
         MkRawSignature defs [rawNat] [rawStreamRec]

  , let -- Negative T1: coinductive record with eta=True rejected!
        badCoEta = mkRec "BadStream" s0 True True []
          [ rawBoolTy, REl s0 (RRec 0 []) ]
    in expectRejectTier1 "negative T1: coinductive record with eta=True rejected" $
         MkRawSignature [] [rawBoolData] [badCoEta]

  , let -- Negative T1: unguarded stream bad = bad rejected!
        streamRec = mkRec "Stream" s0 False True [] [ rawBoolTy, REl s0 (RRec 0 []) ]
        badDef = mkDef "bad" (REl s0 (RRec 0 [])) (RFunctionDef (RDef 0))
    in expectRejectTier1 "negative T1: unguarded corecursion bad = bad rejected" $
         MkRawSignature [badDef] [rawBoolData] [streamRec]

  , let -- Negative T1: projection-destroyed guard badTail = { true, tail badTail } rejected!
        streamRec = mkRec "Stream" s0 False True [] [ rawBoolTy, REl s0 (RRec 0 []) ]
        badTail = mkDef "badTail" (REl s0 (RRec 0 []))
          (RFunctionDef (RRecCon 0 [rawTrue, RProj 0 (RDef 0) 1]))
    in expectRejectTier1 "negative T1: projection-destroyed guard badTail rejected" $
         MkRawSignature [badTail] [rawBoolData] [streamRec]

  , let -- Negative T1: non-coinductive inductive record does NOT guard corecursion!
        indStreamRec = mkRec "IndStream" s0 False False [] [ rawBoolTy, REl s0 (RRec 0 []) ]
        badInd = mkDef "badInd" (REl s0 (RRec 0 []))
          (RFunctionDef (RRecCon 0 [rawTrue, RDef 0]))
    in expectRejectTier1 "negative T1: inductive record cannot guard corecursion" $
         MkRawSignature [badInd] [rawBoolData] [indStreamRec]

  , let -- Negative T1: mixed induction + destructive tail counterexample `evil`!
        -- evil zero = { true, evil (suc zero) }  [guard=OLt, arg0=OUn]
        -- evil (suc n) = tail (evil n)           [guard=OUn, arg0=OLt]
        -- Composition M1 * M2 = [[OUn, OUn], [OUn, OUn]] -> REJECTED!
        rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        rZero = RDataCon 0 0 []
        rSuc x = RDataCon 0 1 [x]
        streamRec = mkRec "Stream" s0 False True [] [ natTy, REl s0 (RRec 0 []) ]
        streamTy = REl s0 (RRec 0 [])
        evilDef = mkDef "evil" (REl s0 (rPi natTy streamTy))
          (RFunctionDef (RLam (RCase 0 (RVar 0)
            [ RBBranch 0 (RRecCon 0 [rZero, RApp (RDef 0) (rSuc rZero)])
            , RBBranch 1 (RProj 0 (RApp (RDef 0) (RVar 0)) 1)
            ] streamTy)))
    in expectRejectTier1 "negative T1: mixed induction/destruction counterexample evil rejected" $
         MkRawSignature [evilDef] [rawNat] [streamRec]

  , let -- Negative T1: destructor above coinductive constructor `evilUnbox = { unbox { evilUnbox } }` rejected!
        boxRec = mkRec "BoxS" s0 False True [] [ REl s0 (RRec 0 []) ]
        evilUnbox = mkDef "evilUnbox" (REl s0 (RRec 0 []))
          (RFunctionDef (RRecCon 0 [RProj 0 (RRecCon 0 [RDef 0]) 0]))
    in expectRejectTier1 "negative T1: destructor-above-coinductive-ctor evilUnbox rejected" $
         MkRawSignature [evilUnbox] [] [boxRec]

  , let -- Forged T2: badTail claiming guarded edge [[OLt]] despite TProj destroying guard!
        streamRec = mkRec "Stream" s0 False True [] [ rawBoolTy, REl s0 (RRec 0 []) ]
        badTailSig = MkRawSignature
          [ mkDef "badTail" (REl s0 (RRec 0 []))
              (RFunctionDef (RRecCon 0 [rawTrue, RProj 0 (RDef 0) 1]))
          ]
          [rawBoolData] [streamRec]
        forgedBadTailWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData] [streamRec]) fuel of
          Left err -> Fail "forged T2: badTail claiming guarded [[OLt]]" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature pr dTab _ cTab rTab _ _) ->
            let tyBadTail = W.MkWfFunDef Zero
                  (T.TyRec Zero T.TyNil)
                  (T.TyRecCon Zero
                    (T.TyCons (T.TyDataCon Zero Zero T.TyNil)
                      (T.TyCons (T.TyProj Zero (S.TDef Zero) (S.STyp S.TLZero) (Suc Zero) S.TSNil [(), ()] (T.TyDef Zero)) T.TyNil)))
                forgedEdge = TM.MkCallEdge 0 (Suc Zero) 0 [[TM.OLt]]
                forgedTerm = SC.MkWfTermination [forgedEdge]
                  (SC.WTTCons (TM.DCCFun Zero (TM.PLBody
                    (TM.TCRecCon Zero
                      (TM.TCSCons (TM.TCDataCon Zero Zero TM.TCSNil)
                        (TM.TCSCons (TM.TCProj Zero (Suc Zero) (TM.TCFunCall Zero TM.TCLNil)) TM.TCSNil)))))
                    SC.WTTNil)
            in expectRejectTier2 "forged T2: badTail claiming guarded [[OLt]]" badTailSig
                 (SC.MkWfFullSignature pr dTab (SC.WDRTCons P.WDRFun SC.WDRTNil) cTab rTab (SC.WDFTCons tyBadTail SC.WDFTNil) forgedTerm)
    in forgedBadTailWf

  -- 10. Certified Erasure to λ□ (`ETerm`) & Verified Evaluator tests (Iteration 11)
  , let -- Positive: polymorphic `id lzero Bool true` erases level + type args to `EBox`
        -- AND evaluates in `evalErasedDef` to `ECon 0 0 []` (`true`)!
        polyId = mkDef "id"
          (REl (RSInf 0) (rPi rawLevelTy
            (REl (RSTyp (RLSuc (RVar 0))) (rPi (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
              (REl (RSTyp (RVar 1)) (rPi (REl (RSTyp (RVar 1)) (RVar 0))
                (REl (RSTyp (RVar 2)) (RVar 1))))))))
          (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
        callId = mkDef "res" rawBoolTy
          (RFunctionDef (RApp (RApp (RApp (RDef 0) RLZero) (RData 0 [] [])) rawTrue))
        sig = MkRawSignature [polyId, callId] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "erasure: poly id lzero Bool true" ("T1 failed: " <> err)
         Right (scSig, wf) ->
           case verifyFullSignature sig wf of
             Left err -> Fail "erasure: poly id lzero Bool true" ("T2 failed: " <> err)
             Right () ->
               case SC.eraseSignature sig scSig fuel of
                 Left err -> Fail "erasure: poly id lzero Bool true" ("Erase T1 failed: " <> err)
                 Right etab ->
                   case verifyErasedSignature sig etab of
                     Left err -> Fail "erasure: poly id lzero Bool true" ("Erase T2 failed: " <> err)
                     Right () ->
                       case etab of
                         SC.EDTCons _ _ (SC.EDTCons (Just (E.EApp (E.EApp (E.EApp (E.EDef Zero) E.EBox) E.EBox) (E.ECon Zero Zero []))) _ SC.EDTNil) ->
                           case SC.evalErasedDef sig etab fuel (Suc Zero) of
                             Just (E.ECon Zero Zero []) -> Pass "erasure: poly id erases Level+Type to EBox and evals to true"
                             _ -> Fail "erasure: poly id eval" "unexpected eval result (expected true)"
                         _ -> Fail "erasure: poly id shape" "unexpected erased term shape (expected EBox args)"

  , let -- Positive: `Prop` proof (`Squash Bool`) completely erases to `EBox`!
        p0 = RSProp RLZero
        rawSquashData = mkData "Squash" p0
          [ REl s1 (RSort s0) ] []
          [ mkCon "squash" [ REl s0 (RVar 0) ] [] ]
        sqTrue = mkDef "sqTrue"
          (REl p0 (RData 1 [RData 0 [] []] []))
          (RFunctionDef (RDataCon 1 0 [rawTrue]))
        sig = MkRawSignature [sqTrue] [rawBoolData, rawSquashData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "erasure: Prop Squash erases to EBox" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "erasure: Prop Squash erases to EBox" ("Erase T1 failed: " <> err)
             Right etab ->
               case verifyErasedSignature sig etab of
                 Left err -> Fail "erasure: Prop Squash erases to EBox" ("Erase T2 failed: " <> err)
                 Right () ->
                   case etab of
                     SC.EDTCons (Just E.EBox) _ SC.EDTNil ->
                       Pass "erasure: Prop Squash proof completely erases to EBox (verified T1+T2)"
                     _ -> Fail "erasure: Prop Squash" "expected EBox for Squash Bool proof"

  , let -- Positive: `add 2 3` evaluates to `5` in certified `λ□` evaluator `evalErasedDef`!
        rawNat = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natTy = REl s0 (RData 0 [] [])
        rZ = RDataCon 0 0 []
        rS x = RDataCon 0 1 [x]
        addDef = mkDef "add" (REl s0 (rPi natTy (REl s0 (rPi natTy natTy))))
          (RFunctionDef (RLam (RLam (RCase 0 (RVar 1)
            [ RBBranch 0 (RVar 0)
            , RBBranch 1 (rS (RApp (RApp (RDef 0) (RVar 0)) (RVar 1)))
            ] natTy))))
        twoPlusThree = mkDef "twoPlusThree" natTy
          (RFunctionDef (RApp (RApp (RDef 0) (rS (rS rZ))) (rS (rS (rS rZ)))))
        sig = MkRawSignature [addDef, twoPlusThree] [rawNat] []
        toENat :: E.ETerm -> Maybe Int
        toENat (E.ECon Zero Zero [])       = Just 0
        toENat (E.ECon Zero (Suc Zero) [n]) = (+ 1) <$> toENat n
        toENat _                           = Nothing
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "erasure: evalErasedDef (add 2 3 == 5)" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "erasure: evalErasedDef (add 2 3 == 5)" ("Erase T1 failed: " <> err)
             Right etab ->
               case verifyErasedSignature sig etab of
                 Left err -> Fail "erasure: evalErasedDef (add 2 3 == 5)" ("Erase T2 failed: " <> err)
                 Right () ->
                   case SC.evalErasedDef sig etab fuel (Suc Zero) of
                     Just v | toENat v == Just 5 ->
                       Pass "erasure: certified λ□ evaluator computes add 2 3 == 5"
                     Just v  -> Fail "erasure: evalErasedDef (add 2 3 == 5)" ("unexpected value: " <> show (toENat v))
                     Nothing -> Fail "erasure: evalErasedDef (add 2 3 == 5)" "evalErasedDef returned Nothing"

  , let -- Forged T2 Erasure: attempt to erase relevant `true : Bool` to `EBox` via `ErBoxProp`!
        relSig = MkRawSignature
          [ mkDef "t" rawBoolTy (RFunctionDef rawTrue) ]
          [rawBoolData] []
        forgedEtab = SC.EDTCons (Just E.EBox) (ER.DEFun Zero (ER.ErBoxProp (T.TyDataCon Zero Zero T.TyNil))) SC.EDTNil
    in case verifyErasedSignature relSig forgedEtab of
         Left _   -> Pass "forged T2 erasure: ErBoxProp erasing Set Bool rejected"
         Right () -> Fail "forged T2 erasure: ErBoxProp erasing Set Bool rejected" "TIER 2 ACCEPTED FORGED ERASURE!"

  , let -- Forged T2 Erasure: attempt to erase relevant `true : Bool` to `EBox` via `ErBoxType`!
        relSig = MkRawSignature
          [ mkDef "t" rawBoolTy (RFunctionDef rawTrue) ]
          [rawBoolData] []
        forgedEtab = SC.EDTCons (Just E.EBox) (ER.DEFun Zero (ER.ErBoxType (T.TyDataCon Zero Zero T.TyNil))) SC.EDTNil
    in case verifyErasedSignature relSig forgedEtab of
         Left _   -> Pass "forged T2 erasure: ErBoxType erasing Bool value rejected"
         Right () -> Fail "forged T2 erasure: ErBoxType erasing Bool value rejected" "TIER 2 ACCEPTED FORGED ERASURE!"

  -- 11. Two-Level Type Theory (`SSet ℓ` / `SSetωₙ`) & Certified `λ□` Optimization tests (Iteration 12)
  , let -- Positive: `StrictBox (A : Set 0) : SSet 0` + `idˢ : (A : SSet 0) → A → A` (lives in `SSet 1`)
        ss0 = RSSSet RLZero
        ss1 = RSSSet (RLSuc RLZero)
        rawStrictBox = mkRec "StrictBox" ss0 True False
          [ REl s1 (RSort s0) ]
          [ REl s0 (RVar 0) ]
        idS = mkDef "idS"
          (REl ss1 (rPi (REl ss1 (RSort ss0)) (REl ss0 (rPi (REl ss0 (RVar 0)) (REl ss0 (RVar 1))))))
          (RFunctionDef (RLam (RLam (RVar 0))))
        useBox = mkDef "useBox" (REl ss0 (RRec 0 [RData 0 [] []]))
          (RFunctionDef (RApp (RApp (RDef 0) (RRec 0 [RData 0 [] []])) (RRecCon 0 [rawTrue])))
        sig = MkRawSignature [idS, useBox] [rawBoolData] [rawStrictBox]
    in expectPassBoth "positive: SSet StrictBox + idS (T1+T2)" sig

  , let -- Negative T1: `SSet 0` field inside a fibrant `Set 0` datatype MUST be rejected!
        ss0 = RSSSet RLZero
        ss1 = RSSSet (RLSuc RLZero)
        badBox = mkData "BadBox" s0 [ REl ss1 (RSort ss0) ] []
          [ mkCon "mkBad" [ REl ss0 (RVar 0) ] [] ]
        sig = MkRawSignature [] [badBox] []
    in expectRejectTier1 "negative T1: SSet field inside Set datatype rejected" sig

  , let -- Negative T1: `SSet 0` field inside a fibrant `Prop 0` datatype MUST be rejected!
        ss0 = RSSSet RLZero
        ss1 = RSSSet (RLSuc RLZero)
        p0  = RSProp RLZero
        badBoxP = mkData "BadBoxP" p0 [ REl ss1 (RSort ss0) ] []
          [ mkCon "mkBadP" [ REl ss0 (RVar 0) ] [] ]
        sig = MkRawSignature [] [badBoxP] []
    in expectRejectTier1 "negative T1: SSet field inside Prop datatype rejected" sig

  , let -- Negative T1: `SSet 0` field inside a fibrant `Set 0` record MUST be rejected!
        ss0 = RSSSet RLZero
        ss1 = RSSSet (RLSuc RLZero)
        badRec = mkRec "BadRec" s0 True False [ REl ss1 (RSort ss0) ]
          [ REl ss0 (RVar 0) ]
        sig = MkRawSignature [] [] [badRec]
    in expectRejectTier1 "negative T1: SSet field inside Set record rejected" sig

  , let -- Forged T2: attempt to smuggle `SSet 0 <= Set 0` via `SLeqTyp LLRefl`!
        ss0 = RSSSet RLZero
        ss1 = RSSSet (RLSuc RLZero)
        badRec = mkRec "BadRec" s0 True False [ REl ss1 (RSort ss0) ]
          [ REl ss0 (RVar 0) ]
        sig = MkRawSignature [] [] [badRec]
        pr  = MkPosRanks [] [0] []
        forgedRecWf = W.MkWfRecord Zero
          (W.WfTelExtend (T.TySSet T.TyLZero) W.WfTelEmpty)
          (W.WfSortTyp T.TyLZero)
          (W.WfTelBExtend (T.TyTVar Zero) (W.SLeqTyp C.LLRefl) W.WfTelBEmpty)
          (P.SPTelExtend (P.SPNoOcc (P.NoOccVar Zero)) P.SPTelEmpty)
        forgedWf = SC.MkWfFullSignature pr SC.WDTNil SC.WDRTNil SC.WACTNil
          (SC.WRTCons forgedRecWf SC.WRTNil) SC.WDFTNil (SC.MkWfTermination [] SC.WTTNil)
    in expectRejectTier2 "forged T2: SLeqTyp claiming SSet 0 <= Set 0 rejected" sig forgedWf

  , let -- Optimization `λ□`: `polyId lzero Bool true` strips BOTH dead `Level` & `Type` lambdas AND `EBox` args!
        polyId = mkDef "id"
          (REl (RSInf 0) (rPi rawLevelTy
            (REl (RSTyp (RLSuc (RVar 0))) (rPi (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
              (REl (RSTyp (RVar 1)) (rPi (REl (RSTyp (RVar 1)) (RVar 0))
                (REl (RSTyp (RVar 2)) (RVar 1))))))))
          (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
        callId = mkDef "res" rawBoolTy
          (RFunctionDef (RApp (RApp (RApp (RDef 0) RLZero) (RData 0 [] [])) rawTrue))
        sig = MkRawSignature [polyId, callId] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt λ□: polyId dead-box specialization" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt λ□: polyId dead-box specialization" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    [Just (E.ELam (E.EVar Zero)), Just (E.EApp (E.EDef Zero) (E.ECon Zero Zero []))] ->
                      case SC.evalOptErasedDef sig optDefs fuel (Suc Zero) of
                        Just (E.ECon Zero Zero []) ->
                          Pass "opt λ□: polyId strips dead Level+Type params/args & evals identically to true"
                        _ -> Fail "opt λ□: polyId eval" "evalOptErasedDef did not return true"
                    _ -> Fail "opt λ□: polyId shape" "expected 1-arg ELam id and 1-arg call (zero EBox)"

  , let -- Optimization `λ□`: partial application safety! `id` applied to 2 args `{ℓ} {A}` as HO fn argument!
        polyId = mkDef "id"
          (REl (RSInf 0) (rPi rawLevelTy
            (REl (RSTyp (RLSuc (RVar 0))) (rPi (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
              (REl (RSTyp (RVar 1)) (rPi (REl (RSTyp (RVar 1)) (RVar 0))
                (REl (RSTyp (RVar 2)) (RVar 1))))))))
          (RFunctionDef (RLam (RLam (RLam (RVar 0)))))
        applyBool = mkDef "applyB"
          (REl s0 (rPi (REl s0 (rPi rawBoolTy rawBoolTy)) (REl s0 (rPi rawBoolTy rawBoolTy))))
          (RFunctionDef (RLam (RLam (RApp (RVar 1) (RVar 0)))))
        callHO = mkDef "resHO" rawBoolTy
          (RFunctionDef (RApp (RApp (RDef 1) (RApp (RApp (RDef 0) RLZero) (RData 0 [] []))) rawTrue))
        sig = MkRawSignature [polyId, applyBool, callHO] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt λ□: partial HO application safety" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt λ□: partial HO application safety" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case SC.evalOptErasedDef sig optDefs fuel (Suc (Suc Zero)) of
                    Just (E.ECon Zero Zero []) ->
                      Pass "opt λ□: partial HO application (apply (id lzero Bool) true) specializes safely & evals to true"
                    _ -> Fail "opt λ□: partial HO application safety" "evalOptErasedDef failed"

  , let -- Optimization `λ□`: local dead-let elimination (`let _ = (true : Bool) in false` -> `false`)
        deadLet = mkDef "deadLet" rawBoolTy
          (RFunctionDef (RLet (RAnn rawTrue rawBoolTy) rawFalse))
        sig = MkRawSignature [deadLet] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt λ□: dead-let elimination" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt λ□: dead-let elimination" ("Erase failed: " <> err)
             Right etab ->
               case SC.optimizeErasedSignature sig scSig fuel etab of
                 [ Just (E.ECon Zero (Suc Zero) []) ] ->
                   Pass "opt λ□: dead let binding eliminated cleanly to false"
                 _ -> Fail "opt λ□: dead-let elimination" "expected ECon 0 1 []"

  -- 12. Rank-Closed Function Positivity (`defRanks` / `NoOccDefRank` / `WfDefRanks`) tests (Iteration 13)
  , let -- Positive: recursive type family `interp : Ty → Set` (large elimination) inside `Val` datatype!
        -- Without `defRanks` / `checkNoOccFast`, this caused exponential 2^fuel unfolding blowup!
        rawTy = mkData "Ty" s0 [] []
          [ mkCon "tBool" [] []
          , mkCon "tArr"  [REl s0 (RData 1 [] []), REl s0 (RData 1 [] [])] []
          ]
        tyT = REl s0 (RData 1 [] [])
        interpDef = mkDef "interp" (REl s1 (rPi tyT (REl s1 (RSort s0))))
          (RFunctionDef (RLam (RCase 1 (RVar 0)
            [ RBBranch 0 (RData 0 [] [])
            , RBBranch 1 (rPi (REl s0 (RApp (RDef 0) (RVar 1))) (REl s0 (RApp (RDef 0) (RVar 1))))
            ] (REl s1 (RSort s0)))))
        rawVal = mkData "Val" s0 [] [tyT]
          [ mkCon "mkVal" [tyT, REl s0 (RApp (RDef 0) (RVar 0))] [RVar 1] ]
        sig = MkRawSignature [interpDef] [rawBoolData, rawTy, rawVal] []
    in expectPassBoth "positive: recursive type family interp inside Val via defRanks (T1+T2)" sig

  , let -- Negative T1: alias `badAlias = Bad → Bool` used in `Bad` MUST still be rejected!
        badAlias = mkDef "badAlias" (REl s1 (RSort s0))
          (RFunctionDef (rPi (REl s0 (RData 1 [] [])) rawBoolTy))
        badData = mkData "Bad" s0 [] []
          [ mkCon "mkBad" [REl s0 (RDef 0)] [] ]
        sig = MkRawSignature [badAlias] [rawBoolData, badData] []
    in expectRejectTier1 "negative T1: alias badAlias = Bad -> Bool still rejected with defRanks" sig

  , let -- Forged T2: forge `defRank badAlias = 0 < 1 = dataRank Bad` to smuggle `NoOccDefRank`!
        -- Tier 2 `verifyWfDefRanks` MUST catch that `badAlias`'s body mentions `Bad` (rank 1 > 0)!
        badAlias = mkDef "badAlias" (REl s1 (RSort s0))
          (RFunctionDef (rPi (REl s0 (RData 1 [] [])) rawBoolTy))
        badData = mkData "Bad" s0 [] []
          [ mkCon "mkBad" [REl s0 (RDef 0)] [] ]
        sig = MkRawSignature [badAlias] [rawBoolData, badData] []
        forgedDefRankWf = case SC.checkRawSignature (MkRawSignature [] [rawBoolData] []) fuel of
          Left err -> Fail "forged T2: NoOccDefRank hiding alias-mediated negative cycle" ("setup failed: " <> err)
          Right (_, SC.MkWfFullSignature _ (SC.WDTCons d0 SC.WDTNil) _ (SC.WACTCons c0 SC.WACTNil) _ _ _) ->
            let wfBad = W.MkWfDatatype (Suc Zero) W.WfTelEmpty (W.WfSortTyp T.TyLZero) W.WfTelEmpty
                conBad = W.MkWfDataConstructor (Suc Zero) Zero
                  (W.WfTelBExtend (T.TyDef Zero) (W.SLeqTyp C.LLRefl) W.WfTelBEmpty)
                  (P.SPTelExtend (P.SPNoOcc (P.NoOccDefRank Zero)) P.SPTelEmpty)
                  T.TyNil
                defAlias = W.MkWfFunDef Zero (T.TyType T.TyLZero)
                  (T.TyPi T.TyLZero T.TyLZero (T.TyData (Suc Zero) T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLBody
                  (TM.TCPi (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData (Suc Zero) TM.TCSNil TM.TCSNil))
                           (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData Zero TM.TCSNil TM.TCSNil))))) SC.WTTNil)
            in expectRejectTier2 "forged T2: NoOccDefRank hiding alias-mediated negative cycle" sig
                 (SC.MkWfFullSignature
                   (MkPosRanks [0, 1] [] [0])
                   (SC.WDTCons d0 (SC.WDTCons wfBad SC.WDTNil))
                   (SC.WDRTCons P.WDRFun SC.WDRTNil)
                   (SC.WACTCons c0 (SC.WACTCons (SC.WCTCons conBad SC.WCTNil) SC.WACTNil))
                   SC.WRTNil
                   (SC.WDFTCons defAlias SC.WDFTNil)
                   okTerm)
          Right _ -> Fail "forged T2: NoOccDefRank hiding alias-mediated negative cycle" "unexpected table shape"
    in forgedDefRankWf

  -- 13. Forced/lazy constructor splits (`TyBBranchRed` / `TyBAbsurdRed`) & `TCSpine` termination tests (Iteration 13)
  , let -- Positive: forced split on a reduced constructor (`Case Nat (suc zero : Nat) { zero => absurd | suc n => n }`)
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natT = REl s0 (RData 0 [] [])
        forcedFn = mkDef "forcedPred1" natT
          (RFunctionDef (RCase 0 (RAnn (RDataCon 0 1 [RDataCon 0 0 []]) natT)
            [ RBAbsurd 0
            , RBBranch 1 (RVar 0)
            ] natT))
        sig = MkRawSignature [forcedFn] [rawNatData] []
    in expectPassBoth "positive: forced/lazy split via TyBBranchRed + TyBAbsurdRed (T1+T2)" sig

  , let -- Forged T2: `TyBAbsurdRed` claiming `suc zero` mismatches constructor `suc` (same ctor!)
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natT = REl s0 (RData 0 [] [])
        badForced = mkDef "badForced" natT
          (RFunctionDef (RCase 0 (RAnn (RDataCon 0 1 [RDataCon 0 0 []]) natT)
            [ RBAbsurd 0
            , RBAbsurd 1
            ] natT))
        sig = MkRawSignature [badForced] [rawNatData] []
        okNat = MkRawSignature [] [rawNatData] []
    in case SC.checkRawSignature okNat fuel of
         Left err -> Fail "forged T2: TyBAbsurdRed on matching ctor" ("setup failed: " <> err)
         Right (_, SC.MkWfFullSignature _ wDatas _ wCons _ _ _) ->
           let natS = S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil)
               forgedDef = W.MkWfFunDef Zero (T.TyData Zero T.TyNil T.TyNil)
                 (T.TyCase Zero S.BsNil natS (T.TyData Zero T.TyNil T.TyNil)
                   (T.TyBsCons (T.TyBAbsurdRed Zero (Suc Zero))
                     (T.TyBsCons (T.TyBAbsurdRed (Suc Zero) (Suc Zero)) T.TyBsNil))
                   (T.TyAnn T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyDataCon Zero (Suc Zero) (T.TyCons (T.TyDataCon Zero Zero T.TyNil) T.TyNil))))
               okTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLBody
                 (TM.TCCaseTerm Zero []
                   (TM.TCAnn (TM.TCDataCon Zero (Suc Zero) (TM.TCSCons (TM.TCDataCon Zero Zero TM.TCSNil) TM.TCSNil))
                     (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData Zero TM.TCSNil TM.TCSNil)))
                   (TM.TCType (TM.SCSortTyp TM.TCLZero) (TM.TCData Zero TM.TCSNil TM.TCSNil))
                   (TM.TCBsCons (TM.TCBAbsurd Zero [])
                     (TM.TCBsCons (TM.TCBAbsurd (Suc Zero) [()]) TM.TCBsNil))))) SC.WTTNil)
           in expectRejectTier2 "forged T2: TyBAbsurdRed claiming suc zero /= suc rejected" sig
                (SC.MkWfFullSignature (MkPosRanks [0] [] [0]) wDatas (SC.WDRTCons P.WDRFun SC.WDRTNil)
                  wCons SC.WRTNil (SC.WDFTCons forgedDef SC.WDFTNil) okTerm)

  , let -- Positive: dependent-motive `TCSpine` termination:
        -- `f b zero = zero; f b (suc m) = (Case Bool b { true => λ x. f b x | false => λ x. zero }) m`
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 1 [] [])] []
          ]
        natT = REl s0 (RData 1 [] [])
        fTy = REl s0 (rPi rawBoolTy (REl s0 (rPi natT natT)))
        fBody = RLam (RLam (RCase 1 (RVar 0)
          [ RBBranch 0 (RDataCon 1 0 [])
          , RBBranch 1 (RApp
              (RCase 0 (RVar 2)
                [ RBBranch 0 (RLam (RApp (RApp (RDef 0) (RVar 3)) (RVar 0)))
                , RBBranch 1 (RLam (RDataCon 1 0 []))
                ] (REl s0 (rPi natT natT)))
              (RVar 0))
          ] natT))
        sig = MkRawSignature [mkDef "spineRec" fTy (RFunctionDef fBody)] [rawBoolData, rawNatData] []
    in expectPassBoth "positive: TCSpine preserves size decrease across generalized TCase+Lam (T1+T2)" sig

  , let -- Negative T1: non-terminating `TCSpine` passing `n` (not `m < n`) MUST still be rejected!
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 1 [] [])] []
          ]
        natT = REl s0 (RData 1 [] [])
        fTy = REl s0 (rPi rawBoolTy (REl s0 (rPi natT natT)))
        fBody = RLam (RLam (RCase 1 (RVar 0)
          [ RBBranch 0 (RDataCon 1 0 [])
          , RBBranch 1 (RApp
              (RCase 0 (RVar 2)
                [ RBBranch 0 (RLam (RApp (RApp (RDef 0) (RVar 3)) (RVar 0)))
                , RBBranch 1 (RLam (RDataCon 1 0 []))
                ] (REl s0 (rPi natT natT)))
              (RVar 1))
          ] natT))
        sig = MkRawSignature [mkDef "spineBad" fTy (RFunctionDef fBody)] [rawBoolData, rawNatData] []
    in expectRejectTier1 "negative T1: non-terminating TCSpine passing non-decreasing n rejected" sig

  , let -- Forged T2: `TCSpine` with `SCSDone` on non-empty `argRows` rejected by Tier 2!
        rawNatData = mkData "Nat" s0 [] []
          [ mkCon "zero" [] []
          , mkCon "suc"  [REl s0 (RData 0 [] [])] []
          ]
        natT = REl s0 (RData 0 [] [])
        fTy = REl s0 (rPi natT natT)
        fBody = RLam (RApp (RAnn (RLam (RApp (RDef 0) (RVar 0))) fTy) (RVar 0))
        sig = MkRawSignature [mkDef "forgedSpine" fTy (RFunctionDef fBody)] [rawNatData] []
        okNat = MkRawSignature [] [rawNatData] []
    in case SC.checkRawSignature okNat fuel of
         Left err -> Fail "forged T2: TCSpine SCSDone on non-empty argRows" ("setup failed: " <> err)
         Right (_, SC.MkWfFullSignature _ wDatas _ wCons _ _ _) ->
           let natS = S.El (S.STyp S.TLZero) (S.TData Zero S.TSNil S.TSNil)
               forgedDef = W.MkWfFunDef Zero (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                 (T.TyLam (T.TyApp natS (T.TyAnn T.TyLZero (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil)) (T.TyLam (T.TyApp natS (T.TyDef Zero) (T.TyTVar Zero)))) (T.TyTVar Zero)))
               -- Forge empty call graph + SCSDone on non-empty argRows `[unitRow 0 1]`!
               forgedTerm = SC.MkWfTermination [] (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody
                 (TM.TCSpine (TM.TCLCons (TM.TCVar Zero) TM.TCLNil)
                   (TM.SCSDone (TM.TCLam (TM.TCFunCall Zero (TM.TCLCons (TM.TCVar Zero) TM.TCLNil)))))))) SC.WTTNil)
           in expectRejectTier2 "forged T2: TCSpine SCSDone on non-empty argRows rejected" sig
                (SC.MkWfFullSignature (MkPosRanks [0] [] [0]) wDatas (SC.WDRTCons P.WDRFun SC.WDRTNil)
                  wCons SC.WRTNil (SC.WDFTCons forgedDef SC.WDFTNil) forgedTerm)

  -- 14. Agda `@0` Runtime Quantity Erasure (`QTT` / `--erasure`) tests (Iteration 14)
  , let -- Positive end-to-end `@0` QTT:
        --   ghost : @0 Bool = true
        --   const0 : Bool → @0 Bool → Bool = λ x y → x
        --   Wrap0 = mkWrap0 (@0 g : Bool) (v : Bool)
        --   Unit0 = tt0 (@0 b : Bool)
        --   Pair0 = { val : Bool ; @0 wit : Bool }
        --   unWrap0 : Wrap0 → Bool
        --   forcedUnit0 : @0 Unit0 → Bool → Bool (eliminates forced single-branch @0 case!)
        --   res0 : Bool = const0 (forcedUnit0 (tt0 ghost) (unWrap0 (mkWrap0 ghost (Pair0.val (Pair0 true ghost))))) ghost
        -- Verified through T1 + T2 + Erasure T1 + Erasure T2 + Opt λ□ + evalOptErasedDef == true!
        wrap0Data = MkRawDataEntry "Wrap0" s0 [] []
          [ MkRawConEntry "mkWrap0" [(Q0, rawBoolTy), (QOmega, rawBoolTy)] [] ]
        unit0Data = MkRawDataEntry "Unit0" s0 [] []
          [ MkRawConEntry "tt0" [(Q0, rawBoolTy)] [] ]
        pair0Rec  = MkRawRecEntry "Pair0" s0 True False []
          [(QOmega, rawBoolTy), (Q0, rawBoolTy)]
        wrap0Ty   = REl s0 (RData 1 [] [])
        unit0Ty   = REl s0 (RData 2 [] [])
        ghostDef  = MkRawDefEntry "ghost" Q0 rawBoolTy (RFunctionDef rawTrue)
        const0Def = MkRawDefEntry "const0" QOmega
          (REl s0 (RPi QOmega rawBoolTy (REl s0 (RPi Q0 rawBoolTy rawBoolTy))))
          (RFunctionDef (RLam (RLam (RVar 1))))
        unWrap0Def = MkRawDefEntry "unWrap0" QOmega
          (REl s0 (RPi QOmega wrap0Ty rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 0)] rawBoolTy)))
        forcedUnit0Def = MkRawDefEntry "forcedUnit0" QOmega
          (REl s0 (RPi Q0 unit0Ty (REl s0 (RPi QOmega rawBoolTy rawBoolTy))))
          (RFunctionDef (RLam (RLam (RCase 2 (RVar 1) [RBBranch 0 (RVar 1)] rawBoolTy))))
        res0Def = MkRawDefEntry "res0" QOmega rawBoolTy
          (RFunctionDef
            (RApp
              (RApp (RDef 1)
                (RApp
                  (RApp (RDef 3) (RDataCon 2 0 [RDef 0]))
                  (RApp (RDef 2) (RDataCon 1 0 [RDef 0, RProj 0 (RAnn (RRecCon 0 [rawTrue, RDef 0]) (REl s0 (RRec 0 []))) 0]))))
              (RDef 0)))
        sig = MkRawSignature
          [ghostDef, const0Def, unWrap0Def, forcedUnit0Def, res0Def]
          [rawBoolData, wrap0Data, unit0Data]
          [pair0Rec]
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "positive @0 QTT: end-to-end const0/Wrap0/Pair0/ErCaseForced" ("T1 failed: " <> err)
         Right (scSig, wf) ->
           case verifyFullSignature sig wf of
             Left err -> Fail "positive @0 QTT: end-to-end const0/Wrap0/Pair0/ErCaseForced" ("T2 failed: " <> err)
             Right () ->
               case SC.eraseSignature sig scSig fuel of
                 Left err -> Fail "positive @0 QTT: end-to-end const0/Wrap0/Pair0/ErCaseForced" ("Erase T1 failed: " <> err)
                 Right etab ->
                   case verifyErasedSignature sig etab of
                     Left err -> Fail "positive @0 QTT: end-to-end const0/Wrap0/Pair0/ErCaseForced" ("Erase T2 failed: " <> err)
                     Right () ->
                       let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
                       in case optDefs of
                            (Just E.EBox : Just (E.ELam (E.EVar Zero)) : _ : Just (E.ELam (E.EVar Zero)) : _) ->
                              case SC.evalOptErasedDef sig optDefs fuel (Suc (Suc (Suc (Suc Zero)))) of
                                Just (E.ECon Zero Zero []) ->
                                  Pass "positive @0 QTT: ghost=□, const0/forcedUnit0 stripped to 1-arg λ, T1+T2+Opt eval == true"
                                _ -> Fail "positive @0 QTT: evalOptErasedDef" "expected ECon 0 0 [] (true)"
                            _ -> Fail "positive @0 QTT: optDefs shape" "expected ghost=EBox and 1-arg optimized const0/forcedUnit0"

  , let -- Negative T1 erasure: returning `@0` variable (`λ (@0 x : Bool). x`) rejected!
        leak0 = MkRawDefEntry "leak0" QOmega
          (REl s0 (RPi Q0 rawBoolTy rawBoolTy))
          (RFunctionDef (RLam (RVar 0)))
        sig = MkRawSignature [leak0] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "negative T1 @0: returning @0 variable" ("unexpected T1 failure: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left _  -> Pass "negative T1 @0: returning @0 variable rejected by erasure"
             Right _ -> Fail "negative T1 @0: returning @0 variable" "ERASURE ACCEPTED @0 VARIABLE LEAK!"

  , let -- Negative T1 erasure: splitting on `@0 Bool` (2 non-absurd branches) rejected!
        split0 = MkRawDefEntry "split0" QOmega
          (REl s0 (RPi Q0 rawBoolTy rawBoolTy))
          (RFunctionDef (RLam (RCase 0 (RVar 0) [RBBranch 0 rawFalse, RBBranch 1 rawTrue] rawBoolTy)))
        sig = MkRawSignature [split0] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "negative T1 @0: case-splitting @0 Bool" ("unexpected T1 failure: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left _  -> Pass "negative T1 @0: case-splitting @0 Bool rejected by erasure"
             Right _ -> Fail "negative T1 @0: case-splitting @0 Bool" "ERASURE ACCEPTED @0 BOOL SPLIT!"

  , let -- Negative T1 erasure: calling top-level `@0` definition in runtime (`QOmega`) def rejected!
        ghostDef = MkRawDefEntry "ghost" Q0 rawBoolTy (RFunctionDef rawTrue)
        badCall  = MkRawDefEntry "badCall" QOmega rawBoolTy (RFunctionDef (RDef 0))
        sig = MkRawSignature [ghostDef, badCall] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "negative T1 @0: calling @0 def at runtime" ("unexpected T1 failure: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left _  -> Pass "negative T1 @0: calling top-level @0 def at runtime rejected"
             Right _ -> Fail "negative T1 @0: calling @0 def at runtime" "ERASURE ACCEPTED @0 DEF CALL!"

  , let -- Negative T1 erasure: projecting `@0` record field at runtime rejected!
        pair0Rec = MkRawRecEntry "Pair0" s0 True False [] [(QOmega, rawBoolTy), (Q0, rawBoolTy)]
        badProj  = MkRawDefEntry "badProj" QOmega
          (REl s0 (RPi QOmega (REl s0 (RRec 0 [])) rawBoolTy))
          (RFunctionDef (RLam (RProj 0 (RVar 0) 1)))
        sig = MkRawSignature [badProj] [rawBoolData] [pair0Rec]
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "negative T1 @0: projecting @0 record field" ("unexpected T1 failure: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left _  -> Pass "negative T1 @0: projecting @0 record field rejected"
             Right _ -> Fail "negative T1 @0: projecting @0 record field" "ERASURE ACCEPTED @0 PROJECTION!"

  , let -- Negative T1 erasure: unpacking `@0` constructor field and returning it at runtime rejected!
        wrap0Data = MkRawDataEntry "Wrap0" s0 [] []
          [ MkRawConEntry "mkWrap0" [(Q0, rawBoolTy), (QOmega, rawBoolTy)] [] ]
        badUnpack = MkRawDefEntry "badUnpack" QOmega
          (REl s0 (RPi QOmega (REl s0 (RData 1 [] [])) rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 1)] rawBoolTy)))
        sig = MkRawSignature [badUnpack] [rawBoolData, wrap0Data] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "negative T1 @0: unpacking @0 ctor field" ("unexpected T1 failure: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left _  -> Pass "negative T1 @0: unpacking @0 constructor field at runtime rejected"
             Right _ -> Fail "negative T1 @0: unpacking @0 ctor field" "ERASURE ACCEPTED @0 CTOR FIELD LEAK!"

  , let -- Negative T1 conversion: `CTPi` rejects converting `Bool → Bool` with `@0 Bool → Bool`!
        idB  = MkRawDefEntry "idB" QOmega (REl s0 (RPi QOmega rawBoolTy rawBoolTy)) (RFunctionDef (RLam (RVar 0)))
        badQ = MkRawDefEntry "badQ" QOmega (REl s0 (RPi Q0 rawBoolTy rawBoolTy)) (RFunctionDef (RDef 0))
        sig  = MkRawSignature [idB, badQ] [rawBoolData] []
    in expectRejectTier1 "negative T1 @0: CTPi rejects converting QOmega Pi to Q0 Pi" sig

  , let -- Forged T2 conversion: forging `CTPi CRefl CRefl` equating `RPi QOmega` and `RPi Q0` rejected!
        idB  = MkRawDefEntry "idB" QOmega (REl s0 (RPi QOmega rawBoolTy rawBoolTy)) (RFunctionDef (RLam (RVar 0)))
        badQ = MkRawDefEntry "badQ" QOmega (REl s0 (RPi Q0 rawBoolTy rawBoolTy)) (RFunctionDef (RDef 0))
        sig  = MkRawSignature [idB, badQ] [rawBoolData] []
    in case SC.checkRawSignature (MkRawSignature [idB] [rawBoolData] []) fuel of
         Left err -> Fail "forged T2 @0: CTPi equating QOmega and Q0" ("setup failed: " <> err)
         Right (_, SC.MkWfFullSignature _ wDatas _ wCons _ (SC.WDFTCons wfIdB SC.WDFTNil) _) ->
           let forgedBadQ = W.MkWfFunDef (Suc Zero)
                 (T.TyPi T.TyLZero T.TyLZero (T.TyData Zero T.TyNil T.TyNil) (T.TyData Zero T.TyNil T.TyNil))
                 (T.TyConv (T.TyDef Zero)
                   (C.CType C.CSortRefl
                     (C.CTPi (C.CType C.CSortRefl (C.CTData Zero C.CSNil C.CSNil))
                             (C.CType C.CSortRefl (C.CTData Zero C.CSNil C.CSNil)))))
               okTerm = SC.MkWfTermination []
                 (SC.WTTCons (TM.DCCFun Zero (TM.PLLam (TM.PLBody (TM.TCVar Zero))))
                   (SC.WTTCons (TM.DCCFun (Suc Zero) (TM.PLBody (TM.TCFunCall Zero TM.TCLNil))) SC.WTTNil))
           in expectRejectTier2 "forged T2 @0: CTPi equating QOmega and Q0 rejected" sig
                (SC.MkWfFullSignature (MkPosRanks [0] [] [0, 0]) wDatas
                  (SC.WDRTCons P.WDRFun (SC.WDRTCons P.WDRFun SC.WDRTNil))
                  wCons SC.WRTNil (SC.WDFTCons wfIdB (SC.WDFTCons forgedBadQ SC.WDFTNil)) okTerm)
         Right _ -> Fail "forged T2 @0: CTPi equating QOmega and Q0" "unexpected table shape"

  , let -- Forged T2 erasure: forging `ErLam QOmega (ErVar Zero)` for `leak0 : @0 Bool → Bool = λ x. x` rejected!
        leak0 = MkRawDefEntry "leak0" QOmega
          (REl s0 (RPi Q0 rawBoolTy rawBoolTy))
          (RFunctionDef (RLam (RVar 0)))
        sig = MkRawSignature [leak0] [rawBoolData] []
        forgedEtab = SC.EDTCons (Just (E.ELam (E.EVar Zero)))
          (ER.DEFun Zero (ER.ErLam QOmega (ER.ErVar Zero))) SC.EDTNil
    in case verifyErasedSignature sig forgedEtab of
         Left _   -> Pass "forged T2 @0 erasure: ErLam QOmega on @0 Pi rejected"
         Right () -> Fail "forged T2 @0 erasure: ErLam QOmega on @0 Pi" "TIER 2 ACCEPTED FORGED ErLam!"

  , let -- Forged T2 erasure: forging `ErApp0` on a `QOmega` function (`not true` -> `not □`) rejected!
        notTrueDef = MkRawDefEntry "notTrue" QOmega rawBoolTy (RFunctionDef (RApp (RDef 0) rawTrue))
        sig = MkRawSignature [rawNotValid, notTrueDef] [rawBoolData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "forged T2 @0 erasure: ErApp0 on QOmega fn" ("setup failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "forged T2 @0 erasure: ErApp0 on QOmega fn" ("erase setup failed: " <> err)
             Right (SC.EDTCons mNot dNot _) ->
               let forgedEtab = SC.EDTCons mNot dNot
                     (SC.EDTCons (Just (E.EApp (E.EDef Zero) E.EBox))
                       (ER.DEFun (Suc Zero) (ER.ErApp0 (T.TyDef Zero) (ER.ErDef Zero)))
                       SC.EDTNil)
               in case verifyErasedSignature sig forgedEtab of
                    Left _   -> Pass "forged T2 @0 erasure: ErApp0 on QOmega function rejected"
                    Right () -> Fail "forged T2 @0 erasure: ErApp0 on QOmega fn" "TIER 2 ACCEPTED FORGED ErApp0!"
             Right _ -> Fail "forged T2 @0 erasure: ErApp0 on QOmega fn" "unexpected etab shape"

  , let -- Forged T2 erasure: forging `ErProj` on an `@0` record field rejected!
        pair0Rec = MkRawRecEntry "Pair0" s0 True False [] [(QOmega, rawBoolTy), (Q0, rawBoolTy)]
        badProj  = MkRawDefEntry "badProj" QOmega
          (REl s0 (RPi QOmega (REl s0 (RRec 0 [])) rawBoolTy))
          (RFunctionDef (RLam (RProj 0 (RVar 0) 1)))
        sig = MkRawSignature [badProj] [rawBoolData] [pair0Rec]
        forgedEtab = SC.EDTCons (Just (E.ELam (E.EProj Zero (E.EVar Zero) (Suc Zero))))
          (ER.DEFun Zero (ER.ErLam QOmega (ER.ErProj Zero (Suc Zero) (ER.ErVar Zero)))) SC.EDTNil
    in case verifyErasedSignature sig forgedEtab of
         Left _   -> Pass "forged T2 @0 erasure: ErProj on @0 record field rejected"
         Right () -> Fail "forged T2 @0 erasure: ErProj on @0 record field" "TIER 2 ACCEPTED FORGED ErProj!"

  -- 15. Pass 3: Scope-Safe Constructor & Record Field Arity Stripping tests (Iteration 15)
  , let -- Constructor `@0` field stripping: `mkWrap0 (@0 g : Bool) (v : Bool)` strips to 1 field & 1-binder `EBBranch`!
        wrap0Data = MkRawDataEntry "Wrap0" s0 [] []
          [ MkRawConEntry "mkWrap0" [(Q0, rawBoolTy), (QOmega, rawBoolTy)] [] ]
        wrap0Ty = REl s0 (RData 1 [] [])
        unWrap0 = MkRawDefEntry "unWrap0" QOmega (REl s0 (RPi QOmega wrap0Ty rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 0)] rawBoolTy)))
        resDef  = MkRawDefEntry "res" QOmega rawBoolTy
          (RFunctionDef (RApp (RDef 0) (RDataCon 1 0 [rawFalse, rawTrue])))
        sig = MkRawSignature [unWrap0, resDef] [rawBoolData, wrap0Data] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt Pass 3: ctor @0 field stripping" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt Pass 3: ctor @0 field stripping" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    [ Just (E.ELam (E.ECase _ (E.EVar Zero) (E.EBsCons (E.EBBranch Zero [()] (E.EVar Zero)) E.EBsNil)))
                      , Just (E.EApp (E.EDef Zero) (E.ECon (Suc Zero) Zero [E.ECon Zero Zero []]))
                      ] ->
                      case SC.evalOptErasedDef sig optDefs fuel (Suc Zero) of
                        Just (E.ECon Zero Zero []) ->
                          Pass "opt Pass 3: ctor @0 field stripped (2->1 arg, 2->1 EBBranch binder) & evals to true"
                        _ -> Fail "opt Pass 3: ctor @0 eval" "expected true"
                    _ -> Fail "opt Pass 3: ctor @0 shape" ("unexpected optDefs shape: " <> show optDefs)

  , let -- Record `@0` field stripping + `EProj` index remapping (`{ @0 tag : Bool ; val : Bool }` -> `EProj 1` becomes `EProj 0`!)
        tag0Rec = MkRawRecEntry "Tag0" s0 True False [] [(Q0, rawBoolTy), (QOmega, rawBoolTy)]
        tag0Ty  = REl s0 (RRec 0 [])
        getVal  = MkRawDefEntry "getVal" QOmega (REl s0 (RPi QOmega tag0Ty rawBoolTy))
          (RFunctionDef (RLam (RProj 0 (RVar 0) 1)))
        resDef  = MkRawDefEntry "res" QOmega rawBoolTy
          (RFunctionDef (RApp (RDef 0) (RRecCon 0 [rawFalse, rawTrue])))
        sig = MkRawSignature [getVal, resDef] [rawBoolData] [tag0Rec]
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt Pass 3: record @0 field stripping + EProj remap" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt Pass 3: record @0 field stripping + EProj remap" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    [ Just (E.ELam (E.EProj Zero (E.EVar Zero) Zero))
                      , Just (E.EApp (E.EDef Zero) (E.ERecCon Zero [E.ECon Zero Zero []]))
                      ] ->
                      case SC.evalOptErasedDef sig optDefs fuel (Suc Zero) of
                        Just (E.ECon Zero Zero []) ->
                          Pass "opt Pass 3: record leading @0 field stripped & EProj 1 remapped to EProj 0"
                        _ -> Fail "opt Pass 3: record @0 eval" "expected true"
                    _ -> Fail "opt Pass 3: record @0 shape" ("unexpected optDefs shape: " <> show optDefs)

  , let -- `Prop` record field stripping (`{ wit : Squash Bool ; val : Bool }` -> 1 field, `EProj 1` -> `EProj 0`!)
        p0 = RSProp RLZero
        rawSquash = MkRawDataEntry "Squash" p0 [(QOmega, REl s1 (RSort s0))] []
          [ MkRawConEntry "squash" [(QOmega, REl s0 (RVar 0))] [] ]
        subPRec = MkRawRecEntry "SubP" s0 True False []
          [ (QOmega, REl p0 (RData 1 [RData 0 [] []] []))
          , (QOmega, rawBoolTy)
          ]
        subPTy = REl s0 (RRec 0 [])
        getP   = MkRawDefEntry "getP" QOmega (REl s0 (RPi QOmega subPTy rawBoolTy))
          (RFunctionDef (RLam (RProj 0 (RVar 0) 1)))
        resDef = MkRawDefEntry "resP" QOmega rawBoolTy
          (RFunctionDef (RApp (RDef 0) (RRecCon 0 [RDataCon 1 0 [rawFalse], rawTrue])))
        sig = MkRawSignature [getP, resDef] [rawBoolData, rawSquash] [subPRec]
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt Pass 3: Prop record field stripping" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt Pass 3: Prop record field stripping" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    [ Just (E.ELam (E.EProj Zero (E.EVar Zero) Zero))
                      , Just (E.EApp (E.EDef Zero) (E.ERecCon Zero [E.ECon Zero Zero []]))
                      ] ->
                      case SC.evalOptErasedDef sig optDefs fuel (Suc Zero) of
                        Just (E.ECon Zero Zero []) ->
                          Pass "opt Pass 3: Prop record field stripped (2->1) & EProj 1 remapped to EProj 0"
                        _ -> Fail "opt Pass 3: Prop record eval" "expected true"
                    _ -> Fail "opt Pass 3: Prop record shape" ("unexpected optDefs shape: " <> show optDefs)

  , let -- `Type` (`Set 0`) record field stripping (`Dyn = { A : Set 0 ; val : A }` -> 1 field, `EProj 1` -> `EProj 0`!)
        dynRec = MkRawRecEntry "Dyn" s1 True False []
          [ (QOmega, REl s1 (RSort s0))
          , (QOmega, REl s0 (RVar 0))
          ]
        dynTy = REl s1 (RRec 0 [])
        -- Pack Bool + true in Dyn, then project field 1 (`val`) directly via dependent witness:
        -- Actually project `Dyn` via `MkDyn Bool true` and return `Bool` using `mkDynBool`:
        mkDynBool = MkRawDefEntry "mkDynBool" QOmega dynTy
          (RFunctionDef (RRecCon 0 [RData 0 [] [], rawTrue]))
        getBool = MkRawDefEntry "getBool" QOmega rawBoolTy
          (RFunctionDef (RProj 0 (RDef 0) 1))
        sig = MkRawSignature [mkDynBool, getBool] [rawBoolData] [dynRec]
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt Pass 3: Type (Set 0) record field stripping" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt Pass 3: Type (Set 0) record field stripping" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    [ Just (E.ERecCon Zero [E.ECon Zero Zero []])
                      , Just (E.EProj Zero (E.EDef Zero) Zero)
                      ] ->
                      case SC.evalOptErasedDef sig optDefs fuel (Suc Zero) of
                        Just (E.ECon Zero Zero []) ->
                          Pass "opt Pass 3: Type (Set 0) record field stripped (2->1) & EProj 1 remapped to EProj 0"
                        _ -> Fail "opt Pass 3: Type record eval" "expected true"
                    _ -> Fail "opt Pass 3: Type record shape" ("unexpected optDefs shape: " <> show optDefs)

  , let -- Multi-field interleaved constructor stripping (`mkQuad (@0 a) b (@0 c) d`):
        -- Verifies exact de Bruijn shifting in `EBBranch` when leading AND middle fields are dropped!
        quadData = MkRawDataEntry "Quad" s0 [] []
          [ MkRawConEntry "mkQuad" [(Q0, rawBoolTy), (QOmega, rawBoolTy), (Q0, rawBoolTy), (QOmega, rawBoolTy)] [] ]
        quadTy = REl s0 (RData 1 [] [])
        -- `pickB (mkQuad a b c d) = b` (orig var 2 -> new var 1), `pickD (mkQuad a b c d) = d` (orig var 0 -> new var 0)
        pickB = MkRawDefEntry "pickB" QOmega (REl s0 (RPi QOmega quadTy rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 2)] rawBoolTy)))
        pickD = MkRawDefEntry "pickD" QOmega (REl s0 (RPi QOmega quadTy rawBoolTy))
          (RFunctionDef (RLam (RCase 1 (RVar 0) [RBBranch 0 (RVar 0)] rawBoolTy)))
        qVal  = MkRawDefEntry "qVal" QOmega quadTy
          (RFunctionDef (RDataCon 1 0 [rawFalse, rawTrue, rawTrue, rawFalse]))
        resB  = MkRawDefEntry "resB" QOmega rawBoolTy (RFunctionDef (RApp (RDef 0) (RDef 2)))
        resD  = MkRawDefEntry "resD" QOmega rawBoolTy (RFunctionDef (RApp (RDef 1) (RDef 2)))
        sig = MkRawSignature [pickB, pickD, qVal, resB, resD] [rawBoolData, quadData] []
    in case SC.checkRawSignature sig fuel of
         Left err -> Fail "opt Pass 3: interleaved 4->2 ctor stripping" ("T1 failed: " <> err)
         Right (scSig, _) ->
           case SC.eraseSignature sig scSig fuel of
             Left err -> Fail "opt Pass 3: interleaved 4->2 ctor stripping" ("Erase failed: " <> err)
             Right etab ->
               let optDefs = SC.optimizeErasedSignature sig scSig fuel etab
               in case optDefs of
                    ( _ : _ : Just (E.ECon (Suc Zero) Zero [E.ECon Zero Zero [], E.ECon Zero (Suc Zero) []]) : _ ) ->
                      case ( SC.evalOptErasedDef sig optDefs fuel (Suc (Suc (Suc Zero)))
                           , SC.evalOptErasedDef sig optDefs fuel (Suc (Suc (Suc (Suc Zero))))
                           ) of
                        (Just (E.ECon Zero Zero []), Just (E.ECon Zero (Suc Zero) [])) ->
                          Pass "opt Pass 3: interleaved [@0 a, b, @0 c, d] -> [b, d] shifts EBBranch vars accurately"
                        _ -> Fail "opt Pass 3: interleaved eval" "expected (true, false)"
                    _ -> Fail "opt Pass 3: interleaved shape" ("unexpected optDefs shape: " <> show optDefs)

  -- Nested strictly-positive datatype tests (SPDataNested / SPRecNested)
  , let -- `data List (A : Set 0) : Set 0 where nil : List A; cons : A → List A → List A`
        -- `data Rose : Set 0 where rose : List Rose → Rose`
        listData = mkData "List" s0 [REl s1 (RSort s0)] []
          [ mkCon "nil" [] []
          , mkCon "cons" [REl s0 (RVar 0), REl s0 (RData 0 [RVar 1] [])] []
          ]
        roseData = mkData "Rose" s0 [] []
          [ mkCon "rose" [REl s0 (RData 0 [RData 1 [] []] [])] [] ]
        sig = MkRawSignature [] [listData, roseData] []
    in expectPassBoth "positive: nested strictly-positive Rose tree (List Rose) (T1+T2)" sig

  , let -- `data Cont (A : Set 0) : Set 0 where mkC : ((A → Bool) → Bool) → Cont A`
        -- `data Bad : Set 0 where mkB : Cont Bad → Bad` (MUST be rejected!)
        contData = mkData "Cont" s0 [REl s1 (RSort s0)] []
          [ mkCon "mkC" [REl s0 (rPi (REl s0 (rPi (REl s0 (RVar 0)) rawBoolTy)) rawBoolTy)] [] ]
        badData = mkData "Bad" s0 [] []
          [ mkCon "mkB" [REl s0 (RData 1 [RData 2 [] []] [])] [] ]
        sig = MkRawSignature [] [rawBoolData, contData, badData] []
    in expectRejectTier1 "negative T1: nested non-strictly-positive Cont Bad rejected" sig

  , let -- Forged Tier 2: forge `SPDataNested` on `Cont Bad` where `Cont` has `posMask = [False]`!
        contData = mkData "Cont" s0 [REl s1 (RSort s0)] []
          [ mkCon "mkC" [REl s0 (rPi (REl s0 (rPi (REl s0 (RVar 0)) rawBoolTy)) rawBoolTy)] [] ]
        badData = mkData "Bad" s0 [] []
          [ mkCon "mkB" [REl s0 (RData 1 [RData 2 [] []] [])] [] ]
        sig = MkRawSignature [] [rawBoolData, contData, badData] []
        pr = MkPosRanks [0, 0, 1] [] []
        forgedSP = P.SPDataNested (Suc Zero) (P.SPParConsSP (P.SPData (Suc (Suc Zero)) P.NoOccNil P.NoOccNil) P.SPParNil) P.NoOccNil
    in case verifySPType sig pr 1 [] (RData 1 [RData 2 [] []] []) forgedSP of
         Left _  -> Pass "forged T2: SPDataNested claiming Cont is strictly positive rejected"
         Right _ -> Fail "forged T2: SPDataNested on Cont" "Tier 2 unexpectedly accepted forged SPDataNested!"
  ]

main :: IO ()
main = do
  let results = allTests
      failures = [ (n, e) | Fail n e <- results ]
  mapM_ (\case
    Pass n   -> putStrLn $ "[PASS] " <> n
    Fail n e -> putStrLn $ "[FAIL] " <> n <> ": " <> e
    ) results
  putStrLn $ "\nSummary: " <> show (length results - length failures) <> "/" <> show (length results) <> " passed."
  if null failures then exitSuccess else exitFailure
