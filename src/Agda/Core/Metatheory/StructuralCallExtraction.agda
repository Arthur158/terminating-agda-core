{-# OPTIONS --erasure #-}

-- | Part IV of C04: Invariant-Preserving Production Call Extraction.
--
-- Proves that the ACTUAL production call extraction pipeline in
-- `Agda.Core.Checkers.Termination` preserves `StructRecGraph ord decArg`
-- whenever the source definitions satisfy the purely syntactic
-- `SourceRecDefs ord decArg` predicate:
--
--   1. `matEntry-buildCallMat`: exact correspondence between the `(i, p)`
--      entry of `buildCallMat` and `rowNth p (termSizeRow ... arg_i)`.
--   2. `addHeadCall-preserves-structRec`: connects `SourceRecCall` +
--      `strictSubterm-sound` + `matEntry-buildCallMat` directly to
--      `StructRecEdge` (`sreAcyclic` or `sreDec`) without any matrix assumptions.
--   3. Fuel-indexed preservation across ALL production extraction functions:
--      `collectTermCallsF`, `collectSortCallsF`, `collectTypeCallsF`,
--      `collectTermSCallsF`, `collectListCallsF`, `collectBranchesCallsF`,
--      `collectSpineCallsF`, `collectBranchesSpineCallsF`, `collectAppCallsF`,
--      `collectPeelCallsF`, `collectDefCalls`, and `collectAllDefCalls`.
--   4. `sourceRecDefs-to-structRecGraph`: instantiating at the threshold of
--      C03's unconditional `collectAllDefCalls-complete` proves:
--        `SourceRecDefs ord decArg → StructRecGraph ord decArg extractedCallGraph`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons)
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.CallClosureCompleteness
import Agda.Core.Metatheory.CallExtractionCompleteness
import Agda.Core.Metatheory.AcyclicSignatureTermination
import Agda.Core.Metatheory.StructuralRecursionCompleteness
import Agda.Core.Metatheory.SourceStructuralDescent
import Agda.Core.Metatheory.CaseStructuralDescent
import Agda.Core.Metatheory.SourceStructuralRecursion

module Agda.Core.Metatheory.StructuralCallExtraction
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

open Agda.Core.Metatheory.DefinitionDependencies rs sig
open Agda.Core.Metatheory.CallClosureCompleteness rs sig
open Agda.Core.Metatheory.CallExtractionCompleteness rs sig
open Agda.Core.Metatheory.AcyclicSignatureTermination rs sig
open Agda.Core.Metatheory.StructuralRecursionCompleteness rs sig
open Agda.Core.Metatheory.SourceStructuralDescent rs sig
open Agda.Core.Metatheory.CaseStructuralDescent rs sig
open Agda.Core.Metatheory.SourceStructuralRecursion rs sig

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name
  @0 d  : NameData
  @0 cs : RScope (NameDataCon d)

------------------------------------------------------------------------
-- 1. Production call matrix entry correspondence (`buildCallMat`)

@0 matRowNth-buildArgRows :
  ∀ (ar calleeAr : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    (args : List (Term α)) (i : Index) (a : Term α) →
  idxLt i calleeAr ≡ True →
  nthTerm i args ≡ Just a →
  matRowNth i (buildArgRows ar calleeAr env eqs args) ≡ OUn ∷ termSizeRow ar env eqs a
matRowNth-buildArgRows _ Zero _ _ _ _ _ () _
matRowNth-buildArgRows _ (Suc _) _ _ [] _ _ _ ()
matRowNth-buildArgRows _ (Suc _) _ _ (x ∷ _) Zero .x _ refl = refl
matRowNth-buildArgRows ar (Suc m) env eqs (_ ∷ rest) (Suc i) a hlt hnth =
  matRowNth-buildArgRows ar m env eqs rest i a hlt hnth

@0 matEntry-buildCallMat :
  ∀ (gd : Order) (ar calleeAr : Index) (env : SizeEnv α) (eqs : List (PatEq α))
    (args : List (Term α)) (i p : Index) (a : Term α) →
  idxLt i calleeAr ≡ True →
  nthTerm i args ≡ Just a →
  matEntry (Suc i) (Suc p) (buildCallMat gd ar calleeAr env eqs args)
  ≡ rowNth p (termSizeRow ar env eqs a)
matEntry-buildCallMat _ ar calleeAr env eqs args i p a hlt hnth =
  cong (rowNth (Suc p)) (matRowNth-buildArgRows ar calleeAr env eqs args i a hlt hnth)

------------------------------------------------------------------------
-- 2. `addUniqueEdge` and `addHeadCall` preserve `StructRecGraph`

@0 addUniqueEdge-preserves :
  ∀ {ord decArg} (e : CallEdge) (acc : List CallEdge) →
  StructRecEdge ord decArg e →
  StructRecGraph ord decArg acc →
  StructRecGraph ord decArg (addUniqueEdge e acc)
addUniqueEdge-preserves e acc he hacc with edgeInBool e acc
... | True  = hacc
... | False = allCons he hacc

@0 addHeadCall-preserves-structRec :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (h : NameIn defScope) (args : List (Term α)) (acc : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecCall ord decArg caller ctx als h args →
  StructRecGraph ord decArg acc →
  StructRecGraph ord decArg (addHeadCall caller ar gd env eqs h args (snd (sigDefs sig h)) acc)
addHeadCall-preserves-structRec h args acc _ _ (srcCallAxiom eq) hacc rewrite eq = hacc
addHeadCall-preserves-structRec h args acc _ _ (srcCallLower hlt) hacc with snd (sigDefs sig h)
... | AxiomDef         = hacc
... | FunctionDef body = addUniqueEdge-preserves _ acc (sreAcyclic hlt) hacc
addHeadCall-preserves-structRec {ord = ord} {decArg = decArg} {caller = caller} {ar = ar} {gd = gd}
    {env = env} {eqs = eqs} h args acc hS hal
    (srcCallRec {calleeBody = calleeBody} {arg = arg} eqBody hOrdEq hAr hNth hStrict) hacc
  rewrite eqBody =
    let hMat : matEntry (Suc (decArg (nameInNat h))) (Suc (decArg caller))
                 (buildCallMat gd ar (funArity calleeBody) env eqs args) ≡ OLt
        hMat = trans (matEntry-buildCallMat gd ar (funArity calleeBody) env eqs args
                        (decArg (nameInNat h)) (decArg caller) arg hAr hNth)
                     (strictSubterm-sound {ar = ar} hS hal hStrict)
    in addUniqueEdge-preserves _ acc (sreDec hOrdEq hMat) hacc

------------------------------------------------------------------------
-- 3. TCM / Either bind decomposition helpers

private
  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  @0 tcm-bind-split :
    ∀ {A B : Set} {r : Either String A} {f : A → Either String B} {b : B} →
    either Left f r ≡ Right b →
    Σ[ a ∈ A ] (r ≡ Right a × f a ≡ Right b)
  tcm-bind-split {r = Left _}  ()
  tcm-bind-split {r = Right a} eq = a , (refl , eq)

  @0 either-bind-split :
    ∀ {A B : Set} {m : Either String A} {f : A → Either String B} {b : B} →
    (m >>= f) ≡ Right b →
    Σ[ a ∈ A ] (m ≡ Right a × f a ≡ Right b)
  either-bind-split {m = Left _}  ()
  either-bind-split {m = Right a} eq = a , (refl , eq)

-- List of statuses matches list of `SizeRow`s elementwise (for spine applications).
data StatusListMatches : List DescentStatus → List SizeRow → Set where
  slmNil  : StatusListMatches [] []
  slmCons : ∀ {st sts row rows} →
            StatusMatchesRow st row →
            StatusListMatches sts rows →
            StatusListMatches (st ∷ sts) (row ∷ rows)

@0 map-statusOfTerm-matches :
  ∀ {ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (args : List (Term α)) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StatusListMatches (map (statusOfTerm ctx als) args) (map (termSizeRow ar env eqs) args)
map-statusOfTerm-matches []       _  _   = slmNil
map-statusOfTerm-matches (a ∷ as) hS hal =
  slmCons (statusOfTerm-sound a hS hal) (map-statusOfTerm-matches as hS hal)

------------------------------------------------------------------------
-- 4. Mutual invariant preservation for ALL production call-extraction functions

@0 collectTermCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (t : Term α) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecTerm ord decArg caller ctx als t →
  StructRecGraph ord decArg acc →
  runTCM (collectTermCallsF {{fl = fl}} caller ar gd env eqs t acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectSortCallsF-preserves :
  ∀ {ord decArg caller ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (s : Sort α) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecSort ord decArg caller ctx als s →
  StructRecGraph ord decArg acc →
  runTCM (collectSortCallsF {{fl = fl}} caller ar env eqs s acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectTypeCallsF-preserves :
  ∀ {ord decArg caller ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (a : Type α) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecType ord decArg caller ctx als a →
  StructRecGraph ord decArg acc →
  runTCM (collectTypeCallsF {{fl = fl}} caller ar env eqs a acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectTermSCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (us : TermS α rβ) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecTermS ord decArg caller ctx als us →
  StructRecGraph ord decArg acc →
  runTCM (collectTermSCallsF {{fl = fl}} caller ar gd env eqs us acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectListCallsF-preserves :
  ∀ {ord decArg caller ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (us : List (Term α)) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecList ord decArg caller ctx als us →
  StructRecGraph ord decArg acc →
  runTCM (collectListCallsF {{fl = fl}} caller ar env eqs us acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectBranchesCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    {dSt : DescentStatus} {srow : SizeRow} {msc : Maybe (NameIn α)}
    (fl flEnv : Fuel) (bs : Branches α d cs) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StatusMatchesRow dSt (descRow srow) →
  SourceRecBranches ord decArg caller ctx als dSt msc bs →
  StructRecGraph ord decArg acc →
  runTCM (collectBranchesCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc bs acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectSpineCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    {argSts : List DescentStatus} {argRows : List SizeRow}
    (fl flEnv : Fuel) (t : Term α) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StatusListMatches argSts argRows →
  SourceRecSpine ord decArg caller ctx als argSts t →
  StructRecGraph ord decArg acc →
  runTCM (collectSpineCallsF {{fl = fl}} caller ar gd env eqs argRows t acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectBranchesSpineCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    {dSt : DescentStatus} {srow : SizeRow} {msc : Maybe (NameIn α)}
    {argSts : List DescentStatus} {argRows : List SizeRow}
    (fl flEnv : Fuel) (bs : Branches α d cs) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StatusMatchesRow dSt (descRow srow) →
  StatusListMatches argSts argRows →
  SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts bs →
  StructRecGraph ord decArg acc →
  runTCM (collectBranchesSpineCallsF {{fl = fl}} {d = d} caller ar gd env eqs srow msc argRows bs acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

@0 collectAppCallsF-preserves :
  ∀ {ord decArg caller ar gd} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (fl flEnv : Fuel) (u v : Term α) (p : Term α × List (Term α)) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SourceRecApp ord decArg caller ctx als u v p →
  StructRecGraph ord decArg acc →
  runTCM (collectAppCallsF {{fl = fl}} caller ar gd env eqs u v p acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g

-- Sort
collectSortCallsF-preserves fl flEnv (STyp l)  acc g hS hal (srsTyp hl)  hacc eq =
  collectTermCallsF-preserves fl flEnv l acc g hS hal hl hacc eq
collectSortCallsF-preserves fl flEnv (SProp l) acc g hS hal (srsProp hl) hacc eq =
  collectTermCallsF-preserves fl flEnv l acc g hS hal hl hacc eq
collectSortCallsF-preserves fl flEnv (SSSet l) acc g hS hal (srsSSet hl) hacc eq =
  collectTermCallsF-preserves fl flEnv l acc g hS hal hl hacc eq
collectSortCallsF-preserves _ _ (SInf _)     acc g _ _ srsInf     hacc eq rewrite sym (right-inj eq) = hacc
collectSortCallsF-preserves _ _ (SPropInf _) acc g _ _ srsPropInf hacc eq rewrite sym (right-inj eq) = hacc
collectSortCallsF-preserves _ _ (SSSetInf _) acc g _ _ srsSSetInf hacc eq rewrite sym (right-inj eq) = hacc

-- Type
collectTypeCallsF-preserves fl flEnv (El s u) acc g hS hal (srtEl hs hu) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectSortCallsF-preserves fl flEnv s acc acc1 hS hal hs hacc eq1
  in collectTermCallsF-preserves fl flEnv u acc1 g hS hal hu hacc1 eq2

-- TermS
collectTermSCallsF-preserves _ _ TSNil acc g _ _ srtsNil hacc eq rewrite sym (right-inj eq) = hacc
collectTermSCallsF-preserves fl flEnv (TSCons u us) acc g hS hal (srtsCons hu hus) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectTermSCallsF-preserves fl flEnv us acc1 g hS hal hus hacc1 eq2

-- List
collectListCallsF-preserves _ _ [] acc g _ _ srlNil hacc eq rewrite sym (right-inj eq) = hacc
collectListCallsF-preserves fl flEnv (u ∷ us) acc g hS hal (srlCons hu hus) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectListCallsF-preserves fl flEnv us acc1 g hS hal hus hacc1 eq2

-- Branches
collectBranchesCallsF-preserves _ _ BsNil acc g _ _ _ srbsNil hacc eq rewrite sym (right-inj eq) = hacc
collectBranchesCallsF-preserves {d = d} {msc = msc} fl flEnv (BsCons (BBranch (sing c) r rhs) rest) acc g hS hal hDesc (srbsBranch hrhs hrest) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv rhs acc acc1
                (sizeEnvSound-extendR r hDesc hS)
                (patEqsAligned-branch d c r msc hal)
                hrhs hacc eq1
  in collectBranchesCallsF-preserves fl flEnv rest acc1 g hS hal hDesc hrest hacc1 eq2
collectBranchesCallsF-preserves fl flEnv (BsCons (BAbsurd _ _) rest) acc g hS hal hDesc (srbsAbsurd hrest) hacc eq =
  collectBranchesCallsF-preserves fl flEnv rest acc g hS hal hDesc hrest hacc eq

-- BranchesSpine
collectBranchesSpineCallsF-preserves _ _ BsNil acc g _ _ _ _ srbssNil hacc eq rewrite sym (right-inj eq) = hacc
collectBranchesSpineCallsF-preserves {d = d} {msc = msc} fl flEnv (BsCons (BBranch (sing c) r rhs) rest) acc g hS hal hDesc hSts (srbssBranch hrhs hrest) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectSpineCallsF-preserves fl flEnv rhs acc acc1
                (sizeEnvSound-extendR r hDesc hS)
                (patEqsAligned-branch d c r msc hal)
                hSts hrhs hacc eq1
  in collectBranchesSpineCallsF-preserves fl flEnv rest acc1 g hS hal hDesc hSts hrest hacc1 eq2
collectBranchesSpineCallsF-preserves fl flEnv (BsCons (BAbsurd _ _) rest) acc g hS hal hDesc hSts (srbssAbsurd hrest) hacc eq =
  collectBranchesSpineCallsF-preserves fl flEnv rest acc g hS hal hDesc hSts hrest hacc eq

-- Spine
collectSpineCallsF-preserves None _ _ _ _ _ _ _ _ _ ()
collectSpineCallsF-preserves (More {{fl}}) flEnv t acc g hS hal slmNil (srspNil ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv (TLam x body) acc g hS hal (slmCons hr hsts) (srspLam hb) hacc eq =
  collectSpineCallsF-preserves fl flEnv body acc g
    (sizeEnvSound-extend hr hS)
    (patEqsAligned-weaken (subBindDrop subRefl) hal)
    hsts hb hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv (TAnn u a) acc g hS hal hsts@(slmCons _ _) (srspAnn hu ha) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectSpineCallsF-preserves fl flEnv u acc acc1 hS hal hsts hu hacc eq1
  in collectTypeCallsF-preserves fl flEnv a acc1 g hS hal ha hacc1 eq2
collectSpineCallsF-preserves (More {{fl}}) flEnv (TLet x u v) acc g hS hal hsts@(slmCons _ _) (srspLet hu hv) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectSpineCallsF-preserves fl flEnv v acc1 g
       (sizeEnvSound-let u hS hal)
       (patEqsAligned-weaken (subBindDrop subRefl) hal)
       hsts hv hacc1 eq2
collectSpineCallsF-preserves {ord = ord} {decArg = decArg} {caller = caller} {ar = ar} {ctx = ctx} {env = env} {als = als} {eqs = eqs} (More {{fl}}) flEnv (TCase {x = y} d r u bs m) acc g hS hal hsts@(slmCons _ _) (srspCase hu hm hbs) hacc eq =
  let (acc1 , (eq1 , eq23)) = tcm-bind-split eq
      hacc1 = goScrut acc1 (scrutineeVar u) refl hu eq1
      (acc2 , (eq2 , eq3)) = tcm-bind-split eq23
      hacc2 = collectTypeCallsF-preserves fl flEnv m acc1 acc2
                (sizeEnvSound-motive {ar = ar} r hS)
                (patEqsAligned-weaken (subBindDrop (subExtScope r subRefl)) hal)
                hm hacc1 eq2
  in collectBranchesSpineCallsF-preserves fl flEnv bs acc2 g hS hal
       (statusMatchesRow-desc _ _ (statusOfTerm-sound u hS hal))
       hsts hbs hacc2 eq3
  where
    @0 goScrut : ∀ a1 msc → scrutineeVar u ≡ msc →
                 (scrutineeVar u ≡ Nothing → SourceRecTerm ord decArg caller ctx als u) →
                 runTCM (maybe (collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc) (λ _ → return acc) msc) (MkTCEnv (sing sig) flEnv) ≡ Right a1 →
                 StructRecGraph ord decArg a1
    goScrut a1 Nothing  eqM hsu e1 = collectTermCallsF-preserves fl flEnv u acc a1 hS hal (hsu eqM) hacc e1
    goScrut a1 (Just _) _   _   e1 rewrite sym (right-inj e1) = hacc
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TVar _)        acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TDef _)        acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TData _ _ _)   acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TRec _ _)      acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TDataCon _ _)  acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TRecCon _ _)   acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TApp _ _)      acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TProj _ _)     acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TPi _ _ _ _)   acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TSort _)       acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@TLevel          acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@TLZero          acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TLSuc _)       acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TLMax _ _)     acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TPrimTy _)     acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{fl}}) flEnv t@(TLit _)        acc g hS hal (slmCons _ _) (srspOther _ ht) hacc eq =
  collectTermCallsF-preserves fl flEnv t acc g hS hal ht hacc eq
collectSpineCallsF-preserves (More {{_}}) _ (TLam _ _)        _ _ _ _ (slmCons _ _) (srspOther () _) _ _
collectSpineCallsF-preserves (More {{_}}) _ (TCase _ _ _ _ _) _ _ _ _ (slmCons _ _) (srspOther () _) _ _
collectSpineCallsF-preserves (More {{_}}) _ (TAnn _ _)        _ _ _ _ (slmCons _ _) (srspOther () _) _ _
collectSpineCallsF-preserves (More {{_}}) _ (TLet _ _ _)      _ _ _ _ (slmCons _ _) (srspOther () _) _ _

-- App
collectAppCallsF-preserves fl flEnv u v (TDef h , args) acc g hS hal (sraDef hcall hargs) hacc eq =
  let hacc1 = addHeadCall-preserves-structRec h args acc hS hal hcall hacc
  in collectListCallsF-preserves fl flEnv args _ g hS hal hargs hacc1 eq
collectAppCallsF-preserves fl flEnv u v (hd , args) acc g hS hal (sraSpine eqD eqS hargs hsp) hacc eq
  rewrite eqD | eqS =
    let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
        hacc1 = collectListCallsF-preserves fl flEnv args acc acc1 hS hal hargs hacc eq1
    in collectSpineCallsF-preserves fl flEnv hd acc1 g hS hal (map-statusOfTerm-matches args hS hal) hsp hacc1 eq2
collectAppCallsF-preserves fl flEnv u v (hd , args) acc g hS hal (sraOther eqD eqS hu hv) hacc eq
  rewrite eqD | eqS =
    let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
        hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
    in collectTermCallsF-preserves fl flEnv v acc1 g hS hal hv hacc1 eq2

-- Term (all 20 constructors!)
collectTermCallsF-preserves None _ _ _ _ _ _ _ _ ()
collectTermCallsF-preserves (More {{_}}) _ (TVar _) acc g _ _ srtVar hacc eq rewrite sym (right-inj eq) = hacc
collectTermCallsF-preserves (More {{_}}) _ (TDef h) acc g hS hal (srtDef hcall) hacc eq
  rewrite sym (right-inj eq) = addHeadCall-preserves-structRec h [] acc hS hal hcall hacc
collectTermCallsF-preserves (More {{fl}}) flEnv (TData _ ps is) acc g hS hal (srtData hps his) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermSCallsF-preserves fl flEnv ps acc acc1 hS hal hps hacc eq1
  in collectTermSCallsF-preserves fl flEnv is acc1 g hS hal his hacc1 eq2
collectTermCallsF-preserves (More {{fl}}) flEnv (TRec _ ps) acc g hS hal (srtRec hps) hacc eq =
  collectTermSCallsF-preserves fl flEnv ps acc g hS hal hps hacc eq
collectTermCallsF-preserves (More {{fl}}) flEnv (TDataCon _ us) acc g hS hal (srtDataCon hus) hacc eq =
  collectTermSCallsF-preserves fl flEnv us acc g hS hal hus hacc eq
collectTermCallsF-preserves (More {{fl}}) flEnv (TRecCon _ us) acc g hS hal (srtRecCon hus) hacc eq =
  collectTermSCallsF-preserves fl flEnv us acc g hS hal hus hacc eq
collectTermCallsF-preserves {ar = ar} (More {{fl}}) flEnv (TLam x body) acc g hS hal (srtLam hb) hacc eq =
  collectTermCallsF-preserves fl flEnv body acc g
    (sizeEnvSound-unknown {ar = ar} hS)
    (patEqsAligned-weaken (subBindDrop subRefl) hal)
    hb hacc eq
collectTermCallsF-preserves (More {{fl}}) flEnv (TApp u v) acc g hS hal (srtApp happ) hacc eq =
  collectAppCallsF-preserves fl flEnv u v (unAppSpine (TApp u v)) acc g hS hal happ hacc eq
collectTermCallsF-preserves (More {{fl}}) flEnv (TProj u _) acc g hS hal (srtProj hu) hacc eq =
  collectTermCallsF-preserves fl flEnv u acc g hS hal hu hacc eq
collectTermCallsF-preserves {ord = ord} {decArg = decArg} {caller = caller} {ar = ar} {ctx = ctx} {env = env} {als = als} {eqs = eqs} (More {{fl}}) flEnv (TCase {x = y} d r u bs m) acc g hS hal (srtCase hu hm hbs) hacc eq =
  let (acc1 , (eq1 , eq23)) = tcm-bind-split eq
      hacc1 = goScrut acc1 (scrutineeVar u) refl hu eq1
      (acc2 , (eq2 , eq3)) = tcm-bind-split eq23
      hacc2 = collectTypeCallsF-preserves fl flEnv m acc1 acc2
                (sizeEnvSound-motive {ar = ar} r hS)
                (patEqsAligned-weaken (subBindDrop (subExtScope r subRefl)) hal)
                hm hacc1 eq2
  in collectBranchesCallsF-preserves fl flEnv bs acc2 g hS hal
       (statusMatchesRow-desc _ _ (statusOfTerm-sound u hS hal))
       hbs hacc2 eq3
  where
    @0 goScrut : ∀ a1 msc → scrutineeVar u ≡ msc →
                 (scrutineeVar u ≡ Nothing → SourceRecTerm ord decArg caller ctx als u) →
                 runTCM (maybe (collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc) (λ _ → return acc) msc) (MkTCEnv (sing sig) flEnv) ≡ Right a1 →
                 StructRecGraph ord decArg a1
    goScrut a1 Nothing  eqM hsu e1 = collectTermCallsF-preserves fl flEnv u acc a1 hS hal (hsu eqM) hacc e1
    goScrut a1 (Just _) _   _   e1 rewrite sym (right-inj e1) = hacc
collectTermCallsF-preserves {ar = ar} (More {{fl}}) flEnv (TPi _ x a b) acc g hS hal (srtPi ha hb) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTypeCallsF-preserves fl flEnv a acc acc1 hS hal ha hacc eq1
  in collectTypeCallsF-preserves fl flEnv b acc1 g
       (sizeEnvSound-unknown {ar = ar} hS)
       (patEqsAligned-weaken (subBindDrop subRefl) hal)
       hb hacc1 eq2
collectTermCallsF-preserves (More {{fl}}) flEnv (TSort s) acc g hS hal (srtSort hs) hacc eq =
  collectSortCallsF-preserves fl flEnv s acc g hS hal hs hacc eq
collectTermCallsF-preserves (More {{_}}) _ TLevel acc g _ _ srtLevel hacc eq rewrite sym (right-inj eq) = hacc
collectTermCallsF-preserves (More {{_}}) _ TLZero acc g _ _ srtLZero hacc eq rewrite sym (right-inj eq) = hacc
collectTermCallsF-preserves (More {{fl}}) flEnv (TLSuc u) acc g hS hal (srtLSuc hu) hacc eq =
  collectTermCallsF-preserves fl flEnv u acc g hS hal hu hacc eq
collectTermCallsF-preserves (More {{fl}}) flEnv (TLMax u v) acc g hS hal (srtLMax hu hv) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectTermCallsF-preserves fl flEnv v acc1 g hS hal hv hacc1 eq2
collectTermCallsF-preserves (More {{_}}) _ (TPrimTy _) acc g _ _ srtPrimTy hacc eq rewrite sym (right-inj eq) = hacc
collectTermCallsF-preserves (More {{_}}) _ (TLit _) acc g _ _ srtLit hacc eq rewrite sym (right-inj eq) = hacc
collectTermCallsF-preserves (More {{fl}}) flEnv (TLet x u v) acc g hS hal (srtLet hu hv) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectTermCallsF-preserves fl flEnv v acc1 g
       (sizeEnvSound-let u hS hal)
       (patEqsAligned-weaken (subBindDrop subRefl) hal)
       hv hacc1 eq2
collectTermCallsF-preserves (More {{fl}}) flEnv (TAnn u a) acc g hS hal (srtAnn hu ha) hacc eq =
  let (acc1 , (eq1 , eq2)) = tcm-bind-split eq
      hacc1 = collectTermCallsF-preserves fl flEnv u acc acc1 hS hal hu hacc eq1
  in collectTypeCallsF-preserves fl flEnv a acc1 g hS hal ha hacc1 eq2

------------------------------------------------------------------------
-- 5. `collectPeelCallsF`, `collectDefCalls`, and `collectAllDefCalls` preservation

@0 collectPeelCallsF-preserves :
  ∀ {ord decArg caller totalAr cur} {ctx : DescentCtx α} {env : SizeEnv α}
    (fl flEnv : Fuel) (body : Term α) (acc g : List CallEdge) →
  SizeEnvSound ctx env →
  SourceRecPeel ord decArg caller totalAr cur ctx body →
  StructRecGraph ord decArg acc →
  runTCM (collectPeelCallsF {{fl = fl}} caller totalAr cur env body acc) (MkTCEnv (sing sig) flEnv) ≡ Right g →
  StructRecGraph ord decArg g
collectPeelCallsF-preserves fl flEnv (TLam x body) acc g hS (srpLam hlt hrest) hacc eq =
  collectPeelCallsF-preserves fl flEnv body acc g (sizeEnvSound-peel hlt hS) hrest hacc eq
collectPeelCallsF-preserves _ _ (TLam _ _) _ _ _ (srpBody () _) _ _
collectPeelCallsF-preserves fl flEnv body@(TVar _)          acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TDef _)          acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TData _ _ _)     acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TRec _ _)        acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TDataCon _ _)    acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TRecCon _ _)     acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TApp _ _)        acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TProj _ _)       acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TCase _ _ _ _ _) acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TPi _ _ _ _)     acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TSort _)         acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@TLevel            acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@TLZero            acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TLSuc _)         acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TLMax _ _)       acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TPrimTy _)       acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TLit _)          acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TLet _ _ _)      acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq
collectPeelCallsF-preserves fl flEnv body@(TAnn _ _)        acc g hS (srpBody _ ht) hacc eq = collectTermCallsF-preserves fl flEnv body acc g hS peaNil ht hacc eq

@0 collectDefCalls-preserves :
  ∀ {ord decArg} (fl : Fuel) (f : NameIn defScope) (acc g : List CallEdge) →
  SourceRecDef ord decArg f →
  StructRecGraph ord decArg acc →
  runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl) ≡ Right g →
  StructRecGraph ord decArg g
collectDefCalls-preserves fl f acc g (srdAxiom eqDef) hacc eq rewrite eqDef | sym (right-inj eq) = hacc
collectDefCalls-preserves fl f acc g (srdFun eqDef hpeel) hacc eq rewrite eqDef =
  collectPeelCallsF-preserves fl fl _ acc g sizeEnvSound-empty hpeel hacc eq

opaque
  unfolding ScopeThings RScope collectAllDefCalls

  @0 collectAllDefCalls-preserves :
    ∀ {ord decArg} {@0 β : Scope Name} (fl : Fuel) (s : Singleton β)
      (embed : NameIn β → NameIn defScope) (acc g : List CallEdge) →
    SourceRecDefs ord decArg →
    StructRecGraph ord decArg acc →
    collectAllDefCalls sig fl s embed acc ≡ Right g →
    StructRecGraph ord decArg g
  collectAllDefCalls-preserves _ ([] ⟨ refl ⟩) _ acc g _ hacc eq rewrite sym (right-inj eq) = hacc
  collectAllDefCalls-preserves fl ((Erased x ∷ xs) ⟨ refl ⟩) embed acc g hDefs hacc eq =
    let (acc1 , (eq1 , eq2)) = either-bind-split eq
        hacc1 = collectDefCalls-preserves fl (embed (⟨ x ⟩ inHere)) acc acc1 (hDefs (embed (⟨ x ⟩ inHere))) hacc eq1
    in collectAllDefCalls-preserves fl (xs ⟨ refl ⟩) (λ y → embed (weakenNameIn (subBindDrop subRefl) y)) acc1 g hDefs hacc1 eq2

------------------------------------------------------------------------
-- 6. MAIN PART IV THEOREM: `SourceRecDefs` → `StructRecGraph extractedCallGraph`!

@0 sourceRecDefs-to-structRecGraph :
  ∀ {ord : DefOrder} {decArg : Nat → Index} →
  SourceRecDefs ord decArg →
  StructRecGraph ord decArg extractedCallGraph
sourceRecDefs-to-structRecGraph hDefs =
  let (fl₀ , hEv) = fst (snd (collectAllDefCalls-complete (λ _ → 0)))
  in collectAllDefCalls-preserves fl₀ singDefScope id [] extractedCallGraph hDefs allNil (hEv fl₀ (fl-refl fl₀))
