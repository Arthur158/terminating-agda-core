{-# OPTIONS --erasure #-}

-- | Part VIII of C04: Pure Automatic Recognition & Decreasing-Argument Discovery.
--
-- Operates purely on scoped syntax and independent source-level evidence
-- (NEVER runs `checkWfTermination`, `collectAllDefCalls`, or `verify`):
--
--   1. Genuine decision procedures (`Dec`):
--        - `decIdxEq : (a b : Index) → Dec (a ≡ b)`
--        - `decDescentStatus : (a b : DescentStatus) → Dec (a ≡ b)`
--        - `decHasStrictInDC : (ctx : DescentCtx α) (p : Index) → Dec (HasStrictInDC ctx p)`
--   2. Positive syntactic recognizers (`Maybe`):
--        - `recognizeStrictSubterm`, `recognizeWeakSubterm`
--        - `recognizeSourceRecCall`, `recognizeSourceRecTerm`, `recognizeSourceRecBranches`,
--          `recognizeSourceRecPeel`, `recognizeSourceRecDef`, `recognizeSourceRecDefs`
--   3. Automatic decreasing-argument discovery by finite search over argument positions:
--        - `discoverSingleRecArg`: searches `0 .. funArity body - 1` for a single function.
--        - `discoverSharedRecArg`: searches `0 .. maxAr - 1` for a shared decreasing arg.
--        - `discoverPairRecArgs`: searches `(p0, p1)` for 2-function mutual groups with
--          potentially DIFFERENT decreasing argument positions!
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
  using (funArity; unAppSpine; unAppsAcc; nameInNat; idxToNat; weakenNameIn)
open import Agda.Core.Checkers.Termination
  using (isSpineHead; definitionHead; scrutineeVar)
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim)
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.SourceStructuralDescent
import Agda.Core.Metatheory.CaseStructuralDescent
import Agda.Core.Metatheory.SourceStructuralRecursion

module Agda.Core.Metatheory.SourceRecursionCoverage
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
-- 1. Genuine decision procedures (`Dec`)

private
  @0 suc-inj : ∀ {a b : Index} → Suc a ≡ Suc b → a ≡ b
  suc-inj refl = refl

  @0 dsParam-inj : ∀ {a b : Index} → DSParam a ≡ DSParam b → a ≡ b
  dsParam-inj refl = refl

  @0 dsStrict-inj : ∀ {a b : Index} → DSStrict a ≡ DSStrict b → a ≡ b
  dsStrict-inj refl = refl

  @0 not-hs : ∀ {st p} {ctx : DescentCtx α} →
              (st ≡ DSStrict p → ⊥) → (HasStrictInDC ctx p → ⊥) →
              HasStrictInDC (DCExtend {x = x} st ctx) p → ⊥
  not-hs neq _  hsHere      = neq refl
  not-hs _   nh (hsThere h) = nh h

decIdxEq : (a b : Index) → Dec (a ≡ b)
decIdxEq Zero    Zero    = True ⟨ refl ⟩
decIdxEq Zero    (Suc _) = False ⟨ (λ ()) ⟩
decIdxEq (Suc _) Zero    = False ⟨ (λ ()) ⟩
decIdxEq (Suc a) (Suc b) with decIdxEq a b
... | True  ⟨ refl ⟩ = True ⟨ refl ⟩
... | False ⟨ neq  ⟩ = False ⟨ (λ eq → neq (suc-inj eq)) ⟩

decDescentStatus : (a b : DescentStatus) → Dec (a ≡ b)
decDescentStatus DSUnknown    DSUnknown    = True ⟨ refl ⟩
decDescentStatus DSUnknown    (DSParam _)  = False ⟨ (λ ()) ⟩
decDescentStatus DSUnknown    (DSStrict _) = False ⟨ (λ ()) ⟩
decDescentStatus (DSParam _)  DSUnknown    = False ⟨ (λ ()) ⟩
decDescentStatus (DSParam a)  (DSParam b) with decIdxEq a b
... | True  ⟨ refl ⟩ = True ⟨ refl ⟩
... | False ⟨ neq  ⟩ = False ⟨ (λ eq → neq (dsParam-inj eq)) ⟩
decDescentStatus (DSParam _)  (DSStrict _) = False ⟨ (λ ()) ⟩
decDescentStatus (DSStrict _) DSUnknown    = False ⟨ (λ ()) ⟩
decDescentStatus (DSStrict _) (DSParam _)  = False ⟨ (λ ()) ⟩
decDescentStatus (DSStrict a) (DSStrict b) with decIdxEq a b
... | True  ⟨ refl ⟩ = True ⟨ refl ⟩
... | False ⟨ neq  ⟩ = False ⟨ (λ eq → neq (dsStrict-inj eq)) ⟩

decHasStrictInDC : (ctx : DescentCtx α) (p : Index) → Dec (HasStrictInDC ctx p)
decHasStrictInDC DCEmpty _ = False ⟨ (λ ()) ⟩
decHasStrictInDC (DCExtend st ctx) p with decDescentStatus st (DSStrict p)
... | True ⟨ refl ⟩ = True ⟨ hsHere ⟩
... | False ⟨ neq ⟩ with decHasStrictInDC ctx p
...   | True  ⟨ h  ⟩ = True ⟨ hsThere h ⟩
...   | False ⟨ nh ⟩ = False ⟨ not-hs neq nh ⟩

------------------------------------------------------------------------
-- 2. Positive syntactic recognizers for `SourceTermAlias`, `StrictSubterm`, `WeakSubterm`

@0 recognizeSourceTermAlias :
  (als : List (SourcePatAlias α)) (t : Term α) →
  Maybe (Σ[ v ∈ NameIn α ] SourceTermAlias als t v)
@0 recognizeSourceTermSAlias :
  (als : List (SourcePatAlias α)) (us : TermS α rβ) →
  Maybe (Σ[ vs ∈ List (NameIn α) ] SourceTermSAlias als us vs)

recognizeSourceTermAlias _ (TVar v) = Just (v , staVar v)
recognizeSourceTermAlias als (TAnn u _) with recognizeSourceTermAlias als u
... | Nothing       = Nothing
... | Just (v , hu) = Just (v , staAnn hu)
recognizeSourceTermAlias als (TDataCon {d = d} c args) with recognizeSourceTermSAlias als args
... | Nothing = Nothing
... | Just (vs , hvs) with findSourceAlias d c vs als in eqF
...   | Nothing = Nothing
...   | Just sc = Just (sc , staCon hvs eqF)
recognizeSourceTermAlias _ _ = Nothing

recognizeSourceTermSAlias _ TSNil = Just ([] , stsaNil)
recognizeSourceTermSAlias als (TSCons u us) with recognizeSourceTermAlias als u | recognizeSourceTermSAlias als us
... | Just (v , hu) | Just (vs , hus) = Just ((v ∷ vs) , stsaCons hu hus)
... | _             | _               = Nothing

@0 recognizeStrictSubterm :
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (p : Index) (t : Term α) →
  Maybe (StrictSubterm ctx als p t)
recognizeStrictSubterm ctx _ p (TVar v) with decDescentStatus (lookupDC ctx v) (DSStrict p)
... | True  ⟨ eq ⟩ = Just (ssVar eq)
... | False ⟨ _  ⟩ = Nothing
recognizeStrictSubterm ctx als p (TAnn u _) with recognizeStrictSubterm ctx als p u
... | Just hu = Just (ssAnn hu)
... | Nothing = Nothing
recognizeStrictSubterm ctx als p (TApp u _) with recognizeStrictSubterm ctx als p u
... | Just hu = Just (ssApp hu)
... | Nothing = Nothing
recognizeStrictSubterm ctx als p (TDataCon {d = d} c args) with recognizeSourceTermSAlias als args
... | Nothing = Nothing
... | Just ([] , hargs) = goNullary (decHasStrictInDC ctx p)
  where
    @0 goNullary : Dec (HasStrictInDC ctx p) → Maybe (StrictSubterm ctx als p (TDataCon c args))
    goNullary (True  ⟨ hs ⟩) = Just (ssNullary hargs hs)
    goNullary (False ⟨ _  ⟩) = Nothing
... | Just ((v ∷ vs) , hargs) with findSourceAlias d c (v ∷ vs) als in eqF
...   | Nothing = Nothing
...   | Just sc with decDescentStatus (lookupDC ctx sc) (DSStrict p)
...     | True  ⟨ eq ⟩ = Just (ssAlias hargs eqF eq)
...     | False ⟨ _  ⟩ = Nothing
recognizeStrictSubterm _ _ _ _ = Nothing

@0 recognizeWeakSubterm :
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (p : Index) (t : Term α) →
  Maybe (WeakSubterm ctx als p t)
recognizeWeakSubterm {α = α} ctx als p t with recognizeStrictSubterm ctx als p t
... | Just hs = Just (wsStrict hs)
... | Nothing = go t
  where
    @0 go : (u : Term α) → Maybe (WeakSubterm ctx als p u)
    go (TVar v) with decDescentStatus (lookupDC ctx v) (DSParam p)
    ... | True  ⟨ eq ⟩ = Just (wsParam eq)
    ... | False ⟨ _  ⟩ = Nothing
    go (TAnn u _) with recognizeWeakSubterm ctx als p u
    ... | Just hw = Just (wsAnn hw)
    ... | Nothing = Nothing
    go (TDataCon {d = d} c args) with recognizeSourceTermSAlias als args
    ... | Just ((v ∷ vs) , hargs) = goFind (findSourceAlias d c (v ∷ vs) als) refl hargs
      where
        @0 goFind : ∀ m → findSourceAlias d c (v ∷ vs) als ≡ m →
                    SourceTermSAlias als args (v ∷ vs) → Maybe (WeakSubterm ctx als p (TDataCon c args))
        goFind Nothing   _   _  = Nothing
        goFind (Just sc) eqF ha with decDescentStatus (lookupDC ctx sc) (DSParam p)
        ... | True  ⟨ eq ⟩ = Just (wsAlias ha eqF eq)
        ... | False ⟨ _  ⟩ = Nothing
    ... | _ = Nothing
    go _ = Nothing

------------------------------------------------------------------------
-- 3. Positive syntactic recognizers for `SourceRec*`

@0 recognizeSourceRecCall :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α))
  (h : NameIn defScope) (args : List (Term α)) →
  Maybe (SourceRecCall ord decArg caller ctx als h args)
recognizeSourceRecCall ord decArg caller ctx als h args with snd (sigDefs sig h) in eqDef
... | AxiomDef = Just (srcCallAxiom eqDef)
... | FunctionDef calleeBody with (ord (nameInNat h) < ord caller) in eqLt
...   | True  = Just (srcCallLower eqLt)
...   | False with (ord (nameInNat h) == ord caller) in eqEq
...     | False = Nothing
...     | True  with idxLt (decArg (nameInNat h)) (funArity calleeBody) in eqAr
...       | False = Nothing
...       | True  with nthTerm (decArg (nameInNat h)) args in eqNth
...         | Nothing  = Nothing
...         | Just arg with recognizeStrictSubterm ctx als (decArg caller) arg
...           | Nothing = Nothing
...           | Just hs = Just (srcCallRec eqDef eqEq eqAr eqNth hs)

@0 recognizeSourceRecTerm :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (t : Term α) →
  Maybe (SourceRecTerm ord decArg caller ctx als t)
@0 recognizeSourceRecSort :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (s : Sort α) →
  Maybe (SourceRecSort ord decArg caller ctx als s)
@0 recognizeSourceRecType :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (a : Type α) →
  Maybe (SourceRecType ord decArg caller ctx als a)
@0 recognizeSourceRecTermS :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (us : TermS α rβ) →
  Maybe (SourceRecTermS ord decArg caller ctx als us)
@0 recognizeSourceRecBranches :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α))
  (dSt : DescentStatus) (msc : Maybe (NameIn α)) (bs : Branches α d cs) →
  Maybe (SourceRecBranches ord decArg caller ctx als dSt msc bs)
@0 recognizeSourceRecSpine :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α))
  (sts : List DescentStatus) (t : Term α) →
  Maybe (SourceRecSpine ord decArg caller ctx als sts t)
@0 recognizeSourceRecBranchesSpine :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  (ctx : DescentCtx α) (als : List (SourcePatAlias α))
  (dSt : DescentStatus) (msc : Maybe (NameIn α))
  (sts : List DescentStatus) (bs : Branches α d cs) →
  Maybe (SourceRecBranchesSpine ord decArg caller ctx als dSt msc sts bs)

recognizeSourceRecSort ord decArg caller ctx als (STyp l) with recognizeSourceRecTerm ord decArg caller ctx als l
... | Just hl = Just (srsTyp hl)
... | Nothing = Nothing
recognizeSourceRecSort ord decArg caller ctx als (SProp l) with recognizeSourceRecTerm ord decArg caller ctx als l
... | Just hl = Just (srsProp hl)
... | Nothing = Nothing
recognizeSourceRecSort ord decArg caller ctx als (SSSet l) with recognizeSourceRecTerm ord decArg caller ctx als l
... | Just hl = Just (srsSSet hl)
... | Nothing = Nothing
recognizeSourceRecSort _ _ _ _ _ (SInf _)     = Just srsInf
recognizeSourceRecSort _ _ _ _ _ (SPropInf _) = Just srsPropInf
recognizeSourceRecSort _ _ _ _ _ (SSSetInf _) = Just srsSSetInf

recognizeSourceRecType ord decArg caller ctx als (El s u)
  with recognizeSourceRecSort ord decArg caller ctx als s | recognizeSourceRecTerm ord decArg caller ctx als u
... | Just hs | Just hu = Just (srtEl hs hu)
... | _       | _       = Nothing

recognizeSourceRecTermS _ _ _ _ _ TSNil = Just srtsNil
recognizeSourceRecTermS ord decArg caller ctx als (TSCons u us)
  with recognizeSourceRecTerm ord decArg caller ctx als u | recognizeSourceRecTermS ord decArg caller ctx als us
... | Just hu | Just hus = Just (srtsCons hu hus)
... | _       | _        = Nothing

recognizeSourceRecBranches _ _ _ _ _ _ _ BsNil = Just srbsNil
recognizeSourceRecBranches {d = d} ord decArg caller ctx als dSt msc (BsCons (BBranch (sing c) r rhs) rest)
  with recognizeSourceRecTerm ord decArg caller (extendDCR r dSt ctx) (branchAliases d c r msc als) rhs
     | recognizeSourceRecBranches ord decArg caller ctx als dSt msc rest
... | Just hr | Just hrest = Just (srbsBranch hr hrest)
... | _       | _          = Nothing
recognizeSourceRecBranches ord decArg caller ctx als dSt msc (BsCons (BAbsurd (sing c) r) rest)
  with recognizeSourceRecBranches ord decArg caller ctx als dSt msc rest
... | Just hrest = Just (srbsAbsurd hrest)
... | Nothing    = Nothing

recognizeSourceRecBranchesSpine _ _ _ _ _ _ _ _ BsNil = Just srbssNil
recognizeSourceRecBranchesSpine {d = d} ord decArg caller ctx als dSt msc sts (BsCons (BBranch (sing c) r rhs) rest)
  with recognizeSourceRecSpine ord decArg caller (extendDCR r dSt ctx) (branchAliases d c r msc als) sts rhs
     | recognizeSourceRecBranchesSpine ord decArg caller ctx als dSt msc sts rest
... | Just hr | Just hrest = Just (srbssBranch hr hrest)
... | _       | _          = Nothing
recognizeSourceRecBranchesSpine ord decArg caller ctx als dSt msc sts (BsCons (BAbsurd (sing c) r) rest)
  with recognizeSourceRecBranchesSpine ord decArg caller ctx als dSt msc sts rest
... | Just hrest = Just (srbssAbsurd hrest)
... | Nothing    = Nothing

recognizeSourceRecSpine ord decArg caller ctx als [] t with recognizeSourceRecTerm ord decArg caller ctx als t
... | Just ht = Just (srspNil ht)
... | Nothing = Nothing
recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) (TLam x body)
  with recognizeSourceRecSpine ord decArg caller (DCExtend {x = x} st ctx)
         (weakenSourcePatAliases (subBindDrop subRefl) als) sts body
... | Just hb = Just (srspLam hb)
... | Nothing = Nothing
recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) (TAnn u a)
  with recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) u
     | recognizeSourceRecType ord decArg caller ctx als a
... | Just hu | Just ha = Just (srspAnn hu ha)
... | _       | _       = Nothing
recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) (TLet x u v)
  with recognizeSourceRecTerm ord decArg caller ctx als u
     | recognizeSourceRecSpine ord decArg caller (DCExtend {x = x} (statusOfTerm ctx als u) ctx)
         (weakenSourcePatAliases (subBindDrop subRefl) als) (st ∷ sts) v
... | Just hu | Just hv = Just (srspLet hu hv)
... | _       | _       = Nothing
recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) (TCase {x = y} d r u bs m)
  with recognizeSourceRecType ord decArg caller (DCExtend {x = y} DSUnknown (extendDCR r DSUnknown ctx))
         (weakenSourcePatAliases (subBindDrop (subExtScope r subRefl)) als) m
     | recognizeSourceRecBranchesSpine ord decArg caller ctx als (descentStep (statusOfTerm ctx als u)) (scrutineeVar u) (st ∷ sts) bs
... | Just hm | Just hbs = goSc (scrutineeVar u) refl
  where
    @0 goSc : ∀ msc → scrutineeVar u ≡ msc → Maybe (SourceRecSpine ord decArg caller ctx als (st ∷ sts) (TCase {x = y} d r u bs m))
    goSc (Just _) eqSc = Just (srspCase (λ eqN → ⊥-elim (go eqSc eqN)) hm hbs)
      where
        @0 go : ∀ {A : Set} {a : A} {z : Maybe A} → z ≡ Just a → z ≡ Nothing → ⊥
        go refl ()
    goSc Nothing _ with recognizeSourceRecTerm ord decArg caller ctx als u
    ... | Just hu = Just (srspCase (λ _ → hu) hm hbs)
    ... | Nothing = Nothing
... | _ | _ = Nothing
recognizeSourceRecSpine ord decArg caller ctx als (st ∷ sts) t with isSpineHead t in eqS
... | True  = Nothing
... | False with recognizeSourceRecTerm ord decArg caller ctx als t
...   | Just ht = Just (srspOther eqS ht)
...   | Nothing = Nothing

recognizeSourceRecTerm _ _ _ _ _ (TVar _) = Just srtVar
recognizeSourceRecTerm ord decArg caller ctx als (TDef h) with recognizeSourceRecCall ord decArg caller ctx als h []
... | Just hc = Just (srtDef hc)
... | Nothing = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TData _ ps is)
  with recognizeSourceRecTermS ord decArg caller ctx als ps | recognizeSourceRecTermS ord decArg caller ctx als is
... | Just hps | Just his = Just (srtData hps his)
... | _        | _        = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TRec _ ps) with recognizeSourceRecTermS ord decArg caller ctx als ps
... | Just hps = Just (srtRec hps)
... | Nothing  = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TDataCon _ us) with recognizeSourceRecTermS ord decArg caller ctx als us
... | Just hus = Just (srtDataCon hus)
... | Nothing  = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TRecCon _ us) with recognizeSourceRecTermS ord decArg caller ctx als us
... | Just hus = Just (srtRecCon hus)
... | Nothing  = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TLam x body)
  with recognizeSourceRecTerm ord decArg caller (DCExtend {x = x} DSUnknown ctx)
         (weakenSourcePatAliases (subBindDrop subRefl) als) body
... | Just hb = Just (srtLam hb)
... | Nothing = Nothing
recognizeSourceRecTerm {α = α} ord decArg caller ctx als (TApp u v)
  with recognizeSourceRecTerm ord decArg caller ctx als v
... | Nothing = Nothing
... | Just hv = maybe Nothing (λ ha → Just (srtApp ha)) (goAcc u (v ∷ []) (srlCons hv srlNil))
  where
    @0 goAcc : (w : Term α) (acc : List (Term α)) → SourceRecList ord decArg caller ctx als acc →
               Maybe (SourceRecApp ord decArg caller ctx als u v (unAppsAcc w acc))
    goAcc (TApp w1 w2) acc hacc with recognizeSourceRecTerm ord decArg caller ctx als w2
    ... | Nothing  = Nothing
    ... | Just hw2 = goAcc w1 (w2 ∷ acc) (srlCons hw2 hacc)
    goAcc (TDef h) acc hacc with recognizeSourceRecCall ord decArg caller ctx als h acc
    ... | Just hc = Just (sraDef hc hacc)
    ... | Nothing = Nothing
    goAcc w@(TLam _ _) acc hacc =
      maybe Nothing (λ hsp → Just (sraSpine refl refl hacc hsp))
        (recognizeSourceRecSpine ord decArg caller ctx als (map (statusOfTerm ctx als) acc) w)
    goAcc w@(TCase _ _ _ _ _) acc hacc =
      maybe Nothing (λ hsp → Just (sraSpine refl refl hacc hsp))
        (recognizeSourceRecSpine ord decArg caller ctx als (map (statusOfTerm ctx als) acc) w)
    goAcc w@(TAnn _ _) acc hacc =
      maybe Nothing (λ hsp → Just (sraSpine refl refl hacc hsp))
        (recognizeSourceRecSpine ord decArg caller ctx als (map (statusOfTerm ctx als) acc) w)
    goAcc w@(TLet _ _ _) acc hacc =
      maybe Nothing (λ hsp → Just (sraSpine refl refl hacc hsp))
        (recognizeSourceRecSpine ord decArg caller ctx als (map (statusOfTerm ctx als) acc) w)
    goAcc (TVar _)         _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TData _ _ _)    _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TRec _ _)       _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TDataCon _ _)   _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TRecCon _ _)    _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TProj _ _)      _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TPi _ _ _ _)    _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TSort _)        _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc TLevel           _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc TLZero           _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TLSuc _)        _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TLMax _ _)      _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TPrimTy _)      _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
    goAcc (TLit _)         _ _ = maybe Nothing (λ hu → Just (sraOther refl refl hu hv)) (recognizeSourceRecTerm ord decArg caller ctx als u)
recognizeSourceRecTerm ord decArg caller ctx als (TProj u _) with recognizeSourceRecTerm ord decArg caller ctx als u
... | Just hu = Just (srtProj hu)
... | Nothing = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TCase {x = y} d r u bs m)
  with recognizeSourceRecType ord decArg caller (DCExtend {x = y} DSUnknown (extendDCR r DSUnknown ctx))
         (weakenSourcePatAliases (subBindDrop (subExtScope r subRefl)) als) m
     | recognizeSourceRecBranches ord decArg caller ctx als (descentStep (statusOfTerm ctx als u)) (scrutineeVar u) bs
... | Just hm | Just hbs = goSc (scrutineeVar u) refl
  where
    @0 goSc : ∀ msc → scrutineeVar u ≡ msc → Maybe (SourceRecTerm ord decArg caller ctx als (TCase {x = y} d r u bs m))
    goSc (Just _) eqSc = Just (srtCase (λ eqN → ⊥-elim (go eqSc eqN)) hm hbs)
      where
        @0 go : ∀ {A : Set} {a : A} {z : Maybe A} → z ≡ Just a → z ≡ Nothing → ⊥
        go refl ()
    goSc Nothing _ with recognizeSourceRecTerm ord decArg caller ctx als u
    ... | Just hu = Just (srtCase (λ _ → hu) hm hbs)
    ... | Nothing = Nothing
... | _ | _ = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TPi _ x a b)
  with recognizeSourceRecType ord decArg caller ctx als a
     | recognizeSourceRecType ord decArg caller (DCExtend {x = x} DSUnknown ctx)
         (weakenSourcePatAliases (subBindDrop subRefl) als) b
... | Just ha | Just hb = Just (srtPi ha hb)
... | _       | _       = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TSort s) with recognizeSourceRecSort ord decArg caller ctx als s
... | Just hs = Just (srtSort hs)
... | Nothing = Nothing
recognizeSourceRecTerm _ _ _ _ _ TLevel = Just srtLevel
recognizeSourceRecTerm _ _ _ _ _ TLZero = Just srtLZero
recognizeSourceRecTerm ord decArg caller ctx als (TLSuc u) with recognizeSourceRecTerm ord decArg caller ctx als u
... | Just hu = Just (srtLSuc hu)
... | Nothing = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TLMax u v)
  with recognizeSourceRecTerm ord decArg caller ctx als u | recognizeSourceRecTerm ord decArg caller ctx als v
... | Just hu | Just hv = Just (srtLMax hu hv)
... | _       | _       = Nothing
recognizeSourceRecTerm _ _ _ _ _ (TPrimTy _) = Just srtPrimTy
recognizeSourceRecTerm _ _ _ _ _ (TLit _)    = Just srtLit
recognizeSourceRecTerm ord decArg caller ctx als (TLet x u v)
  with recognizeSourceRecTerm ord decArg caller ctx als u
     | recognizeSourceRecTerm ord decArg caller (DCExtend {x = x} (statusOfTerm ctx als u) ctx)
         (weakenSourcePatAliases (subBindDrop subRefl) als) v
... | Just hu | Just hv = Just (srtLet hu hv)
... | _       | _       = Nothing
recognizeSourceRecTerm ord decArg caller ctx als (TAnn u a)
  with recognizeSourceRecTerm ord decArg caller ctx als u | recognizeSourceRecType ord decArg caller ctx als a
... | Just hu | Just ha = Just (srtAnn hu ha)
... | _       | _       = Nothing

------------------------------------------------------------------------
-- 4. Peeled body, definition, and whole-signature recognizers

@0 recognizeSourceRecPeel :
  (ord : DefOrder) (decArg : Nat → Index) (caller : Nat) (totalAr cur : Index)
  (ctx : DescentCtx α) (body : Term α) →
  Maybe (SourceRecPeel ord decArg caller totalAr cur ctx body)
recognizeSourceRecPeel ord decArg caller totalAr cur ctx (TLam x body) with idxLt cur totalAr in eqLt
... | False = Nothing
... | True  with recognizeSourceRecPeel ord decArg caller totalAr (Suc cur) (DCExtend {x = x} (DSParam cur) ctx) body
...   | Just hrest = Just (srpLam eqLt hrest)
...   | Nothing    = Nothing
recognizeSourceRecPeel ord decArg caller totalAr cur ctx body with isLam body in eqL
... | True  = Nothing
... | False with recognizeSourceRecTerm ord decArg caller ctx [] body
...   | Just hb = Just (srpBody eqL hb)
...   | Nothing = Nothing

@0 recognizeSourceRecDef :
  (ord : DefOrder) (decArg : Nat → Index) (f : NameIn defScope) →
  Maybe (SourceRecDef ord decArg f)
recognizeSourceRecDef ord decArg f with snd (sigDefs sig f) in eqDef
... | AxiomDef = Just (srdAxiom eqDef)
... | FunctionDef body with recognizeSourceRecPeel ord decArg (nameInNat f) (funArity body) Zero DCEmpty body
...   | Just hp = Just (srdFun eqDef hp)
...   | Nothing = Nothing

opaque
  unfolding ScopeThings RScope

  @0 recognizeSourceRecIn :
    (ord : DefOrder) (decArg : Nat → Index) {@0 β : Scope Name} (s : Singleton β)
    (embed : NameIn β → NameIn defScope) →
    Maybe (∀ (y : NameIn β) → SourceRecDef ord decArg (embed y))
  recognizeSourceRecIn _ _ ([] ⟨ refl ⟩) _ = Just (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
  recognizeSourceRecIn ord decArg ((Erased x ∷ xs) ⟨ refl ⟩) embed
    with recognizeSourceRecDef ord decArg (embed (⟨ x ⟩ inHere))
       | recognizeSourceRecIn ord decArg (xs ⟨ refl ⟩) (λ y → embed (weakenNameIn (subBindDrop subRefl) y))
  ... | Just hf | Just hrest =
    Just (λ { (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → hf
            ; (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))    → hrest (⟨ y ⟩ (k ⟨ p ⟩)) })
  ... | _ | _ = Nothing

@0 recognizeSourceRecDefs :
  (ord : DefOrder) (decArg : Nat → Index) →
  Maybe (SourceRecDefs ord decArg)
recognizeSourceRecDefs ord decArg = recognizeSourceRecIn ord decArg singDefScope id

------------------------------------------------------------------------
-- 5. Automatic decreasing-argument discovery by finite search

private
  @0 searchIdx :
    ∀ {P : Index → Set} →
    ((p : Index) → Maybe (P p)) →
    Index → Index → Maybe (Σ[ p ∈ Index ] P p)
  searchIdx _ _ Zero = Nothing
  searchIdx f cur (Suc fuel) with f cur
  ... | Just h  = Just (cur , h)
  ... | Nothing = searchIdx f (Suc cur) fuel

-- Automatically discover a decreasing argument position `p < funArity body` for a single definition!
@0 discoverSingleRecArg :
  (ord : DefOrder) (f : NameIn defScope) →
  Maybe (Σ[ p ∈ Index ] SourceRecDef ord (λ _ → p) f)
discoverSingleRecArg ord f with snd (sigDefs sig f) in eqDef
... | AxiomDef         = Just (Zero , srdAxiom eqDef)
... | FunctionDef body =
  searchIdx (λ p → recognizeSourceRecDef ord (λ _ → p) f) Zero (funArity body)

-- Automatically discover a shared decreasing argument position across all definitions!
@0 discoverSharedRecArg :
  (ord : DefOrder) (maxAr : Index) →
  Maybe (Σ[ p ∈ Index ] SourceRecDefs ord (λ _ → p))
discoverSharedRecArg ord maxAr =
  searchIdx (λ p → recognizeSourceRecDefs ord (λ _ → p)) Zero maxAr

pairDecArg : Index → Index → Nat → Index
pairDecArg p0 _  zero    = p0
pairDecArg _  p1 (suc _) = p1

-- Automatically discover potentially DIFFERENT decreasing argument positions `(p0, p1)`
-- for a 2-function mutual recursion group (def 0 uses `p0`, def 1+ uses `p1`)!
@0 discoverPairRecArgs :
  (ord : DefOrder) (maxAr0 maxAr1 : Index) →
  Maybe (Σ[ p0 ∈ Index ] (Σ[ p1 ∈ Index ] SourceRecDefs ord (pairDecArg p0 p1)))
discoverPairRecArgs ord maxAr0 maxAr1 =
  searchIdx (λ p0 → searchIdx (λ p1 → recognizeSourceRecDefs ord (pairDecArg p0 p1)) Zero maxAr1) Zero maxAr0
