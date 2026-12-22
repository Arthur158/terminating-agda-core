{-# OPTIONS --erasure #-}

-- | Part III of C04: Purely Syntactic Source-Level Structural Recursion Predicates.
--
-- Defines an independent, purely syntactic characterization of structurally
-- recursive definitions directly over scoped Agda Core syntax, with ZERO
-- references to `StructRecGraph`, `CallEdge`, `CallMat`, `collectAllDefCalls`,
-- `checkWfTermination`, or `verify`:
--
--   1. `SourceRecCall`: classifies a call `h args` as either an axiom, a call
--      to a lower stratum (`ord h < ord caller`), or an intra-stratum recursive
--      call (`ord h == ord caller`) whose `(decArg h)`-th argument exists,
--      lies within `funArity calleeBody`, and satisfies `StrictSubterm ctx als (decArg caller) arg`.
--   2. Mutual syntactic coverage predicates covering all 20 `Term` constructors,
--      `Sort`, `Type`, `TermS`, `List`, `Branches`, `Spine`, `BranchesSpine`,
--      `SourceRecPeel`, `SourceRecDef`, and `SourceRecDefs`.
--   3. Reusable helper lemmas (`idxLt-funArity-peel`, `acyclicDefs-to-sourceRecDefs`)
--      showing that every acyclic signature (`DefinitionDependencies.AcyclicDefinitions`)
--      is a special case of `SourceRecDefs`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
  using (funArity; unAppSpine; unAppsAcc; nameInNat; idxToNat)
open import Agda.Core.Checkers.Termination
  using (isSpineHead; definitionHead; scrutineeVar)
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons)
import Agda.Core.Metatheory.DefinitionDependencies
import Agda.Core.Metatheory.SourceStructuralDescent
import Agda.Core.Metatheory.CaseStructuralDescent

module Agda.Core.Metatheory.SourceStructuralRecursion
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

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name
  @0 d  : NameData
  @0 cs : RScope (NameDataCon d)

------------------------------------------------------------------------
-- 1. Pure syntactic helpers (`nthTerm`, `isLam`)

nthTerm : Index → List (Term α) → Maybe (Term α)
nthTerm _       []       = Nothing
nthTerm Zero    (a ∷ _)  = Just a
nthTerm (Suc i) (_ ∷ as) = nthTerm i as

isLam : Term α → Bool
isLam (TLam _ _) = True
isLam _          = False

------------------------------------------------------------------------
-- 2. Source-level call classification (`SourceRecCall`)

data SourceRecCall (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
    (ctx : DescentCtx α) (als : List (SourcePatAlias α))
    (h : NameIn defScope) (args : List (Term α)) : Set where
  srcCallAxiom :
    snd (sigDefs sig h) ≡ AxiomDef →
    SourceRecCall ord decArg caller ctx als h args
  srcCallLower :
    (ord (nameInNat h) < ord caller) ≡ True →
    SourceRecCall ord decArg caller ctx als h args
  srcCallRec :
    ∀ {calleeBody : Term mempty} {arg : Term α} →
    snd (sigDefs sig h) ≡ FunctionDef calleeBody →
    (ord (nameInNat h) == ord caller) ≡ True →
    idxLt (decArg (nameInNat h)) (funArity calleeBody) ≡ True →
    nthTerm (decArg (nameInNat h)) args ≡ Just arg →
    StrictSubterm ctx als (decArg caller) arg →
    SourceRecCall ord decArg caller ctx als h args

------------------------------------------------------------------------
-- 3. Mutual source-level structural recursion predicates (all 20 `Term` forms)

data SourceRecTerm (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} → DescentCtx α → List (SourcePatAlias α) → Term α → Set

data SourceRecSort (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} → DescentCtx α → List (SourcePatAlias α) → Sort α → Set

data SourceRecType (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} → DescentCtx α → List (SourcePatAlias α) → Type α → Set

data SourceRecTermS (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} {@0 rβ : RScope Name} → DescentCtx α → List (SourcePatAlias α) → TermS α rβ → Set

data SourceRecList (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} → DescentCtx α → List (SourcePatAlias α) → List (Term α) → Set

data SourceRecBranches (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} {d : NameData} {@0 cs : RScope (NameDataCon d)} →
    DescentCtx α → List (SourcePatAlias α) → DescentStatus → Maybe (NameIn α) → Branches α d cs → Set

data SourceRecSpine (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} → DescentCtx α → List (SourcePatAlias α) → List DescentStatus → Term α → Set

data SourceRecBranchesSpine (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
  : {@0 α : Scope Name} {d : NameData} {@0 cs : RScope (NameDataCon d)} →
    DescentCtx α → List (SourcePatAlias α) → DescentStatus → Maybe (NameIn α) →
    List DescentStatus → Branches α d cs → Set

data SourceRecApp (ord : DefOrder) (decArg : Nat → Index) (caller : Nat)
    (ctx : DescentCtx α) (als : List (SourcePatAlias α))
    (u v : Term α) : Term α × List (Term α) → Set where
  sraDef : ∀ {h args} →
           SourceRecCall ord decArg caller ctx als h args →
           SourceRecList ord decArg caller ctx als args →
           SourceRecApp ord decArg caller ctx als u v (TDef h , args)
  sraSpine : ∀ {hd args} →
             definitionHead hd ≡ Nothing →
             isSpineHead hd ≡ True →
             SourceRecList ord decArg caller ctx als args →
             SourceRecSpine ord decArg caller ctx als (map (statusOfTerm ctx als) args) hd →
             SourceRecApp ord decArg caller ctx als u v (hd , args)
  sraOther : ∀ {hd args} →
             definitionHead hd ≡ Nothing →
             isSpineHead hd ≡ False →
             SourceRecTerm ord decArg caller ctx als u →
             SourceRecTerm ord decArg caller ctx als v →
             SourceRecApp ord decArg caller ctx als u v (hd , args)

data SourceRecSort ord decArg caller where
  srsTyp     : ∀ {ctx : DescentCtx α} {als l} → SourceRecTerm ord decArg caller ctx als l → SourceRecSort ord decArg caller ctx als (STyp l)
  srsProp    : ∀ {ctx : DescentCtx α} {als l} → SourceRecTerm ord decArg caller ctx als l → SourceRecSort ord decArg caller ctx als (SProp l)
  srsSSet    : ∀ {ctx : DescentCtx α} {als l} → SourceRecTerm ord decArg caller ctx als l → SourceRecSort ord decArg caller ctx als (SSSet l)
  srsInf     : ∀ {ctx : DescentCtx α} {als n} → SourceRecSort ord decArg caller ctx als (SInf n)
  srsPropInf : ∀ {ctx : DescentCtx α} {als n} → SourceRecSort ord decArg caller ctx als (SPropInf n)
  srsSSetInf : ∀ {ctx : DescentCtx α} {als n} → SourceRecSort ord decArg caller ctx als (SSSetInf n)

data SourceRecType ord decArg caller where
  srtEl : ∀ {ctx : DescentCtx α} {als s u} →
          SourceRecSort ord decArg caller ctx als s →
          SourceRecTerm ord decArg caller ctx als u →
          SourceRecType ord decArg caller ctx als (El s u)

data SourceRecTermS ord decArg caller where
  srtsNil  : ∀ {ctx : DescentCtx α} {als} → SourceRecTermS ord decArg caller ctx als TSNil
  srtsCons : ∀ {ctx : DescentCtx α} {als} {@0 y : Name} {@0 ys : RScope Name} {u : Term α} {us : TermS α ys} →
             SourceRecTerm ord decArg caller ctx als u →
             SourceRecTermS ord decArg caller ctx als us →
             SourceRecTermS ord decArg caller ctx als (TSCons {x = y} u us)

data SourceRecList ord decArg caller where
  srlNil  : ∀ {ctx : DescentCtx α} {als} → SourceRecList ord decArg caller ctx als []
  srlCons : ∀ {ctx : DescentCtx α} {als u us} →
            SourceRecTerm ord decArg caller ctx als u →
            SourceRecList ord decArg caller ctx als us →
            SourceRecList ord decArg caller ctx als (u ∷ us)

data SourceRecBranches ord decArg caller where
  srbsNil    : ∀ {ctx : DescentCtx α} {d : NameData} {als dSt msc} →
               SourceRecBranches ord decArg caller ctx als dSt msc (BsNil {d = d})
  srbsBranch : ∀ {ctx : DescentCtx α} {als dSt msc} {d : NameData} {c : NameDataCon d} {cs : RScope (NameDataCon d)}
                 {r : Singleton (dataFieldScope c)} {rhs : Term (α ◂▸ dataFieldScope c)} {rest : Branches α d cs} →
               SourceRecTerm ord decArg caller (extendDCR r dSt ctx) (branchAliases d c r msc als) rhs →
               SourceRecBranches ord decArg caller ctx als dSt msc rest →
               SourceRecBranches ord decArg caller ctx als dSt msc (BsCons (BBranch (sing c) r rhs) rest)
  srbsAbsurd : ∀ {ctx : DescentCtx α} {als dSt msc} {d : NameData} {c : NameDataCon d} {cs : RScope (NameDataCon d)}
                 {r : Singleton (dataFieldScope c)} {rest : Branches α d cs} →
               SourceRecBranches ord decArg caller ctx als dSt msc rest →
               SourceRecBranches ord decArg caller ctx als dSt msc (BsCons (BAbsurd (sing c) r) rest)

data SourceRecBranchesSpine ord decArg caller where
  srbssNil    : ∀ {ctx : DescentCtx α} {d : NameData} {als dSt msc argSts} →
                SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts (BsNil {d = d})
  srbssBranch : ∀ {ctx : DescentCtx α} {als dSt msc argSts} {d : NameData} {c : NameDataCon d} {cs : RScope (NameDataCon d)}
                  {r : Singleton (dataFieldScope c)} {rhs : Term (α ◂▸ dataFieldScope c)} {rest : Branches α d cs} →
                SourceRecSpine ord decArg caller (extendDCR r dSt ctx) (branchAliases d c r msc als) argSts rhs →
                SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts rest →
                SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts (BsCons (BBranch (sing c) r rhs) rest)
  srbssAbsurd : ∀ {ctx : DescentCtx α} {als dSt msc argSts} {d : NameData} {c : NameDataCon d} {cs : RScope (NameDataCon d)}
                  {r : Singleton (dataFieldScope c)} {rest : Branches α d cs} →
                SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts rest →
                SourceRecBranchesSpine ord decArg caller ctx als dSt msc argSts (BsCons (BAbsurd (sing c) r) rest)

data SourceRecSpine ord decArg caller where
  srspNil  : ∀ {ctx : DescentCtx α} {als t} →
             SourceRecTerm ord decArg caller ctx als t →
             SourceRecSpine ord decArg caller ctx als [] t
  srspLam  : ∀ {ctx : DescentCtx α} {als st sts x body} →
             SourceRecSpine ord decArg caller (DCExtend {x = x} st ctx)
               (weakenSourcePatAliases (subBindDrop subRefl) als) sts body →
             SourceRecSpine ord decArg caller ctx als (st ∷ sts) (TLam x body)
  srspAnn  : ∀ {ctx : DescentCtx α} {als st sts u a} →
             SourceRecSpine ord decArg caller ctx als (st ∷ sts) u →
             SourceRecType ord decArg caller ctx als a →
             SourceRecSpine ord decArg caller ctx als (st ∷ sts) (TAnn u a)
  srspLet  : ∀ {ctx : DescentCtx α} {als st sts x u v} →
             SourceRecTerm ord decArg caller ctx als u →
             SourceRecSpine ord decArg caller (DCExtend {x = x} (statusOfTerm ctx als u) ctx)
               (weakenSourcePatAliases (subBindDrop subRefl) als) (st ∷ sts) v →
             SourceRecSpine ord decArg caller ctx als (st ∷ sts) (TLet x u v)
  srspCase : ∀ {ctx : DescentCtx α} {als st sts} {d : NameData} {@0 y : Name} {r : Singleton (dataIxScope d)} {u bs m} →
             (scrutineeVar u ≡ Nothing → SourceRecTerm ord decArg caller ctx als u) →
             SourceRecType ord decArg caller
               (DCExtend {x = y} DSUnknown (extendDCR r DSUnknown ctx))
               (weakenSourcePatAliases (subBindDrop (subExtScope r subRefl)) als) m →
             SourceRecBranchesSpine ord decArg caller ctx als
               (descentStep (statusOfTerm ctx als u)) (scrutineeVar u) (st ∷ sts) bs →
             SourceRecSpine ord decArg caller ctx als (st ∷ sts) (TCase {x = y} d r u bs m)
  srspOther : ∀ {ctx : DescentCtx α} {als st sts t} →
              isSpineHead t ≡ False →
              SourceRecTerm ord decArg caller ctx als t →
              SourceRecSpine ord decArg caller ctx als (st ∷ sts) t

data SourceRecTerm ord decArg caller where
  srtVar     : ∀ {ctx : DescentCtx α} {als v} → SourceRecTerm ord decArg caller ctx als (TVar v)
  srtDef     : ∀ {ctx : DescentCtx α} {als h} →
               SourceRecCall ord decArg caller ctx als h [] →
               SourceRecTerm ord decArg caller ctx als (TDef h)
  srtData    : ∀ {ctx : DescentCtx α} {als d ps is} →
               SourceRecTermS ord decArg caller ctx als ps →
               SourceRecTermS ord decArg caller ctx als is →
               SourceRecTerm ord decArg caller ctx als (TData d ps is)
  srtRec     : ∀ {ctx : DescentCtx α} {als rn ps} →
               SourceRecTermS ord decArg caller ctx als ps →
               SourceRecTerm ord decArg caller ctx als (TRec rn ps)
  srtDataCon : ∀ {ctx : DescentCtx α} {als d} {c : NameDataCon d} {us} →
               SourceRecTermS ord decArg caller ctx als us →
               SourceRecTerm ord decArg caller ctx als (TDataCon c us)
  srtRecCon  : ∀ {ctx : DescentCtx α} {als rn us} →
               SourceRecTermS ord decArg caller ctx als us →
               SourceRecTerm ord decArg caller ctx als (TRecCon rn us)
  srtLam     : ∀ {ctx : DescentCtx α} {als x body} →
               SourceRecTerm ord decArg caller (DCExtend {x = x} DSUnknown ctx)
                 (weakenSourcePatAliases (subBindDrop subRefl) als) body →
               SourceRecTerm ord decArg caller ctx als (TLam x body)
  srtApp     : ∀ {ctx : DescentCtx α} {als u v} →
               SourceRecApp ord decArg caller ctx als u v (unAppSpine (TApp u v)) →
               SourceRecTerm ord decArg caller ctx als (TApp u v)
  srtProj    : ∀ {ctx : DescentCtx α} {als rn u p} →
               SourceRecTerm ord decArg caller ctx als u →
               SourceRecTerm ord decArg caller ctx als (TProj {rn = rn} u p)
  srtCase    : ∀ {ctx : DescentCtx α} {als} {d : NameData} {@0 y : Name} {r : Singleton (dataIxScope d)} {u bs m} →
               (scrutineeVar u ≡ Nothing → SourceRecTerm ord decArg caller ctx als u) →
               SourceRecType ord decArg caller
                 (DCExtend {x = y} DSUnknown (extendDCR r DSUnknown ctx))
                 (weakenSourcePatAliases (subBindDrop (subExtScope r subRefl)) als) m →
               SourceRecBranches ord decArg caller ctx als
                 (descentStep (statusOfTerm ctx als u)) (scrutineeVar u) bs →
               SourceRecTerm ord decArg caller ctx als (TCase {x = y} d r u bs m)
  srtPi      : ∀ {ctx : DescentCtx α} {als q x a b} →
               SourceRecType ord decArg caller ctx als a →
               SourceRecType ord decArg caller (DCExtend {x = x} DSUnknown ctx)
                 (weakenSourcePatAliases (subBindDrop subRefl) als) b →
               SourceRecTerm ord decArg caller ctx als (TPi q x a b)
  srtSort    : ∀ {ctx : DescentCtx α} {als s} →
               SourceRecSort ord decArg caller ctx als s →
               SourceRecTerm ord decArg caller ctx als (TSort s)
  srtLevel   : ∀ {ctx : DescentCtx α} {als} → SourceRecTerm ord decArg caller ctx als TLevel
  srtLZero   : ∀ {ctx : DescentCtx α} {als} → SourceRecTerm ord decArg caller ctx als TLZero
  srtLSuc    : ∀ {ctx : DescentCtx α} {als u} →
               SourceRecTerm ord decArg caller ctx als u →
               SourceRecTerm ord decArg caller ctx als (TLSuc u)
  srtLMax    : ∀ {ctx : DescentCtx α} {als u v} →
               SourceRecTerm ord decArg caller ctx als u →
               SourceRecTerm ord decArg caller ctx als v →
               SourceRecTerm ord decArg caller ctx als (TLMax u v)
  srtPrimTy  : ∀ {ctx : DescentCtx α} {als pt} → SourceRecTerm ord decArg caller ctx als (TPrimTy pt)
  srtLit     : ∀ {ctx : DescentCtx α} {als l} → SourceRecTerm ord decArg caller ctx als (TLit l)
  srtLet     : ∀ {ctx : DescentCtx α} {als x u v} →
               SourceRecTerm ord decArg caller ctx als u →
               SourceRecTerm ord decArg caller (DCExtend {x = x} (statusOfTerm ctx als u) ctx)
                 (weakenSourcePatAliases (subBindDrop subRefl) als) v →
               SourceRecTerm ord decArg caller ctx als (TLet x u v)
  srtAnn     : ∀ {ctx : DescentCtx α} {als u a} →
               SourceRecTerm ord decArg caller ctx als u →
               SourceRecType ord decArg caller ctx als a →
               SourceRecTerm ord decArg caller ctx als (TAnn u a)

------------------------------------------------------------------------
-- 4. Peeled function body, definition, and whole-signature predicates

data SourceRecPeel (ord : DefOrder) (decArg : Nat → Index) (caller : Nat) (totalAr : Index)
    : {@0 α : Scope Name} → Index → DescentCtx α → Term α → Set where
  srpLam  : ∀ {cur x} {ctx : DescentCtx α} {body : Term (α ▸ x)} →
            idxLt cur totalAr ≡ True →
            SourceRecPeel ord decArg caller totalAr (Suc cur) (DCExtend {x = x} (DSParam cur) ctx) body →
            SourceRecPeel ord decArg caller totalAr cur ctx (TLam x body)
  srpBody : ∀ {cur} {ctx : DescentCtx α} {body : Term α} →
            isLam body ≡ False →
            SourceRecTerm ord decArg caller ctx [] body →
            SourceRecPeel ord decArg caller totalAr cur ctx body

data SourceRecDef (ord : DefOrder) (decArg : Nat → Index) (f : NameIn defScope) : Set where
  srdAxiom : snd (sigDefs sig f) ≡ AxiomDef →
             SourceRecDef ord decArg f
  srdFun   : ∀ {body : Term mempty} →
             snd (sigDefs sig f) ≡ FunctionDef body →
             SourceRecPeel ord decArg (nameInNat f) (funArity body) Zero DCEmpty body →
             SourceRecDef ord decArg f

@0 SourceRecDefs : DefOrder → (Nat → Index) → Set
SourceRecDefs ord decArg = ∀ (f : NameIn defScope) → SourceRecDef ord decArg f

------------------------------------------------------------------------
-- 5. Backward compatibility: every `AcyclicDefinitions ord` is a `SourceRecDefs`!

private
  addIdx' : Index → Index → Index
  addIdx' Zero    n = n
  addIdx' (Suc c) n = Suc (addIdx' c n)

  @0 addIdx'-sucR : ∀ c n → addIdx' c (Suc n) ≡ Suc (addIdx' c n)
  addIdx'-sucR Zero    _ = refl
  addIdx'-sucR (Suc c) n = cong Suc (addIdx'-sucR c n)

  @0 idxLt-addIdx' : ∀ c n → idxLt c (addIdx' c (Suc n)) ≡ True
  idxLt-addIdx' Zero    _ = refl
  idxLt-addIdx' (Suc c) n = idxLt-addIdx' c n

  @0 cro-to-srt     : ∀ {ord decArg caller} {ctx : DescentCtx α} {als} {t : Term α} →
                      CallsRespectOrder ord caller t → SourceRecTerm ord decArg caller ctx als t
  @0 cro-to-srs     : ∀ {ord decArg caller} {ctx : DescentCtx α} {als} {s : Sort α} →
                      SortCallsRespectOrder ord caller s → SourceRecSort ord decArg caller ctx als s
  @0 cro-to-srty    : ∀ {ord decArg caller} {ctx : DescentCtx α} {als} {a : Type α} →
                      TypeCallsRespectOrder ord caller a → SourceRecType ord decArg caller ctx als a
  @0 cro-to-srts    : ∀ {ord decArg caller} {ctx : DescentCtx α} {als} {us : TermS α rβ} →
                      TermSCallsRespectOrder ord caller us → SourceRecTermS ord decArg caller ctx als us
  @0 cro-to-srbs    : ∀ {ord decArg caller} {ctx : DescentCtx α} {als dSt msc} {bs : Branches α d cs} →
                      BranchesCallsRespectOrder ord caller bs → SourceRecBranches ord decArg caller ctx als dSt msc bs
  @0 cro-to-srsp    : ∀ {ord decArg caller} {ctx : DescentCtx α} {als sts} {t : Term α} →
                      CallsRespectOrder ord caller t → SourceRecSpine ord decArg caller ctx als sts t
  @0 cro-to-srbss   : ∀ {ord decArg caller} {ctx : DescentCtx α} {als dSt msc sts} {bs : Branches α d cs} →
                      BranchesCallsRespectOrder ord caller bs → SourceRecBranchesSpine ord decArg caller ctx als dSt msc sts bs

  cro-to-srs (scroTyp h)  = srsTyp (cro-to-srt h)
  cro-to-srs (scroProp h) = srsProp (cro-to-srt h)
  cro-to-srs (scroSSet h) = srsSSet (cro-to-srt h)
  cro-to-srs scroInf      = srsInf
  cro-to-srs scroPropInf  = srsPropInf
  cro-to-srs scroSSetInf  = srsSSetInf

  @0 tro-to-call : ∀ {ord decArg caller} {ctx : DescentCtx α} {als h args} →
                   TargetRespectsOrder ord caller h → SourceRecCall ord decArg caller ctx als h args
  tro-to-call {h = h} ht with snd (sigDefs sig h) in eq
  ... | AxiomDef         = srcCallAxiom eq
  ... | FunctionDef body = srcCallLower (ht body refl)

  cro-to-srty (tcroEl hs hu) = srtEl (cro-to-srs hs) (cro-to-srt hu)

  cro-to-srts tscroNil         = srtsNil
  cro-to-srts (tscroCons h ts) = srtsCons (cro-to-srt h) (cro-to-srts ts)

  cro-to-srbs bscroNil = srbsNil
  cro-to-srbs (bscroCons (bcroBranch h) rest) = srbsBranch (cro-to-srt h) (cro-to-srbs rest)
  cro-to-srbs (bscroCons bcroAbsurd rest)     = srbsAbsurd (cro-to-srbs rest)

  cro-to-srbss bscroNil = srbssNil
  cro-to-srbss (bscroCons (bcroBranch h) rest) = srbssBranch (cro-to-srsp h) (cro-to-srbss rest)
  cro-to-srbss (bscroCons bcroAbsurd rest)     = srbssAbsurd (cro-to-srbss rest)

  cro-to-srsp {sts = []} h = srspNil (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} (croLam h) = srspLam (cro-to-srsp h)
  cro-to-srsp {sts = _ ∷ _} (croAnn hu ha) = srspAnn (cro-to-srsp hu) (cro-to-srty ha)
  cro-to-srsp {sts = _ ∷ _} (croLet hu hv) = srspLet (cro-to-srt hu) (cro-to-srsp hv)
  cro-to-srsp {sts = _ ∷ _} (croCase hu hbs hm) = srspCase (λ _ → cro-to-srt hu) (cro-to-srty hm) (cro-to-srbss hbs)
  cro-to-srsp {sts = _ ∷ _} h@(croVar)           = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croDef _)         = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croData _ _)      = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croRec _)         = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croDataCon _)     = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croRecCon _)      = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croApp _ _)       = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croProj _)        = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croPi _ _)        = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croSort _)        = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@croLevel           = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@croLZero           = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croLSuc _)        = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@(croLMax _ _)      = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@croPrimTy          = srspOther refl (cro-to-srt h)
  cro-to-srsp {sts = _ ∷ _} h@croLit             = srspOther refl (cro-to-srt h)

  cro-to-srt croVar             = srtVar
  cro-to-srt (croDef h)         = srtDef (tro-to-call h)
  cro-to-srt (croData hp hi)    = srtData (cro-to-srts hp) (cro-to-srts hi)
  cro-to-srt (croRec hp)        = srtRec (cro-to-srts hp)
  cro-to-srt (croDataCon hu)    = srtDataCon (cro-to-srts hu)
  cro-to-srt (croRecCon hu)     = srtRecCon (cro-to-srts hu)
  cro-to-srt (croLam hb)        = srtLam (cro-to-srt hb)
  cro-to-srt {ord = ord} {decArg = decArg} {caller = caller} {ctx = ctx} {als = als} (croApp {u = u} {v = v} hu hv) =
    srtApp (goAcc u hu (v ∷ []) (srlCons (cro-to-srt hv) srlNil))
    where
      @0 goAcc : (w : Term _) → CallsRespectOrder ord caller w →
                 (acc : List (Term _)) → SourceRecList ord decArg caller ctx als acc →
                 SourceRecApp ord decArg caller ctx als u v (unAppsAcc w acc)
      goAcc (TApp w1 w2) (croApp hw1 hw2) acc hacc =
        goAcc w1 hw1 (w2 ∷ acc) (srlCons (cro-to-srt hw2) hacc)
      goAcc (TDef h) (croDef hlt) acc hacc =
        sraDef (tro-to-call hlt) hacc
      goAcc w@(TLam _ _)        hw acc hacc = sraSpine refl refl hacc (cro-to-srsp hw)
      goAcc w@(TCase _ _ _ _ _) hw acc hacc = sraSpine refl refl hacc (cro-to-srsp hw)
      goAcc w@(TAnn _ _)        hw acc hacc = sraSpine refl refl hacc (cro-to-srsp hw)
      goAcc w@(TLet _ _ _)      hw acc hacc = sraSpine refl refl hacc (cro-to-srsp hw)
      goAcc (TVar _)         _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TData _ _ _)    _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TRec _ _)       _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TDataCon _ _)   _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TRecCon _ _)    _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TProj _ _)      _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TPi _ _ _ _)    _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TSort _)        _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc TLevel           _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc TLZero           _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TLSuc _)        _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TLMax _ _)      _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TPrimTy _)      _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
      goAcc (TLit _)         _ _ _ = sraOther refl refl (cro-to-srt hu) (cro-to-srt hv)
  cro-to-srt (croProj hu)       = srtProj (cro-to-srt hu)
  cro-to-srt (croCase hu hbs hm) = srtCase (λ _ → cro-to-srt hu) (cro-to-srty hm) (cro-to-srbs hbs)
  cro-to-srt (croPi ha hb)      = srtPi (cro-to-srty ha) (cro-to-srty hb)
  cro-to-srt (croSort hs)       = srtSort (cro-to-srs hs)
  cro-to-srt croLevel           = srtLevel
  cro-to-srt croLZero           = srtLZero
  cro-to-srt (croLSuc hu)       = srtLSuc (cro-to-srt hu)
  cro-to-srt (croLMax hu hv)    = srtLMax (cro-to-srt hu) (cro-to-srt hv)
  cro-to-srt croPrimTy          = srtPrimTy
  cro-to-srt croLit             = srtLit
  cro-to-srt (croLet hu hv)     = srtLet (cro-to-srt hu) (cro-to-srt hv)
  cro-to-srt (croAnn hu ha)     = srtAnn (cro-to-srt hu) (cro-to-srty ha)

  @0 cro-to-peel :
    ∀ {ord decArg caller} (cur : Index) {ctx : DescentCtx α} (body : Term α) →
    CallsRespectOrder ord caller body →
    SourceRecPeel ord decArg caller (addIdx' cur (funArity body)) cur ctx body
  cro-to-peel cur (TLam x body) (croLam h) =
    srpLam (idxLt-addIdx' cur (funArity body))
      (transport (λ n → SourceRecPeel _ _ _ n (Suc cur) _ body)
                 (sym (addIdx'-sucR cur (funArity body)))
                 (cro-to-peel (Suc cur) body h))
  cro-to-peel cur body@(TVar _)          h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TDef _)          h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TData _ _ _)     h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TRec _ _)        h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TDataCon _ _)    h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TRecCon _ _)     h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TApp _ _)        h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TProj _ _)       h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TCase _ _ _ _ _) h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TPi _ _ _ _)     h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TSort _)         h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@TLevel            h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@TLZero            h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TLSuc _)         h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TLMax _ _)       h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TPrimTy _)       h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TLit _)          h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TLet _ _ _)      h = srpBody refl (cro-to-srt h)
  cro-to-peel cur body@(TAnn _ _)        h = srpBody refl (cro-to-srt h)

@0 acyclicDefs-to-sourceRecDefs :
  ∀ {ord : DefOrder} (decArg : Nat → Index) →
  AcyclicDefinitions ord →
  SourceRecDefs ord decArg
acyclicDefs-to-sourceRecDefs decArg hAcy f with snd (sigDefs sig f) in eq
... | AxiomDef         = srdAxiom eq
... | FunctionDef body = srdFun eq (cro-to-peel Zero body (hAcy f body eq))
