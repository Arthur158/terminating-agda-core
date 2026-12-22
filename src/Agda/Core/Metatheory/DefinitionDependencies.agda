{-# OPTIONS --erasure #-}

-- | Independent function dependency ordering for termination completeness (C03 Section 11).
--
-- Defines an independent structural predicate `CallsRespectOrder ord caller t`
-- (and `AcyclicDefinitions ord`) stating that every `FunctionDef` target `h`
-- referenced anywhere in `t` satisfies `ord (nameInNat h) < ord caller`.
--
-- Key properties:
--   - Supports arbitrary declaration order (any `ord : Nat → Nat`).
--   - Covers ALL 20 `Term` constructors (variables, defs, datatypes, records,
--     constructors, lambdas, applications, projections, cases/branches, Pis,
--     sorts, levels, primitives, literals, lets, annotations).
--   - Distinguishes `FunctionDef` calls from `AxiomDef` references (axioms
--     impose no order constraint, matching `addHeadCall`).
--   - Preserved under spine decomposition (`unAppsAcc-respectsOrder` /
--     `unAppSpine-respectsOrder`).
--   - Strictly generalizes C02's `NoFunCallsTerm` (`noFunCalls-respectsOrder`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.PositivityRelaxation using (AllList; allNil; allCons)
import Agda.Core.Metatheory.AcyclicTerminationCompleteness

module Agda.Core.Metatheory.DefinitionDependencies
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

open Agda.Core.Metatheory.AcyclicTerminationCompleteness rs sig

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Independent definition ordering & structural call-order predicates

DefOrder : Set
DefOrder = Nat → Nat

-- A target definition `h` respects `ord` from `caller` if whenever `h` is a
-- `FunctionDef`, `ord (nameInNat h) < ord caller` holds. Axioms are always allowed.
@0 TargetRespectsOrder : DefOrder → Nat → NameIn defScope → Set
TargetRespectsOrder ord caller h =
  ∀ body → getDefinition sig h ≡ FunctionDef body → (ord (nameInNat h) < ord caller) ≡ True

-- Mutually inductive structural predicate covering all 20 Term constructors.
data CallsRespectOrder     (ord : DefOrder) (caller : Nat) : {@0 α : Scope Name} → Term α → Set
data SortCallsRespectOrder (ord : DefOrder) (caller : Nat) : {@0 α : Scope Name} → Sort α → Set
data TypeCallsRespectOrder (ord : DefOrder) (caller : Nat) : {@0 α : Scope Name} → Type α → Set
data TermSCallsRespectOrder (ord : DefOrder) (caller : Nat) : {@0 α : Scope Name} {@0 rβ : RScope Name} → TermS α rβ → Set
data BranchCallsRespectOrder (ord : DefOrder) (caller : Nat) {@0 α : Scope Name} {@0 d : NameData} : {@0 c : NameDataCon d} → Branch α c → Set
data BranchesCallsRespectOrder (ord : DefOrder) (caller : Nat) {@0 α : Scope Name} {@0 d : NameData} : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set

data CallsRespectOrder ord caller where
  croVar     : ∀ {y} → CallsRespectOrder ord caller (TVar {α = α} y)
  croDef     : ∀ {h} → TargetRespectsOrder ord caller h → CallsRespectOrder ord caller (TDef {α = α} h)
  croData    : ∀ {d ps is} → TermSCallsRespectOrder ord caller ps → TermSCallsRespectOrder ord caller is → CallsRespectOrder ord caller (TData {α = α} d ps is)
  croRec     : ∀ {rn ps} → TermSCallsRespectOrder ord caller ps → CallsRespectOrder ord caller (TRec {α = α} rn ps)
  croDataCon : ∀ {d} {c : NameDataCon d} {us} → TermSCallsRespectOrder ord caller us → CallsRespectOrder ord caller (TDataCon {α = α} c us)
  croRecCon  : ∀ {rn us} → TermSCallsRespectOrder ord caller us → CallsRespectOrder ord caller (TRecCon {α = α} rn us)
  croLam     : ∀ {x b} → CallsRespectOrder ord caller b → CallsRespectOrder ord caller (TLam {α = α} x b)
  croApp     : ∀ {u v} → CallsRespectOrder ord caller u → CallsRespectOrder ord caller v → CallsRespectOrder ord caller (TApp {α = α} u v)
  croProj    : ∀ {rn u f} → CallsRespectOrder ord caller u → CallsRespectOrder ord caller (TProj {α = α} {rn = rn} u f)
  croCase    : ∀ {d x r u bs m} → CallsRespectOrder ord caller u → BranchesCallsRespectOrder ord caller bs → TypeCallsRespectOrder ord caller m → CallsRespectOrder ord caller (TCase {α = α} {x = x} d r u bs m)
  croPi      : ∀ {q x a b} → TypeCallsRespectOrder ord caller a → TypeCallsRespectOrder ord caller b → CallsRespectOrder ord caller (TPi {α = α} q x a b)
  croSort    : ∀ {s} → SortCallsRespectOrder ord caller s → CallsRespectOrder ord caller (TSort {α = α} s)
  croLevel   : CallsRespectOrder ord caller (TLevel {α = α})
  croLZero   : CallsRespectOrder ord caller (TLZero {α = α})
  croLSuc    : ∀ {u} → CallsRespectOrder ord caller u → CallsRespectOrder ord caller (TLSuc {α = α} u)
  croLMax    : ∀ {u v} → CallsRespectOrder ord caller u → CallsRespectOrder ord caller v → CallsRespectOrder ord caller (TLMax {α = α} u v)
  croPrimTy  : ∀ {pt} → CallsRespectOrder ord caller (TPrimTy {α = α} pt)
  croLit     : ∀ {l} → CallsRespectOrder ord caller (TLit {α = α} l)
  croLet     : ∀ {x u v} → CallsRespectOrder ord caller u → CallsRespectOrder ord caller v → CallsRespectOrder ord caller (TLet {α = α} x u v)
  croAnn     : ∀ {u a} → CallsRespectOrder ord caller u → TypeCallsRespectOrder ord caller a → CallsRespectOrder ord caller (TAnn {α = α} u a)

data SortCallsRespectOrder ord caller where
  scroTyp     : ∀ {l} → CallsRespectOrder ord caller l → SortCallsRespectOrder ord caller (STyp {α = α} l)
  scroProp    : ∀ {l} → CallsRespectOrder ord caller l → SortCallsRespectOrder ord caller (SProp {α = α} l)
  scroSSet    : ∀ {l} → CallsRespectOrder ord caller l → SortCallsRespectOrder ord caller (SSSet {α = α} l)
  scroInf     : ∀ {n} → SortCallsRespectOrder ord caller (SInf {α = α} n)
  scroPropInf : ∀ {n} → SortCallsRespectOrder ord caller (SPropInf {α = α} n)
  scroSSetInf : ∀ {n} → SortCallsRespectOrder ord caller (SSSetInf {α = α} n)

data TypeCallsRespectOrder ord caller where
  tcroEl : ∀ {s u} → SortCallsRespectOrder ord caller s → CallsRespectOrder ord caller u → TypeCallsRespectOrder ord caller (El {α = α} s u)

data TermSCallsRespectOrder ord caller where
  tscroNil  : TermSCallsRespectOrder ord caller (TSNil {α = α})
  tscroCons : ∀ {@0 rβ} {x u} {us : TermS α rβ} → CallsRespectOrder ord caller u → TermSCallsRespectOrder ord caller us → TermSCallsRespectOrder ord caller (TSCons {α = α} {x = x} u us)

data BranchCallsRespectOrder ord caller {α} {d} where
  bcroBranch : ∀ {c : NameDataCon d} {r rhs} → CallsRespectOrder ord caller rhs → BranchCallsRespectOrder ord caller (BBranch {α = α} {d = d} (sing c) r rhs)
  bcroAbsurd : ∀ {c : NameDataCon d} {r} → BranchCallsRespectOrder ord caller (BAbsurd {α = α} {d = d} (sing c) r)

data BranchesCallsRespectOrder ord caller {α} {d} where
  bscroNil  : BranchesCallsRespectOrder ord caller (BsNil {α = α} {d = d})
  bscroCons : ∀ {c : NameDataCon d} {cs} {b : Branch α c} {bs : Branches α d cs} →
              BranchCallsRespectOrder ord caller b →
              BranchesCallsRespectOrder ord caller bs →
              BranchesCallsRespectOrder ord caller (BsCons b bs)

-- Whole-signature acyclicity predicate (completely independent of declaration order!)
@0 AcyclicDefinitions : DefOrder → Set
AcyclicDefinitions ord =
  ∀ (f : NameIn defScope) (body : Term mempty) →
  getDefinition sig f ≡ FunctionDef body →
  CallsRespectOrder ord (nameInNat f) body

------------------------------------------------------------------------
-- 2. Spine decomposition preserves `CallsRespectOrder`

@0 unAppsAcc-respectsOrder :
  ∀ {ord caller} {t : Term α} {acc : List (Term α)} →
  CallsRespectOrder ord caller t →
  AllList (CallsRespectOrder ord caller) acc →
  CallsRespectOrder ord caller (fst (unAppsAcc t acc))
  × AllList (CallsRespectOrder ord caller) (snd (unAppsAcc t acc))
unAppsAcc-respectsOrder (croApp hu hv) hacc =
  unAppsAcc-respectsOrder hu (allCons hv hacc)
unAppsAcc-respectsOrder croVar            hacc = croVar , hacc
unAppsAcc-respectsOrder (croDef h)        hacc = croDef h , hacc
unAppsAcc-respectsOrder (croData h1 h2)   hacc = croData h1 h2 , hacc
unAppsAcc-respectsOrder (croRec h1)       hacc = croRec h1 , hacc
unAppsAcc-respectsOrder (croDataCon h1)   hacc = croDataCon h1 , hacc
unAppsAcc-respectsOrder (croRecCon h1)    hacc = croRecCon h1 , hacc
unAppsAcc-respectsOrder (croLam hb)       hacc = croLam hb , hacc
unAppsAcc-respectsOrder (croProj hu)      hacc = croProj hu , hacc
unAppsAcc-respectsOrder (croCase hu hb hm) hacc = croCase hu hb hm , hacc
unAppsAcc-respectsOrder (croPi ha hb)     hacc = croPi ha hb , hacc
unAppsAcc-respectsOrder (croSort hs)      hacc = croSort hs , hacc
unAppsAcc-respectsOrder croLevel          hacc = croLevel , hacc
unAppsAcc-respectsOrder croLZero          hacc = croLZero , hacc
unAppsAcc-respectsOrder (croLSuc hu)      hacc = croLSuc hu , hacc
unAppsAcc-respectsOrder (croLMax hu hv)   hacc = croLMax hu hv , hacc
unAppsAcc-respectsOrder croPrimTy         hacc = croPrimTy , hacc
unAppsAcc-respectsOrder croLit            hacc = croLit , hacc
unAppsAcc-respectsOrder (croLet hu hv)    hacc = croLet hu hv , hacc
unAppsAcc-respectsOrder (croAnn hu ha)    hacc = croAnn hu ha , hacc

@0 unAppSpine-respectsOrder :
  ∀ {ord caller} {t : Term α} →
  CallsRespectOrder ord caller t →
  CallsRespectOrder ord caller (fst (unAppSpine t))
  × AllList (CallsRespectOrder ord caller) (snd (unAppSpine t))
unAppSpine-respectsOrder ht = unAppsAcc-respectsOrder ht allNil

------------------------------------------------------------------------
-- 3. Compatibility with C02's `NoFunCallsTerm` / `EdgeFreeDef`

@0 noFunCalls-respectsOrder :
  ∀ {ord caller} {t : Term α} →
  NoFunCallsTerm t →
  CallsRespectOrder ord caller t
@0 noFunCallsSort-respectsOrder :
  ∀ {ord caller} {s : Sort α} →
  NoFunCallsSort s →
  SortCallsRespectOrder ord caller s
@0 noFunCallsType-respectsOrder :
  ∀ {ord caller} {a : Type α} →
  NoFunCallsType a →
  TypeCallsRespectOrder ord caller a
@0 noFunCallsTermS-respectsOrder :
  ∀ {ord caller} {us : TermS α rβ} →
  NoFunCallsTermS us →
  TermSCallsRespectOrder ord caller us

noFunCallsSort-respectsOrder (nfcsTyp h)  = scroTyp (noFunCalls-respectsOrder h)
noFunCallsSort-respectsOrder (nfcsProp h) = scroProp (noFunCalls-respectsOrder h)
noFunCallsSort-respectsOrder (nfcsSSet h) = scroSSet (noFunCalls-respectsOrder h)
noFunCallsSort-respectsOrder nfcsInf      = scroInf
noFunCallsSort-respectsOrder nfcsPropInf  = scroPropInf
noFunCallsSort-respectsOrder nfcsSSetInf  = scroSSetInf

noFunCallsType-respectsOrder (nfcyEl hs hu) =
  tcroEl (noFunCallsSort-respectsOrder hs) (noFunCalls-respectsOrder hu)

noFunCallsTermS-respectsOrder nfctsNil          = tscroNil
noFunCallsTermS-respectsOrder (nfctsCons hu hus) =
  tscroCons (noFunCalls-respectsOrder hu) (noFunCallsTermS-respectsOrder hus)

noFunCalls-respectsOrder nfcVar            = croVar
noFunCalls-respectsOrder (nfcData h1 h2)   = croData (noFunCallsTermS-respectsOrder h1) (noFunCallsTermS-respectsOrder h2)
noFunCalls-respectsOrder (nfcRec h1)       = croRec (noFunCallsTermS-respectsOrder h1)
noFunCalls-respectsOrder (nfcDataCon h1)   = croDataCon (noFunCallsTermS-respectsOrder h1)
noFunCalls-respectsOrder (nfcRecCon h1)    = croRecCon (noFunCallsTermS-respectsOrder h1)
noFunCalls-respectsOrder (nfcLam hb)       = croLam (noFunCalls-respectsOrder hb)
noFunCalls-respectsOrder (nfcProj hu)      = croProj (noFunCalls-respectsOrder hu)
noFunCalls-respectsOrder (nfcPi ha hb)     = croPi (noFunCallsType-respectsOrder ha) (noFunCallsType-respectsOrder hb)
noFunCalls-respectsOrder (nfcSort hs)      = croSort (noFunCallsSort-respectsOrder hs)
noFunCalls-respectsOrder nfcLevel          = croLevel
noFunCalls-respectsOrder nfcLZero          = croLZero
noFunCalls-respectsOrder (nfcLSuc hu)      = croLSuc (noFunCalls-respectsOrder hu)
noFunCalls-respectsOrder (nfcLMax hu hv)   = croLMax (noFunCalls-respectsOrder hu) (noFunCalls-respectsOrder hv)
noFunCalls-respectsOrder nfcPrimTy         = croPrimTy
noFunCalls-respectsOrder nfcLit            = croLit
noFunCalls-respectsOrder (nfcLet hu hv)    = croLet (noFunCalls-respectsOrder hu) (noFunCalls-respectsOrder hv)
noFunCalls-respectsOrder (nfcAnn hu ha)    = croAnn (noFunCalls-respectsOrder hu) (noFunCallsType-respectsOrder ha)
