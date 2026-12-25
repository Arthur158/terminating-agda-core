{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw

-- | Part II (P1): Raw Definition Dependency Analysis & Executable Order Checker.
--
-- Develops an independent mathematical account of global definition dependencies
-- directly over raw syntax (`RawTerm`, `RawType`, `RawSort`, `RawBranch`,
-- `RawSignature`), strictly distinguishing local de Bruijn variables (`RVar`)
-- from global definition references (`RDef`), including inside annotation types.
--
-- Provides:
--   1. Inductive relations: `RawCallsRespectOrder`, `RawTypeCallsRespectOrder`,
--      `RawSortCallsRespectOrder`, `RawTermSCallsRespectOrder`,
--      `RawBranchesCallsRespectOrder`, `RawDefsOrdered`, `RawAcyclicDefinitions`.
--   2. Executable (non-`@0`) dependency collector `rawDefinitionDependencies`
--      and executable acyclicity checker `rawCheckAcyclic`.
--   3. Soundness & completeness theorems:
--      * `raw-dependencies-sound` / `raw-dependencies-complete`
--      * `raw-order-check-sound`  / `raw-order-check-complete`
--      * `raw-acyclic-check-sound` / `raw-acyclic-check-complete`
module Agda.Core.Metatheory.RawDefinitionDependencies where

-- =========================================================================
-- 1. Raw Definition Order & Inductive Dependency Relations (ALL Raw Syntax)
-- =========================================================================

RawDefOrder : Set
RawDefOrder = Nat → Nat

data RawSortCallsRespectOrder     (ord : RawDefOrder) (caller : Nat) : RawSort → Set
data RawCallsRespectOrder         (ord : RawDefOrder) (caller : Nat) : RawTerm → Set
data RawTypeCallsRespectOrder     (ord : RawDefOrder) (caller : Nat) : RawType → Set
data RawTermSCallsRespectOrder    (ord : RawDefOrder) (caller : Nat) : List RawTerm → Set
data RawBranchesCallsRespectOrder (ord : RawDefOrder) (caller : Nat) : List RawBranch → Set

data RawSortCallsRespectOrder ord caller where
  rscroTyp     : ∀ {l} → RawCallsRespectOrder ord caller l → RawSortCallsRespectOrder ord caller (RSTyp l)
  rscroProp    : ∀ {l} → RawCallsRespectOrder ord caller l → RawSortCallsRespectOrder ord caller (RSProp l)
  rscroSSet    : ∀ {l} → RawCallsRespectOrder ord caller l → RawSortCallsRespectOrder ord caller (RSSSet l)
  rscroInf     : ∀ {n} → RawSortCallsRespectOrder ord caller (RSInf n)
  rscroPropInf : ∀ {n} → RawSortCallsRespectOrder ord caller (RSPropInf n)
  rscroSSetInf : ∀ {n} → RawSortCallsRespectOrder ord caller (RSSSetInf n)

data RawTypeCallsRespectOrder ord caller where
  rtcroEl : ∀ {s u} → RawSortCallsRespectOrder ord caller s → RawCallsRespectOrder ord caller u →
            RawTypeCallsRespectOrder ord caller (REl s u)

data RawTermSCallsRespectOrder ord caller where
  rtscroNil  : RawTermSCallsRespectOrder ord caller []
  rtscroCons : ∀ {u us} → RawCallsRespectOrder ord caller u → RawTermSCallsRespectOrder ord caller us →
               RawTermSCallsRespectOrder ord caller (u ∷ us)

data RawBranchesCallsRespectOrder ord caller where
  rbscroNil    : RawBranchesCallsRespectOrder ord caller []
  rbscroBranch : ∀ {c body bs} → RawCallsRespectOrder ord caller body →
                 RawBranchesCallsRespectOrder ord caller bs →
                 RawBranchesCallsRespectOrder ord caller (RBBranch c body ∷ bs)
  rbscroAbsurd : ∀ {c bs} → RawBranchesCallsRespectOrder ord caller bs →
                 RawBranchesCallsRespectOrder ord caller (RBAbsurd c ∷ bs)

data RawCallsRespectOrder ord caller where
  rcroVar     : ∀ {i} → RawCallsRespectOrder ord caller (RVar i)
  rcroDef     : ∀ {g} → (ord g < ord caller) ≡ True → RawCallsRespectOrder ord caller (RDef g)
  rcroData    : ∀ {d ps is} → RawTermSCallsRespectOrder ord caller ps →
                RawTermSCallsRespectOrder ord caller is →
                RawCallsRespectOrder ord caller (RData d ps is)
  rcroRec     : ∀ {r ps} → RawTermSCallsRespectOrder ord caller ps →
                RawCallsRespectOrder ord caller (RRec r ps)
  rcroDataCon : ∀ {d c us} → RawTermSCallsRespectOrder ord caller us →
                RawCallsRespectOrder ord caller (RDataCon d c us)
  rcroRecCon  : ∀ {r us} → RawTermSCallsRespectOrder ord caller us →
                RawCallsRespectOrder ord caller (RRecCon r us)
  rcroLam     : ∀ {b} → RawCallsRespectOrder ord caller b →
                RawCallsRespectOrder ord caller (RLam b)
  rcroApp     : ∀ {u v} → RawCallsRespectOrder ord caller u → RawCallsRespectOrder ord caller v →
                RawCallsRespectOrder ord caller (RApp u v)
  rcroProj    : ∀ {r u f} → RawCallsRespectOrder ord caller u →
                RawCallsRespectOrder ord caller (RProj r u f)
  rcroCase    : ∀ {d u bs m} → RawCallsRespectOrder ord caller u →
                RawBranchesCallsRespectOrder ord caller bs →
                RawTypeCallsRespectOrder ord caller m →
                RawCallsRespectOrder ord caller (RCase d u bs m)
  rcroPi      : ∀ {q a b} → RawTypeCallsRespectOrder ord caller a →
                RawTypeCallsRespectOrder ord caller b →
                RawCallsRespectOrder ord caller (RPi q a b)
  rcroSort    : ∀ {s} → RawSortCallsRespectOrder ord caller s →
                RawCallsRespectOrder ord caller (RSort s)
  rcroLevel   : RawCallsRespectOrder ord caller RLevel
  rcroLZero   : RawCallsRespectOrder ord caller RLZero
  rcroLSuc    : ∀ {u} → RawCallsRespectOrder ord caller u →
                RawCallsRespectOrder ord caller (RLSuc u)
  rcroLMax    : ∀ {u v} → RawCallsRespectOrder ord caller u → RawCallsRespectOrder ord caller v →
                RawCallsRespectOrder ord caller (RLMax u v)
  rcroPrimTy  : ∀ {pt} → RawCallsRespectOrder ord caller (RPrimTy pt)
  rcroLit     : ∀ {l} → RawCallsRespectOrder ord caller (RLit l)
  rcroLet     : ∀ {u v} → RawCallsRespectOrder ord caller u → RawCallsRespectOrder ord caller v →
                RawCallsRespectOrder ord caller (RLet u v)
  rcroAnn     : ∀ {u ty} → RawCallsRespectOrder ord caller u →
                RawTypeCallsRespectOrder ord caller ty →
                RawCallsRespectOrder ord caller (RAnn u ty)

data RawSigDefOrdered (ord : RawDefOrder) (caller : Nat) : RawSigDef → Set where
  rsdoAxiom : RawSigDefOrdered ord caller RAxiomDef
  rsdoFun   : ∀ {body} → RawCallsRespectOrder ord caller body →
              RawSigDefOrdered ord caller (RFunctionDef body)

data RawDefsOrdered (ord : RawDefOrder) : Nat → List RawDefEntry → Set where
  rdoNil  : ∀ {idx} → RawDefsOrdered ord idx []
  rdoCons : ∀ {idx nm q ty body ds} →
            RawSigDefOrdered ord idx body →
            RawDefsOrdered ord (suc idx) ds →
            RawDefsOrdered ord idx (MkRawDefEntry nm q ty body ∷ ds)

RawAcyclicDefinitions : RawSignature → RawDefOrder → Set
RawAcyclicDefinitions rs ord = RawDefsOrdered ord 0 (rawDefs rs)

-- =========================================================================
-- 2. Executable (non-`@0`) Dependency Discovery & Acyclicity Checker
-- =========================================================================

rawSortDependencies     : RawSort → List Nat
rawDefinitionDependencies : RawTerm → List Nat
rawTypeDependencies     : RawType → List Nat
rawTermSDependencies    : List RawTerm → List Nat
rawBranchesDependencies : List RawBranch → List Nat

rawSortDependencies (RSTyp l)     = rawDefinitionDependencies l
rawSortDependencies (RSProp l)    = rawDefinitionDependencies l
rawSortDependencies (RSSSet l)    = rawDefinitionDependencies l
rawSortDependencies (RSInf _)     = []
rawSortDependencies (RSPropInf _) = []
rawSortDependencies (RSSSetInf _) = []

rawTypeDependencies (REl s u) = rawSortDependencies s ++ rawDefinitionDependencies u

rawTermSDependencies []       = []
rawTermSDependencies (u ∷ us) = rawDefinitionDependencies u ++ rawTermSDependencies us

rawBranchesDependencies []                  = []
rawBranchesDependencies (RBBranch _ b ∷ bs) = rawDefinitionDependencies b ++ rawBranchesDependencies bs
rawBranchesDependencies (RBAbsurd _ ∷ bs)   = rawBranchesDependencies bs

rawDefinitionDependencies (RVar _)         = []
rawDefinitionDependencies (RDef g)         = g ∷ []
rawDefinitionDependencies (RData _ ps is)  = rawTermSDependencies ps ++ rawTermSDependencies is
rawDefinitionDependencies (RRec _ ps)      = rawTermSDependencies ps
rawDefinitionDependencies (RDataCon _ _ us) = rawTermSDependencies us
rawDefinitionDependencies (RRecCon _ us)   = rawTermSDependencies us
rawDefinitionDependencies (RLam b)         = rawDefinitionDependencies b
rawDefinitionDependencies (RApp u v)       = rawDefinitionDependencies u ++ rawDefinitionDependencies v
rawDefinitionDependencies (RProj _ u _)    = rawDefinitionDependencies u
rawDefinitionDependencies (RCase _ u bs m) =
  rawDefinitionDependencies u ++ (rawBranchesDependencies bs ++ rawTypeDependencies m)
rawDefinitionDependencies (RPi _ a b)      = rawTypeDependencies a ++ rawTypeDependencies b
rawDefinitionDependencies (RSort s)        = rawSortDependencies s
rawDefinitionDependencies RLevel           = []
rawDefinitionDependencies RLZero           = []
rawDefinitionDependencies (RLSuc u)        = rawDefinitionDependencies u
rawDefinitionDependencies (RLMax u v)      = rawDefinitionDependencies u ++ rawDefinitionDependencies v
rawDefinitionDependencies (RPrimTy _)      = []
rawDefinitionDependencies (RLit _)         = []
rawDefinitionDependencies (RLet u v)       = rawDefinitionDependencies u ++ rawDefinitionDependencies v
rawDefinitionDependencies (RAnn u ty)      = rawDefinitionDependencies u ++ rawTypeDependencies ty

allDepsRespect : RawDefOrder → Nat → List Nat → Bool
allDepsRespect _   _      []       = True
allDepsRespect ord caller (g ∷ gs) = (ord g < ord caller) && allDepsRespect ord caller gs

rawCheckOrder : RawDefOrder → Nat → RawTerm → Bool
rawCheckOrder ord caller u = allDepsRespect ord caller (rawDefinitionDependencies u)

rawCheckDefsOrder : RawDefOrder → Nat → List RawDefEntry → Bool
rawCheckDefsOrder _   _   []                                     = True
rawCheckDefsOrder ord idx (MkRawDefEntry _ _ _ RAxiomDef ∷ ds)   = rawCheckDefsOrder ord (suc idx) ds
rawCheckDefsOrder ord idx (MkRawDefEntry _ _ _ (RFunctionDef b) ∷ ds) =
  rawCheckOrder ord idx b && rawCheckDefsOrder ord (suc idx) ds

rawCheckAcyclic : RawSignature → RawDefOrder → Bool
rawCheckAcyclic rs ord = rawCheckDefsOrder ord 0 (rawDefs rs)

-- =========================================================================
-- 3. Soundness & Completeness of Executable Dependency & Order Checking
-- =========================================================================

private
  @0 and-true-split : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
  and-true-split {True}  refl = refl , refl
  and-true-split {False} ()

  @0 and-true-join : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
  and-true-join refl refl = refl

  @0 allDeps-append-split : ∀ (ord : RawDefOrder) (caller : Nat) (xs ys : List Nat) →
    allDepsRespect ord caller (xs ++ ys) ≡ True →
    allDepsRespect ord caller xs ≡ True × allDepsRespect ord caller ys ≡ True
  allDeps-append-split _ _ [] ys eq = refl , eq
  allDeps-append-split ord caller (x ∷ xs) ys eq =
    let h1 , h2 = and-true-split eq
        hxs , hys = allDeps-append-split ord caller xs ys h2
    in and-true-join h1 hxs , hys

  @0 allDeps-append-join : ∀ (ord : RawDefOrder) (caller : Nat) (xs ys : List Nat) →
    allDepsRespect ord caller xs ≡ True →
    allDepsRespect ord caller ys ≡ True →
    allDepsRespect ord caller (xs ++ ys) ≡ True
  allDeps-append-join _ _ [] _ _ hy = hy
  allDeps-append-join ord caller (x ∷ xs) ys hx hy =
    let h1 , h2 = and-true-split hx
    in and-true-join h1 (allDeps-append-join ord caller xs ys h2 hy)

@0 raw-sort-deps-sound : ∀ {ord caller} (s : RawSort) →
  allDepsRespect ord caller (rawSortDependencies s) ≡ True →
  RawSortCallsRespectOrder ord caller s
@0 raw-dependencies-sound : ∀ {ord caller} (u : RawTerm) →
  allDepsRespect ord caller (rawDefinitionDependencies u) ≡ True →
  RawCallsRespectOrder ord caller u
@0 raw-type-deps-sound : ∀ {ord caller} (ty : RawType) →
  allDepsRespect ord caller (rawTypeDependencies ty) ≡ True →
  RawTypeCallsRespectOrder ord caller ty
@0 raw-terms-deps-sound : ∀ {ord caller} (us : List RawTerm) →
  allDepsRespect ord caller (rawTermSDependencies us) ≡ True →
  RawTermSCallsRespectOrder ord caller us
@0 raw-branches-deps-sound : ∀ {ord caller} (bs : List RawBranch) →
  allDepsRespect ord caller (rawBranchesDependencies bs) ≡ True →
  RawBranchesCallsRespectOrder ord caller bs

raw-sort-deps-sound (RSTyp l) eq     = rscroTyp (raw-dependencies-sound l eq)
raw-sort-deps-sound (RSProp l) eq    = rscroProp (raw-dependencies-sound l eq)
raw-sort-deps-sound (RSSSet l) eq    = rscroSSet (raw-dependencies-sound l eq)
raw-sort-deps-sound (RSInf _) _      = rscroInf
raw-sort-deps-sound (RSPropInf _) _  = rscroPropInf
raw-sort-deps-sound (RSSSetInf _) _  = rscroSSetInf

raw-type-deps-sound {ord} {caller} (REl s u) eq =
  let hs , hu = allDeps-append-split ord caller (rawSortDependencies s) (rawDefinitionDependencies u) eq
  in rtcroEl (raw-sort-deps-sound s hs) (raw-dependencies-sound u hu)

raw-terms-deps-sound [] _ = rtscroNil
raw-terms-deps-sound {ord} {caller} (u ∷ us) eq =
  let hu , hus = allDeps-append-split ord caller (rawDefinitionDependencies u) (rawTermSDependencies us) eq
  in rtscroCons (raw-dependencies-sound u hu) (raw-terms-deps-sound us hus)

raw-branches-deps-sound [] _ = rbscroNil
raw-branches-deps-sound {ord} {caller} (RBBranch _ b ∷ bs) eq =
  let hb , hbs = allDeps-append-split ord caller (rawDefinitionDependencies b) (rawBranchesDependencies bs) eq
  in rbscroBranch (raw-dependencies-sound b hb) (raw-branches-deps-sound bs hbs)
raw-branches-deps-sound (RBAbsurd _ ∷ bs) eq = rbscroAbsurd (raw-branches-deps-sound bs eq)

raw-dependencies-sound (RVar _) _ = rcroVar
raw-dependencies-sound (RDef _) eq = rcroDef (fst (and-true-split eq))
raw-dependencies-sound {ord} {caller} (RData _ ps is) eq =
  let hp , hi = allDeps-append-split ord caller (rawTermSDependencies ps) (rawTermSDependencies is) eq
  in rcroData (raw-terms-deps-sound ps hp) (raw-terms-deps-sound is hi)
raw-dependencies-sound (RRec _ ps) eq = rcroRec (raw-terms-deps-sound ps eq)
raw-dependencies-sound (RDataCon _ _ us) eq = rcroDataCon (raw-terms-deps-sound us eq)
raw-dependencies-sound (RRecCon _ us) eq = rcroRecCon (raw-terms-deps-sound us eq)
raw-dependencies-sound (RLam b) eq = rcroLam (raw-dependencies-sound b eq)
raw-dependencies-sound {ord} {caller} (RApp u v) eq =
  let hu , hv = allDeps-append-split ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v) eq
  in rcroApp (raw-dependencies-sound u hu) (raw-dependencies-sound v hv)
raw-dependencies-sound (RProj _ u _) eq = rcroProj (raw-dependencies-sound u eq)
raw-dependencies-sound {ord} {caller} (RCase _ u bs m) eq =
  let hu , hbm = allDeps-append-split ord caller (rawDefinitionDependencies u)
                   (rawBranchesDependencies bs ++ rawTypeDependencies m) eq
      hb , hm  = allDeps-append-split ord caller (rawBranchesDependencies bs) (rawTypeDependencies m) hbm
  in rcroCase (raw-dependencies-sound u hu) (raw-branches-deps-sound bs hb) (raw-type-deps-sound m hm)
raw-dependencies-sound {ord} {caller} (RPi _ a b) eq =
  let ha , hb = allDeps-append-split ord caller (rawTypeDependencies a) (rawTypeDependencies b) eq
  in rcroPi (raw-type-deps-sound a ha) (raw-type-deps-sound b hb)
raw-dependencies-sound (RSort s) eq = rcroSort (raw-sort-deps-sound s eq)
raw-dependencies-sound RLevel _ = rcroLevel
raw-dependencies-sound RLZero _ = rcroLZero
raw-dependencies-sound (RLSuc u) eq = rcroLSuc (raw-dependencies-sound u eq)
raw-dependencies-sound {ord} {caller} (RLMax u v) eq =
  let hu , hv = allDeps-append-split ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v) eq
  in rcroLMax (raw-dependencies-sound u hu) (raw-dependencies-sound v hv)
raw-dependencies-sound (RPrimTy _) _ = rcroPrimTy
raw-dependencies-sound (RLit _) _ = rcroLit
raw-dependencies-sound {ord} {caller} (RLet u v) eq =
  let hu , hv = allDeps-append-split ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v) eq
  in rcroLet (raw-dependencies-sound u hu) (raw-dependencies-sound v hv)
raw-dependencies-sound {ord} {caller} (RAnn u ty) eq =
  let hu , ht = allDeps-append-split ord caller (rawDefinitionDependencies u) (rawTypeDependencies ty) eq
  in rcroAnn (raw-dependencies-sound u hu) (raw-type-deps-sound ty ht)

@0 raw-sort-deps-complete : ∀ {ord caller} {s : RawSort} →
  RawSortCallsRespectOrder ord caller s →
  allDepsRespect ord caller (rawSortDependencies s) ≡ True
@0 raw-dependencies-complete : ∀ {ord caller} {u : RawTerm} →
  RawCallsRespectOrder ord caller u →
  allDepsRespect ord caller (rawDefinitionDependencies u) ≡ True
@0 raw-type-deps-complete : ∀ {ord caller} {ty : RawType} →
  RawTypeCallsRespectOrder ord caller ty →
  allDepsRespect ord caller (rawTypeDependencies ty) ≡ True
@0 raw-terms-deps-complete : ∀ {ord caller} {us : List RawTerm} →
  RawTermSCallsRespectOrder ord caller us →
  allDepsRespect ord caller (rawTermSDependencies us) ≡ True
@0 raw-branches-deps-complete : ∀ {ord caller} {bs : List RawBranch} →
  RawBranchesCallsRespectOrder ord caller bs →
  allDepsRespect ord caller (rawBranchesDependencies bs) ≡ True

raw-sort-deps-complete (rscroTyp h)  = raw-dependencies-complete h
raw-sort-deps-complete (rscroProp h) = raw-dependencies-complete h
raw-sort-deps-complete (rscroSSet h) = raw-dependencies-complete h
raw-sort-deps-complete rscroInf      = refl
raw-sort-deps-complete rscroPropInf  = refl
raw-sort-deps-complete rscroSSetInf  = refl

raw-type-deps-complete {ord} {caller} {REl s u} (rtcroEl hs hu) =
  allDeps-append-join ord caller (rawSortDependencies s) (rawDefinitionDependencies u)
    (raw-sort-deps-complete hs) (raw-dependencies-complete hu)

raw-terms-deps-complete rtscroNil = refl
raw-terms-deps-complete {ord} {caller} {u ∷ us} (rtscroCons hu hus) =
  allDeps-append-join ord caller (rawDefinitionDependencies u) (rawTermSDependencies us)
    (raw-dependencies-complete hu) (raw-terms-deps-complete hus)

raw-branches-deps-complete rbscroNil = refl
raw-branches-deps-complete {ord} {caller} {RBBranch _ b ∷ bs} (rbscroBranch hb hbs) =
  allDeps-append-join ord caller (rawDefinitionDependencies b) (rawBranchesDependencies bs)
    (raw-dependencies-complete hb) (raw-branches-deps-complete hbs)
raw-branches-deps-complete (rbscroAbsurd hbs) = raw-branches-deps-complete hbs

raw-dependencies-complete rcroVar = refl
raw-dependencies-complete (rcroDef eq) = and-true-join eq refl
raw-dependencies-complete {ord} {caller} {RData _ ps is} (rcroData hp hi) =
  allDeps-append-join ord caller (rawTermSDependencies ps) (rawTermSDependencies is)
    (raw-terms-deps-complete hp) (raw-terms-deps-complete hi)
raw-dependencies-complete (rcroRec hp) = raw-terms-deps-complete hp
raw-dependencies-complete (rcroDataCon hu) = raw-terms-deps-complete hu
raw-dependencies-complete (rcroRecCon hu) = raw-terms-deps-complete hu
raw-dependencies-complete (rcroLam hb) = raw-dependencies-complete hb
raw-dependencies-complete {ord} {caller} {RApp u v} (rcroApp hu hv) =
  allDeps-append-join ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v)
    (raw-dependencies-complete hu) (raw-dependencies-complete hv)
raw-dependencies-complete (rcroProj hu) = raw-dependencies-complete hu
raw-dependencies-complete {ord} {caller} {RCase _ u bs m} (rcroCase hu hb hm) =
  allDeps-append-join ord caller (rawDefinitionDependencies u)
    (rawBranchesDependencies bs ++ rawTypeDependencies m)
    (raw-dependencies-complete hu)
    (allDeps-append-join ord caller (rawBranchesDependencies bs) (rawTypeDependencies m)
      (raw-branches-deps-complete hb) (raw-type-deps-complete hm))
raw-dependencies-complete {ord} {caller} {RPi _ a b} (rcroPi ha hb) =
  allDeps-append-join ord caller (rawTypeDependencies a) (rawTypeDependencies b)
    (raw-type-deps-complete ha) (raw-type-deps-complete hb)
raw-dependencies-complete (rcroSort hs) = raw-sort-deps-complete hs
raw-dependencies-complete rcroLevel = refl
raw-dependencies-complete rcroLZero = refl
raw-dependencies-complete (rcroLSuc hu) = raw-dependencies-complete hu
raw-dependencies-complete {ord} {caller} {RLMax u v} (rcroLMax hu hv) =
  allDeps-append-join ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v)
    (raw-dependencies-complete hu) (raw-dependencies-complete hv)
raw-dependencies-complete rcroPrimTy = refl
raw-dependencies-complete rcroLit = refl
raw-dependencies-complete {ord} {caller} {RLet u v} (rcroLet hu hv) =
  allDeps-append-join ord caller (rawDefinitionDependencies u) (rawDefinitionDependencies v)
    (raw-dependencies-complete hu) (raw-dependencies-complete hv)
raw-dependencies-complete {ord} {caller} {RAnn u ty} (rcroAnn hu ht) =
  allDeps-append-join ord caller (rawDefinitionDependencies u) (rawTypeDependencies ty)
    (raw-dependencies-complete hu) (raw-type-deps-complete ht)

-- Public order-check & whole-signature acyclicity soundness/completeness!
@0 raw-order-check-sound : ∀ {ord caller} (u : RawTerm) →
  rawCheckOrder ord caller u ≡ True → RawCallsRespectOrder ord caller u
raw-order-check-sound = raw-dependencies-sound

@0 raw-order-check-complete : ∀ {ord caller} {u : RawTerm} →
  RawCallsRespectOrder ord caller u → rawCheckOrder ord caller u ≡ True
raw-order-check-complete = raw-dependencies-complete

@0 raw-defs-check-sound : ∀ {ord idx} (ds : List RawDefEntry) →
  rawCheckDefsOrder ord idx ds ≡ True → RawDefsOrdered ord idx ds
raw-defs-check-sound [] _ = rdoNil
raw-defs-check-sound (MkRawDefEntry _ _ _ RAxiomDef ∷ ds) eq =
  rdoCons rsdoAxiom (raw-defs-check-sound ds eq)
raw-defs-check-sound (MkRawDefEntry _ _ _ (RFunctionDef b) ∷ ds) eq =
  let hb , hds = and-true-split eq
  in rdoCons (rsdoFun (raw-order-check-sound b hb)) (raw-defs-check-sound ds hds)

@0 raw-defs-check-complete : ∀ {ord idx} {ds : List RawDefEntry} →
  RawDefsOrdered ord idx ds → rawCheckDefsOrder ord idx ds ≡ True
raw-defs-check-complete rdoNil = refl
raw-defs-check-complete (rdoCons rsdoAxiom hds) = raw-defs-check-complete hds
raw-defs-check-complete (rdoCons (rsdoFun hb) hds) =
  and-true-join (raw-order-check-complete hb) (raw-defs-check-complete hds)

@0 raw-acyclic-check-sound : ∀ (rs : RawSignature) (ord : RawDefOrder) →
  rawCheckAcyclic rs ord ≡ True → RawAcyclicDefinitions rs ord
raw-acyclic-check-sound rs _ eq = raw-defs-check-sound (rawDefs rs) eq

@0 raw-acyclic-check-complete : ∀ {rs : RawSignature} {ord : RawDefOrder} →
  RawAcyclicDefinitions rs ord → rawCheckAcyclic rs ord ≡ True
raw-acyclic-check-complete = raw-defs-check-complete
