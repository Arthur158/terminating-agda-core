{-# OPTIONS --erasure #-}

-- | Part II of C04: Case Analysis, Branch Environments, and Production
-- Environment Correspondence.
--
-- Establishes the exact correspondence between independent source-level
-- context updates (`DescentCtx`, `SourcePatAlias`) and every production
-- environment transformation performed by `Checkers/Termination.agda`:
--
--   1. `rowNth-unitRow-hit`: peeling parameter `cur < totalAr` puts `OLe`
--      at column `cur` of `unitRow cur totalAr`, giving `sizeEnvSound-peel`.
--   2. `statusOfTerm` and `statusOfTerm-sound`: pure syntactic status
--      computation on terms matches `termSizeRow` under `SizeEnvSound` +
--      `PatEqsAligned`.
--   3. `sizeEnvSound-extend`, `sizeEnvSound-extendR`, `sizeEnvSound-unknown`,
--      `sizeEnvSound-motive`, `sizeEnvSound-let`, `sizeEnvSound-branch`,
--      `sizeEnvSound-branch-weak`: exact `SizeEnvSound` preservation for
--      lambdas, lets, motives, and case branches (including multiple
--      constructor fields and nested case analysis).
--   4. `patEqsAligned-weaken` and `patEqsAligned-branch`: exact preservation
--      of `PatEqsAligned` under weakening and `branchPatEqs`.
--   5. `branch-fields-all-strict`: every constructor field variable introduced
--      by matching on a `WeakSubterm` scrutinee is a `StrictSubterm`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons)
import Agda.Core.Metatheory.SourceStructuralDescent

module Agda.Core.Metatheory.CaseStructuralDescent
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

open Agda.Core.Metatheory.SourceStructuralDescent rs sig

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 β  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Pure index comparison and `unitRow` hit lemma

idxLt : Index → Index → Bool
idxLt _       Zero    = False
idxLt Zero    (Suc _) = True
idxLt (Suc a) (Suc b) = idxLt a b

@0 rowNth-unitRow-hit :
  ∀ (cur totalAr : Index) →
  idxLt cur totalAr ≡ True →
  rowNth cur (unitRow cur totalAr) ≡ OLe
rowNth-unitRow-hit _       Zero    ()
rowNth-unitRow-hit Zero    (Suc _) _  = refl
rowNth-unitRow-hit (Suc c) (Suc n) h  = rowNth-unitRow-hit c n h

------------------------------------------------------------------------
-- 2. Pure syntactic `statusOfTerm` and `branchAliases`

-- Pure syntactic alias evaluation (mirrors `evalTermVar` / `evalTermVars`
-- using `SourcePatAlias`, with zero reference to `SizeEnv` or `Order`).
evalSourceVar  : List (SourcePatAlias α) → Term α → Maybe (NameIn α)
evalSourceVars : List (SourcePatAlias α) → TermS α rβ → Maybe (List (NameIn α))

evalSourceVar _   (TVar v)                  = Just v
evalSourceVar als (TAnn u _)                = evalSourceVar als u
evalSourceVar als (TDataCon {d = d} c args) =
  maybe Nothing (λ vs → findSourceAlias d c vs als) (evalSourceVars als args)
evalSourceVar _   _                         = Nothing

evalSourceVars _   TSNil         = Just []
evalSourceVars als (TSCons u us) =
  maybe Nothing (λ v → maybe Nothing (λ vs → Just (v ∷ vs)) (evalSourceVars als us)) (evalSourceVar als u)

@0 evalSourceVar-aligned :
  ∀ {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (t : Term α) →
  PatEqsAligned als eqs →
  evalTermVar eqs t ≡ evalSourceVar als t
@0 evalSourceVars-aligned :
  ∀ {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (us : TermS α rβ) →
  PatEqsAligned als eqs →
  evalTermVars eqs us ≡ evalSourceVars als us

evalSourceVar-aligned (TVar _) _ = refl
evalSourceVar-aligned (TAnn u _) hal = evalSourceVar-aligned u hal
evalSourceVar-aligned {als = als} {eqs = eqs} (TDataCon {d = d} c args) hal
  rewrite evalSourceVars-aligned args hal = go (evalSourceVars als args)
  where
    @0 go : ∀ m → maybe Nothing (λ vs → findPatEq d c vs eqs) m ≡ maybe Nothing (λ vs → findSourceAlias d c vs als) m
    go Nothing   = refl
    go (Just vs) = findPatEq-aligned d c vs hal
evalSourceVar-aligned (TDef _) _ = refl
evalSourceVar-aligned (TData _ _ _) _ = refl
evalSourceVar-aligned (TRec _ _) _ = refl
evalSourceVar-aligned (TRecCon _ _) _ = refl
evalSourceVar-aligned (TLam _ _) _ = refl
evalSourceVar-aligned (TApp _ _) _ = refl
evalSourceVar-aligned (TProj _ _) _ = refl
evalSourceVar-aligned (TCase _ _ _ _ _) _ = refl
evalSourceVar-aligned (TPi _ _ _ _) _ = refl
evalSourceVar-aligned (TSort _) _ = refl
evalSourceVar-aligned TLevel _ = refl
evalSourceVar-aligned TLZero _ = refl
evalSourceVar-aligned (TLSuc _) _ = refl
evalSourceVar-aligned (TLMax _ _) _ = refl
evalSourceVar-aligned (TPrimTy _) _ = refl
evalSourceVar-aligned (TLit _) _ = refl
evalSourceVar-aligned (TLet _ _ _) _ = refl

evalSourceVars-aligned TSNil _ = refl
evalSourceVars-aligned {als = als} {eqs = eqs} (TSCons u us) hal
  rewrite evalSourceVar-aligned u hal | evalSourceVars-aligned us hal = refl

-- Pure syntactic status of a term in `(ctx, als)` (independent of `SizeEnv` / `Order`).
statusOfTerm : DescentCtx α → List (SourcePatAlias α) → Term α → DescentStatus
statusOfTerm ctx _   (TVar v)   = lookupDC ctx v
statusOfTerm ctx als (TAnn u _) = statusOfTerm ctx als u
statusOfTerm ctx als (TApp u _) = appStrictStatus (statusOfTerm ctx als u)
statusOfTerm {α = α} ctx als (TDataCon {d = d} c args) =
  maybe DSUnknown recon (evalSourceVars als args)
  where
    recon : List (NameIn α) → DescentStatus
    recon []       = maybe DSUnknown (lookupDC ctx) (findSourceAlias d c [] als)
    recon (v ∷ vs) = maybe DSUnknown (lookupDC ctx) (findSourceAlias d c (v ∷ vs) als)
statusOfTerm _ _ _ = DSUnknown

-- Pure syntactic branch alias update (mirrors `branchPatEqs`).
branchAliases : (d : NameData) (c : NameDataCon d) (r : Singleton (dataFieldScope c)) →
                Maybe (NameIn α) → List (SourcePatAlias α) →
                List (SourcePatAlias (α ◂▸ dataFieldScope c))
branchAliases d c r Nothing  als = weakenSourcePatAliases (subExtScope r subRefl) als
branchAliases d c r (Just v) als =
  let s = subExtScope r subRefl
  in MkSourcePatAlias d c (rScopeVars r) (weakenNameIn s v) ∷ weakenSourcePatAliases s als

------------------------------------------------------------------------
-- 3. Soundness of `statusOfTerm` against `termSizeRow`

@0 statusMatchesRow-appStrict :
  ∀ st row → StatusMatchesRow st row → StatusMatchesRow (appStrictStatus st) (appStrictRow row)
statusMatchesRow-appStrict DSUnknown    _ _ = tt
statusMatchesRow-appStrict (DSParam _)  _ _ = tt
statusMatchesRow-appStrict (DSStrict p) r h = rowNth-appStrictRow-OLt p r h

@0 statusMatchesRow-desc :
  ∀ st row → StatusMatchesRow st row → StatusMatchesRow (descentStep st) (descRow row)
statusMatchesRow-desc DSUnknown    _ _ = tt
statusMatchesRow-desc (DSParam p)  r h = rowNth-descRow-nonInc p r h
statusMatchesRow-desc (DSStrict p) r h = rowNth-descRow-nonInc p r (transport (λ o → NonIncreasing o) (sym h) niLt)

@0 minOrder-R-nonInc : ∀ o1 {o2} → NonIncreasing o2 → NonIncreasing (minOrder o1 o2)
minOrder-R-nonInc OLt _    = niLt
minOrder-R-nonInc OLe niLt = niLt
minOrder-R-nonInc OLe niLe = niLe
minOrder-R-nonInc OUn niLt = niLt
minOrder-R-nonInc OUn niLe = niLe

@0 rowNth-joinRows-nonInc-R :
  ∀ p r1 r2 → NonIncreasing (rowNth p r2) → NonIncreasing (rowNth p (joinRows r1 r2))
rowNth-joinRows-nonInc-R _       []       _        h  = h
rowNth-joinRows-nonInc-R _       (_ ∷ _)  []       ()
rowNth-joinRows-nonInc-R Zero    (x ∷ _)  (y ∷ _)  h  = minOrder-R-nonInc x h
rowNth-joinRows-nonInc-R (Suc p) (_ ∷ xs) (_ ∷ ys) h  = rowNth-joinRows-nonInc-R p xs ys h

@0 statusMatchesRow-joinR :
  ∀ st r1 r2 → StatusMatchesRow st r2 → StatusMatchesRow st (joinRows r1 r2)
statusMatchesRow-joinR DSUnknown    _  _  _ = tt
statusMatchesRow-joinR (DSParam p)  r1 r2 h = rowNth-joinRows-nonInc-R p r1 r2 h
statusMatchesRow-joinR (DSStrict p) r1 r2 h = rowNth-joinRows-OLt-R' p r1 r2 h

@0 statusOfTerm-sound :
  ∀ {ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (t : Term α) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StatusMatchesRow (statusOfTerm ctx als t) (termSizeRow ar env eqs t)
statusOfTerm-sound (TVar v) hS _ = hS v
statusOfTerm-sound (TAnn u _) hS hal = statusOfTerm-sound u hS hal
statusOfTerm-sound (TApp u _) hS hal =
  statusMatchesRow-appStrict _ _ (statusOfTerm-sound u hS hal)
statusOfTerm-sound {α = α} {ar = ar} {ctx = ctx} {env = env} {als = als} {eqs = eqs} (TDataCon {d = d} c args) hS hal
  rewrite evalSourceVars-aligned args hal with evalSourceVars als args
... | Nothing = tt
... | Just [] =
  transport (λ m → StatusMatchesRow (maybe DSUnknown (lookupDC ctx) (findSourceAlias d c [] als))
                     (maybe (nullaryRow ar env) (λ sc → joinRows (nullaryRow ar env) (lookupSizeEnv env sc)) m))
            (sym (findPatEq-aligned d c [] hal))
            (goNil (findSourceAlias d c [] als))
  where
    @0 goNil : ∀ m →
               StatusMatchesRow (maybe DSUnknown (lookupDC ctx) m)
                 (maybe (nullaryRow ar env) (λ sc → joinRows (nullaryRow ar env) (lookupSizeEnv env sc)) m)
    goNil Nothing   = tt
    goNil (Just sc) = statusMatchesRow-joinR (lookupDC ctx sc) (nullaryRow ar env) (lookupSizeEnv env sc) (hS sc)
... | Just (v ∷ vs) =
  transport (λ m → StatusMatchesRow (maybe DSUnknown (lookupDC ctx) (findSourceAlias d c (v ∷ vs) als))
                     (maybe (unknownRow ar) (lookupSizeEnv env) m))
            (sym (findPatEq-aligned d c (v ∷ vs) hal))
            (goCons (findSourceAlias d c (v ∷ vs) als))
  where
    @0 goCons : ∀ m →
                StatusMatchesRow (maybe DSUnknown (lookupDC ctx) m)
                  (maybe (unknownRow ar) (lookupSizeEnv env) m)
    goCons Nothing   = tt
    goCons (Just sc) = hS sc
statusOfTerm-sound (TDef _) _ _ = tt
statusOfTerm-sound (TData _ _ _) _ _ = tt
statusOfTerm-sound (TRec _ _) _ _ = tt
statusOfTerm-sound (TRecCon _ _) _ _ = tt
statusOfTerm-sound (TLam _ _) _ _ = tt
statusOfTerm-sound (TProj _ _) _ _ = tt
statusOfTerm-sound (TCase _ _ _ _ _) _ _ = tt
statusOfTerm-sound (TPi _ _ _ _) _ _ = tt
statusOfTerm-sound (TSort _) _ _ = tt
statusOfTerm-sound TLevel _ _ = tt
statusOfTerm-sound TLZero _ _ = tt
statusOfTerm-sound (TLSuc _) _ _ = tt
statusOfTerm-sound (TLMax _ _) _ _ = tt
statusOfTerm-sound (TPrimTy _) _ _ = tt
statusOfTerm-sound (TLit _) _ _ = tt
statusOfTerm-sound (TLet _ _ _) _ _ = tt

------------------------------------------------------------------------
-- 4. `SizeEnvSound` preservation across all production environment updates

opaque
  unfolding ScopeThings RScope lookupDC lookupSizeEnv extendDCR extendSizeEnvR

  @0 sizeEnvSound-empty : SizeEnvSound DCEmpty SEEmpty
  sizeEnvSound-empty (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 sizeEnvSound-extend :
    ∀ {st row} {ctx : DescentCtx α} {env : SizeEnv α} →
    StatusMatchesRow st row →
    SizeEnvSound ctx env →
    SizeEnvSound (DCExtend {x = x} st ctx) (SEExtend row env)
  sizeEnvSound-extend hr _  (⟨ _ ⟩ (Zero ⟨ _ ⟩))         = hr
  sizeEnvSound-extend _  hS (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))  = hS (⟨ y ⟩ (k ⟨ p ⟩))

  @0 sizeEnvSound-extendR :
    ∀ {st row} (r : Singleton rβ) {ctx : DescentCtx α} {env : SizeEnv α} →
    StatusMatchesRow st row →
    SizeEnvSound ctx env →
    SizeEnvSound (extendDCR r st ctx) (extendSizeEnvR r row env)
  sizeEnvSound-extendR ([] ⟨ refl ⟩) _ hS = hS
  sizeEnvSound-extendR ((Erased y ∷ ys) ⟨ refl ⟩) hr hS =
    sizeEnvSound-extendR (ys ⟨ refl ⟩) hr (sizeEnvSound-extend {x = y} hr hS)

@0 sizeEnvSound-unknown :
  ∀ {ar} {ctx : DescentCtx α} {env : SizeEnv α} →
  SizeEnvSound ctx env →
  SizeEnvSound (DCExtend {x = x} DSUnknown ctx) (SEExtend (unknownRow ar) env)
sizeEnvSound-unknown hS = sizeEnvSound-extend tt hS

@0 sizeEnvSound-peel :
  ∀ {cur totalAr} {ctx : DescentCtx α} {env : SizeEnv α} →
  idxLt cur totalAr ≡ True →
  SizeEnvSound ctx env →
  SizeEnvSound (DCExtend {x = x} (DSParam cur) ctx) (SEExtend (unitRow cur totalAr) env)
sizeEnvSound-peel {cur = cur} {totalAr = totalAr} hlt hS =
  sizeEnvSound-extend
    (transport (λ o → NonIncreasing o) (sym (rowNth-unitRow-hit cur totalAr hlt)) niLe)
    hS

@0 sizeEnvSound-motive :
  ∀ {ar} (r : Singleton rβ) {ctx : DescentCtx α} {env : SizeEnv α} →
  SizeEnvSound ctx env →
  SizeEnvSound (DCExtend {x = x} DSUnknown (extendDCR r DSUnknown ctx))
               (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
sizeEnvSound-motive r hS =
  sizeEnvSound-extend tt (sizeEnvSound-extendR r tt hS)

@0 sizeEnvSound-let :
  ∀ {ar} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (u : Term α) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SizeEnvSound (DCExtend {x = x} (statusOfTerm ctx als u) ctx)
               (SEExtend (termSizeRow ar env eqs u) env)
sizeEnvSound-let u hS hal =
  sizeEnvSound-extend (statusOfTerm-sound u hS hal) hS

@0 sizeEnvSound-branch :
  ∀ {ar} (r : Singleton rβ) {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (u : Term α) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  SizeEnvSound (extendDCR r (descentStep (statusOfTerm ctx als u)) ctx)
               (extendSizeEnvR r (descRow (termSizeRow ar env eqs u)) env)
sizeEnvSound-branch r u hS hal =
  sizeEnvSound-extendR r (statusMatchesRow-desc _ _ (statusOfTerm-sound u hS hal)) hS

@0 sizeEnvSound-branch-weak :
  ∀ {ar p} (r : Singleton rβ) {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} (u : Term α) →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  WeakSubterm ctx als p u →
  SizeEnvSound (extendDCR r (DSStrict p) ctx)
               (extendSizeEnvR r (descRow (termSizeRow ar env eqs u)) env)
sizeEnvSound-branch-weak {ar = ar} {p = p} r {env = env} {eqs = eqs} u hS hal hw =
  sizeEnvSound-extendR r (rowNth-descRow-nonInc p (termSizeRow ar env eqs u) (weakSubterm-sound {ar = ar} hS hal hw)) hS

------------------------------------------------------------------------
-- 5. `PatEqsAligned` preservation under weakening and `branchPatEqs`

@0 patEqsAligned-weaken :
  ∀ (s : α ⊆ β) {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} →
  PatEqsAligned als eqs →
  PatEqsAligned (weakenSourcePatAliases s als) (weakenPatEqs s eqs)
patEqsAligned-weaken _ peaNil         = peaNil
patEqsAligned-weaken s (peaCons rest) = peaCons (patEqsAligned-weaken s rest)

@0 patEqsAligned-branch :
  ∀ (d : NameData) (c : NameDataCon d) (r : Singleton (dataFieldScope c))
    (msc : Maybe (NameIn α)) {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} →
  PatEqsAligned als eqs →
  PatEqsAligned (branchAliases d c r msc als) (branchPatEqs d c r msc eqs)
patEqsAligned-branch _ _ r Nothing  hal = patEqsAligned-weaken (subExtScope r subRefl) hal
patEqsAligned-branch _ _ r (Just _) hal = peaCons (patEqsAligned-weaken (subExtScope r subRefl) hal)

------------------------------------------------------------------------
-- 6. Branch constructor-field strictness corollary

-- Every constructor field variable introduced by matching on a `WeakSubterm`
-- scrutinee satisfies `StrictSubterm` in the extended branch context!
@0 branch-fields-all-strict :
  ∀ {p} (d : NameData) (c : NameDataCon d) (r : Singleton (dataFieldScope c))
    (msc : Maybe (NameIn α)) (ctx : DescentCtx α) (als : List (SourcePatAlias α)) →
  AllList (λ v → StrictSubterm (extendDCR r (DSStrict p) ctx) (branchAliases d c r msc als) p (TVar v))
          (rScopeVars r)
branch-fields-all-strict {p = p} d c r msc ctx als = go (rScopeVars r) (lookupDC-extendR-new r (DSStrict p) ctx)
  where
    @0 go : ∀ vs → AllList (λ v → lookupDC (extendDCR r (DSStrict p) ctx) v ≡ DSStrict p) vs →
            AllList (λ v → StrictSubterm (extendDCR r (DSStrict p) ctx) (branchAliases d c r msc als) p (TVar v)) vs
    go []       allNil        = allNil
    go (_ ∷ vs) (allCons h t) = allCons (ssVar h) (go vs t)
