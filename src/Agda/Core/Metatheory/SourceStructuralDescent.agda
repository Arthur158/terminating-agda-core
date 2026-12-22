{-# OPTIONS --erasure #-}

-- | Part I of C04: Independent Source-Level Structural Descent Evidence.
--
-- Defines a purely syntactic, checker-independent characterization of
-- structural subterm relationships for scoped Agda Core terms:
--
--   1. `DescentStatus` (`DSUnknown`, `DSParam p`, `DSStrict p`) and scoped
--      `DescentCtx α`, completely independent of `SizeEnv`, `SizeRow`, and `Order`.
--   2. Independent source-level pattern aliases (`SourcePatAlias α`) and
--      bottom-up syntactic alias resolution (`SourceTermAlias`).
--   3. Purely inductive `StrictSubterm` and `WeakSubterm` judgments capturing:
--        - Original function parameters (`DSParam p`),
--        - Strict structural subterms unpacked from pattern matching (`DSStrict p`),
--        - Higher-order strictly positive subterm applications (`TApp u v`),
--        - Type-annotated subterms (`TAnn u a`),
--        - Nullary constructors after destructing parameter `p` (`TDataCon c TSNil`),
--        - Nested pattern-reconstructed terms matching recorded aliases.
--   4. Purely syntactic context lookup & weakening lemmas (`lookupDC-extendR-old`,
--      `lookupDC-extendR-new`, `hasStrictInDC-extend`, `hasStrictInDC-extendR`).
--   5. Soundness against the actual production `termSizeRow`:
--        - `strictSubterm-sound`: `StrictSubterm ctx als p t → rowNth p (termSizeRow ar env eqs t) ≡ OLt`
--        - `weakSubterm-sound`:   `WeakSubterm ctx als p t → NonIncreasing (rowNth p (termSizeRow ar env eqs t))`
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
  using (⊥-elim; AllList; allNil; allCons; InList; elemHere; elemThere)

module Agda.Core.Metatheory.SourceStructuralDescent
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

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 β  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Independent source-level descent context (`DescentStatus`, `DescentCtx`)

data DescentStatus : Set where
  DSUnknown : DescentStatus          -- unrelated local variable
  DSParam   : Index → DescentStatus  -- exact caller parameter p (≤ param p)
  DSStrict  : Index → DescentStatus  -- strict structural subterm of param p (< param p)

-- Step when unpacking constructor fields of a matched scrutinee:
descentStep : DescentStatus → DescentStatus
descentStep DSUnknown    = DSUnknown
descentStep (DSParam p)  = DSStrict p
descentStep (DSStrict p) = DSStrict p

-- Step when applying a higher-order subterm (`f : A → D`):
appStrictStatus : DescentStatus → DescentStatus
appStrictStatus (DSStrict p) = DSStrict p
appStrictStatus _            = DSUnknown

data DescentCtx : (@0 α : Scope Name) → Set where
  DCEmpty  : DescentCtx mempty
  DCExtend : DescentStatus → DescentCtx α → DescentCtx (α ▸ x)

opaque
  unfolding ScopeThings RScope

  lookupDC : DescentCtx α → NameIn α → DescentStatus
  lookupDC (DCExtend st _)    (⟨ _ ⟩ (Zero ⟨ _ ⟩))        = st
  lookupDC (DCExtend _  rest) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) = lookupDC rest (⟨ y ⟩ (k ⟨ p ⟩))
  lookupDC DCEmpty            (⟨ _ ⟩ (_ ⟨ () ⟩))

  extendDCR : (r : Singleton rβ) → DescentStatus → DescentCtx α → DescentCtx (α ◂▸ rβ)
  extendDCR (sing rβ) st ctx =
    caseRScope rβ
      (λ where {{refl}} → ctx)
      (λ y ys → λ where
        {{refl}} → extendDCR (sing ys) st (DCExtend {x = y} st ctx))

-- Witness that some variable in `ctx` is a strict structural subterm of parameter `p`.
data HasStrictInDC : DescentCtx α → Index → Set where
  hsHere  : ∀ {p} {ctx : DescentCtx α} →
            HasStrictInDC (DCExtend {x = x} (DSStrict p) ctx) p
  hsThere : ∀ {st p} {ctx : DescentCtx α} →
            HasStrictInDC ctx p →
            HasStrictInDC (DCExtend {x = x} st ctx) p

@0 hasStrictInDC-extend :
  ∀ {st p} {ctx : DescentCtx α} →
  HasStrictInDC ctx p →
  HasStrictInDC (DCExtend {x = x} st ctx) p
hasStrictInDC-extend = hsThere

opaque
  unfolding ScopeThings RScope extendDCR

  @0 hasStrictInDC-extendR :
    ∀ {p} (r : Singleton rβ) (st : DescentStatus) (ctx : DescentCtx α) →
    HasStrictInDC ctx p →
    HasStrictInDC (extendDCR r st ctx) p
  hasStrictInDC-extendR ([] ⟨ refl ⟩)          _  _   h = h
  hasStrictInDC-extendR ((Erased y ∷ ys) ⟨ refl ⟩) st ctx h =
    hasStrictInDC-extendR (ys ⟨ refl ⟩) st (DCExtend {x = y} st ctx) (hsThere h)

------------------------------------------------------------------------
-- 2. Purely syntactic lookup lemmas for `DescentCtx`

opaque
  unfolding ScopeThings RScope lookupDC extendDCR rScopeVars

  @0 lookupDC-extend-here :
    ∀ (st : DescentStatus) (ctx : DescentCtx α) →
    lookupDC (DCExtend {x = x} st ctx) (⟨ x ⟩ inHere) ≡ st
  lookupDC-extend-here _ _ = refl

  @0 lookupDC-extend-there :
    ∀ (st : DescentStatus) (ctx : DescentCtx α) (v : NameIn α) →
    lookupDC (DCExtend {x = x} st ctx) (weakenNameIn (subBindDrop subRefl) v) ≡ lookupDC ctx v
  lookupDC-extend-there _ _ (⟨ _ ⟩ (Zero ⟨ IsZero _ ⟩)) = refl
  lookupDC-extend-there _ _ (⟨ _ ⟩ (Suc _ ⟨ IsSuc _ ⟩)) = refl

  @0 lookupDC-extendR-old :
    ∀ (r : Singleton rβ) (st : DescentStatus) (ctx : DescentCtx α) (v : NameIn α) →
    lookupDC (extendDCR r st ctx) (weakenNameIn (subExtScope r subRefl) v) ≡ lookupDC ctx v
  lookupDC-extendR-old ([] ⟨ refl ⟩) _ _ (⟨ _ ⟩ (_ ⟨ _ ⟩)) = refl
  lookupDC-extendR-old {α = α} ((Erased y ∷ ys) ⟨ refl ⟩) st ctx v =
    go (ys ⟨ refl ⟩) (DCExtend {x = y} st ctx) (subBindDrop subRefl) v (lookupDC-extend-there {x = y} st ctx v)
    where
      @0 go : ∀ {@0 γ : Scope Name} {@0 zs : RScope Name} (rz : Singleton zs)
                (c : DescentCtx γ) (s : α ⊆ γ) (w : NameIn α) →
              lookupDC c (weakenNameIn s w) ≡ lookupDC ctx w →
              lookupDC (extendDCR rz st c) (weakenNameIn (subExtScope rz s) w) ≡ lookupDC ctx w
      go ([] ⟨ refl ⟩) _ _ _ eq = eq
      go ((Erased z ∷ zs) ⟨ refl ⟩) c s w eq =
        go (zs ⟨ refl ⟩) (DCExtend {x = z} st c) (subBindDrop s) w
           (trans (lookupDC-extend-there {x = z} st c (weakenNameIn s w)) eq)

  @0 lookupDC-extendR-new :
    ∀ (r : Singleton rβ) (st : DescentStatus) (ctx : DescentCtx α) →
    AllList (λ v → lookupDC (extendDCR r st ctx) v ≡ st) (rScopeVars r)
  lookupDC-extendR-new ([] ⟨ refl ⟩) _ _ = allNil
  lookupDC-extendR-new ((Erased y ∷ ys) ⟨ refl ⟩) st ctx =
    allCons
      (trans (lookupDC-extendR-old (ys ⟨ refl ⟩) st (DCExtend {x = y} st ctx) (⟨ y ⟩ inHere))
             (lookupDC-extend-here {x = y} st ctx))
      (lookupDC-extendR-new (ys ⟨ refl ⟩) st (DCExtend {x = y} st ctx))

------------------------------------------------------------------------
-- 3. Independent source-level pattern aliases (`SourcePatAlias`)

record SourcePatAlias (@0 α : Scope Name) : Set where
  pattern; no-eta-equality
  constructor MkSourcePatAlias
  field
    spaData  : NameData
    spaCon   : NameDataCon spaData
    spaArgs  : List (NameIn α)
    spaScrut : NameIn α
open SourcePatAlias public

weakenSourcePatAlias : α ⊆ β → SourcePatAlias α → SourcePatAlias β
weakenSourcePatAlias s (MkSourcePatAlias dn cn args sc) =
  MkSourcePatAlias dn cn (map (weakenNameIn s) args) (weakenNameIn s sc)

weakenSourcePatAliases : α ⊆ β → List (SourcePatAlias α) → List (SourcePatAlias β)
weakenSourcePatAliases s = map (weakenSourcePatAlias s)

-- Pure syntactic alias lookup (independent of `SizeEnv` / `Order`).
findSourceAlias : (dn : NameData) → NameDataCon dn → List (NameIn α) →
                  List (SourcePatAlias α) → Maybe (NameIn α)
findSourceAlias _ _ _ [] = Nothing
findSourceAlias {α = α} dn cn args (MkSourcePatAlias dn' cn' args' sc ∷ rest) =
  cmp (decIn (proj₂ dn) (proj₂ dn'))
  where
    pick : Bool → Maybe (NameIn α)
    pick True  = Just sc
    pick False = findSourceAlias dn cn args rest

    cmp : Dec (dn ≡ dn') → Maybe (NameIn α)
    cmp (True ⟨ refl ⟩) = pick (value (decInR (proj₂ cn) (proj₂ cn')) && eqNameList args args')
    cmp (False ⟨ _ ⟩)   = findSourceAlias dn cn args rest

-- Purely syntactic resolution of a term to an equivalent in-scope variable via aliases.
data SourceTermAlias {@0 α : Scope Name} (als : List (SourcePatAlias α)) : Term α → NameIn α → Set
data SourceTermSAlias {@0 α : Scope Name} (als : List (SourcePatAlias α)) : {@0 rβ : RScope Name} → TermS α rβ → List (NameIn α) → Set

data SourceTermAlias {α = α} als where
  staVar : ∀ (v : NameIn α) → SourceTermAlias als (TVar v) v
  staAnn : ∀ {u a v} → SourceTermAlias als u v → SourceTermAlias als (TAnn u a) v
  staCon : ∀ {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)} {vs sc} →
           SourceTermSAlias als args vs →
           findSourceAlias d c vs als ≡ Just sc →
           SourceTermAlias als (TDataCon c args) sc

data SourceTermSAlias {α = α} als where
  stsaNil  : SourceTermSAlias als TSNil []
  stsaCons : ∀ {@0 y : Name} {@0 ys : RScope Name} {u : Term α} {us : TermS α ys} {v vs} →
             SourceTermAlias als u v →
             SourceTermSAlias als us vs →
             SourceTermSAlias als (TSCons {x = y} u us) (v ∷ vs)

------------------------------------------------------------------------
-- 4. Independent source-level `StrictSubterm` and `WeakSubterm` judgments

data StrictSubterm {@0 α : Scope Name} (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (p : Index) : Term α → Set where
  ssVar     : ∀ {v} →
              lookupDC ctx v ≡ DSStrict p →
              StrictSubterm ctx als p (TVar v)
  ssAnn     : ∀ {u a} →
              StrictSubterm ctx als p u →
              StrictSubterm ctx als p (TAnn u a)
  ssApp     : ∀ {u v} →
              StrictSubterm ctx als p u →
              StrictSubterm ctx als p (TApp u v)
  ssNullary : ∀ {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)} →
              SourceTermSAlias als args [] →
              HasStrictInDC ctx p →
              StrictSubterm ctx als p (TDataCon c args)
  ssAlias   : ∀ {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)} {v vs sc} →
              SourceTermSAlias als args (v ∷ vs) →
              findSourceAlias d c (v ∷ vs) als ≡ Just sc →
              lookupDC ctx sc ≡ DSStrict p →
              StrictSubterm ctx als p (TDataCon c args)

data WeakSubterm {@0 α : Scope Name} (ctx : DescentCtx α) (als : List (SourcePatAlias α)) (p : Index) : Term α → Set where
  wsParam   : ∀ {v} →
              lookupDC ctx v ≡ DSParam p →
              WeakSubterm ctx als p (TVar v)
  wsStrict  : ∀ {t} →
              StrictSubterm ctx als p t →
              WeakSubterm ctx als p t
  wsAnn     : ∀ {u a} →
              WeakSubterm ctx als p u →
              WeakSubterm ctx als p (TAnn u a)
  wsAlias   : ∀ {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)} {v vs sc} →
              SourceTermSAlias als args (v ∷ vs) →
              findSourceAlias d c (v ∷ vs) als ≡ Just sc →
              lookupDC ctx sc ≡ DSParam p →
              WeakSubterm ctx als p (TDataCon c args)

------------------------------------------------------------------------
-- 5. Soundness bridge to the production termination checker (`termSizeRow`)

data NonIncreasing : Order → Set where
  niLt : NonIncreasing OLt
  niLe : NonIncreasing OLe

@0 descOrder-nonInc : ∀ {o} → NonIncreasing o → descOrder o ≡ OLt
descOrder-nonInc niLt = refl
descOrder-nonInc niLe = refl

@0 rowNth-descRow-nonInc :
  ∀ p r → NonIncreasing (rowNth p r) → rowNth p (descRow r) ≡ OLt
rowNth-descRow-nonInc _       []       ()
rowNth-descRow-nonInc Zero    (o ∷ _)  h = descOrder-nonInc h
rowNth-descRow-nonInc (Suc p) (_ ∷ os) h = rowNth-descRow-nonInc p os h

@0 rowNth-appStrictRow-OLt :
  ∀ p r → rowNth p r ≡ OLt → rowNth p (appStrictRow r) ≡ OLt
rowNth-appStrictRow-OLt _       []       ()
rowNth-appStrictRow-OLt Zero    (o ∷ _)  h rewrite h = refl
rowNth-appStrictRow-OLt (Suc p) (_ ∷ os) h = rowNth-appStrictRow-OLt p os h

@0 minOrder-L-OLt : ∀ o → minOrder OLt o ≡ OLt
minOrder-L-OLt _ = refl

@0 minOrder-R-OLt' : ∀ o → minOrder o OLt ≡ OLt
minOrder-R-OLt' OLt = refl
minOrder-R-OLt' OLe = refl
minOrder-R-OLt' OUn = refl

@0 rowNth-joinRows-OLt-L' :
  ∀ p r1 r2 → rowNth p r1 ≡ OLt → rowNth p (joinRows r1 r2) ≡ OLt
rowNth-joinRows-OLt-L' _       []       _        ()
rowNth-joinRows-OLt-L' p       (x ∷ xs) []       h = h
rowNth-joinRows-OLt-L' Zero    (x ∷ _)  (_ ∷ _)  h rewrite h = refl
rowNth-joinRows-OLt-L' (Suc p) (_ ∷ xs) (_ ∷ ys) h = rowNth-joinRows-OLt-L' p xs ys h

@0 rowNth-joinRows-OLt-R' :
  ∀ p r1 r2 → rowNth p r2 ≡ OLt → rowNth p (joinRows r1 r2) ≡ OLt
rowNth-joinRows-OLt-R' _       []       _        h = h
rowNth-joinRows-OLt-R' _       (_ ∷ _)  []       ()
rowNth-joinRows-OLt-R' Zero    (x ∷ _)  (y ∷ _)  h rewrite h = minOrder-R-OLt' x
rowNth-joinRows-OLt-R' (Suc p) (_ ∷ xs) (_ ∷ ys) h = rowNth-joinRows-OLt-R' p xs ys h

-- Matching between a source `DescentStatus` and a production `SizeRow` at column `p`.
@0 StatusMatchesRow : DescentStatus → SizeRow → Set
StatusMatchesRow DSUnknown    _ = ⊤
StatusMatchesRow (DSParam p)  r = NonIncreasing (rowNth p r)
StatusMatchesRow (DSStrict p) r = rowNth p r ≡ OLt

-- Pointwise soundness of a production `SizeEnv` with respect to a source `DescentCtx`.
@0 SizeEnvSound : DescentCtx α → SizeEnv α → Set
SizeEnvSound {α = α} ctx env =
  ∀ (v : NameIn α) → StatusMatchesRow (lookupDC ctx v) (lookupSizeEnv env v)

-- Elementwise alignment between source `SourcePatAlias`es and production `PatEq`s.
data PatEqsAligned {@0 α : Scope Name} : List (SourcePatAlias α) → List (PatEq α) → Set where
  peaNil  : PatEqsAligned [] []
  peaCons : ∀ {dn cn args sc als eqs} →
            PatEqsAligned als eqs →
            PatEqsAligned (MkSourcePatAlias dn cn args sc ∷ als)
                          (MkPatEq dn cn args sc ∷ eqs)

@0 findPatEq-aligned :
  ∀ {als : List (SourcePatAlias α)} {eqs : List (PatEq α)}
    (dn : NameData) (cn : NameDataCon dn) (args : List (NameIn α)) →
  PatEqsAligned als eqs →
  findPatEq dn cn args eqs ≡ findSourceAlias dn cn args als
findPatEq-aligned _ _ _ peaNil = refl
findPatEq-aligned dn cn args (peaCons {dn = dn'} {cn = cn'} {args = args'} {sc = sc} rest)
  with decIn (proj₂ dn) (proj₂ dn')
... | False ⟨ _ ⟩ = findPatEq-aligned dn cn args rest
... | True ⟨ refl ⟩ with value (decInR (proj₂ cn) (proj₂ cn')) && eqNameList args args'
... | True  = refl
... | False = findPatEq-aligned dn cn args rest

@0 sourceTermAlias-sound :
  ∀ {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} {t : Term α} {v : NameIn α} →
  PatEqsAligned als eqs →
  SourceTermAlias als t v →
  evalTermVar eqs t ≡ Just v
@0 sourceTermSAlias-sound :
  ∀ {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} {us : TermS α rβ} {vs : List (NameIn α)} →
  PatEqsAligned als eqs →
  SourceTermSAlias als us vs →
  evalTermVars eqs us ≡ Just vs

sourceTermAlias-sound _ (staVar _) = refl
sourceTermAlias-sound hal (staAnn h) = sourceTermAlias-sound hal h
sourceTermAlias-sound hal (staCon {d = d} {c = c} {args = args} {vs = vs} hargs hfind)
  rewrite sourceTermSAlias-sound hal hargs
        | findPatEq-aligned d c vs hal
        | hfind = refl

sourceTermSAlias-sound _ stsaNil = refl
sourceTermSAlias-sound hal (stsaCons hu hus)
  rewrite sourceTermAlias-sound hal hu
        | sourceTermSAlias-sound hal hus = refl

-- Soundness of `HasStrictInDC` against production `nullaryRow`.
opaque
  unfolding ScopeThings RScope lookupDC lookupSizeEnv

  @0 hasStrictInDC-nullaryRow :
    ∀ {ar p} {ctx : DescentCtx α} {env : SizeEnv α} →
    SizeEnvSound ctx env →
    HasStrictInDC ctx p →
    rowNth p (nullaryRow ar env) ≡ OLt
  hasStrictInDC-nullaryRow {ar = ar} {p = p} {ctx = DCExtend {x = x} (DSStrict .p) ctx} {env = SEExtend r env} hS hsHere =
    let hr : rowNth p r ≡ OLt
        hr = hS (⟨ x ⟩ inHere)
    in rowNth-joinRows-OLt-L' p (appStrictRow r) (nullaryRow ar env) (rowNth-appStrictRow-OLt p r hr)
  hasStrictInDC-nullaryRow {ar = ar} {p = p} {ctx = DCExtend {x = x} st ctx} {env = SEExtend r env} hS (hsThere h) =
    let hS' : SizeEnvSound ctx env
        hS' v = hS (weakenNameIn (subBindDrop subRefl) v)
    in rowNth-joinRows-OLt-R' p (appStrictRow r) (nullaryRow ar env) (hasStrictInDC-nullaryRow {ar = ar} {env = env} hS' h)

------------------------------------------------------------------------
-- 6. MAIN PART I SOUNDNESS THEOREMS

@0 strictSubterm-sound :
  ∀ {ar p} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} {t : Term α} →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  StrictSubterm ctx als p t →
  rowNth p (termSizeRow ar env eqs t) ≡ OLt
strictSubterm-sound hS _ (ssVar {v = v} eq) =
  transport (λ st → StatusMatchesRow st (lookupSizeEnv _ v)) eq (hS v)
strictSubterm-sound hS hal (ssAnn h) =
  strictSubterm-sound hS hal h
strictSubterm-sound {ar = ar} {p = p} {env = env} {eqs = eqs} hS hal (ssApp {u = u} h) =
  rowNth-appStrictRow-OLt p (termSizeRow ar env eqs u) (strictSubterm-sound {ar = ar} hS hal h)
strictSubterm-sound {ar = ar} {p = p} {env = env} {eqs = eqs} hS hal (ssNullary {d = d} {c = c} {args = args} hargs hs)
  rewrite sourceTermSAlias-sound hal hargs =
    go (findPatEq d c [] eqs) (hasStrictInDC-nullaryRow {ar = ar} hS hs)
  where
    @0 go : ∀ m → rowNth p (nullaryRow ar env) ≡ OLt →
            rowNth p (maybe (nullaryRow ar env) (λ sc → joinRows (nullaryRow ar env) (lookupSizeEnv env sc)) m) ≡ OLt
    go Nothing  hb = hb
    go (Just s) hb = rowNth-joinRows-OLt-L' p (nullaryRow ar env) (lookupSizeEnv env s) hb
strictSubterm-sound {ar = ar} {p = p} {env = env} hS hal (ssAlias {d = d} {c = c} {args = args} {v = v} {vs = vs} {sc = sc} hargs hfind hsc)
  rewrite sourceTermSAlias-sound hal hargs
        | findPatEq-aligned d c (v ∷ vs) hal
        | hfind =
  transport (λ st → StatusMatchesRow st (lookupSizeEnv env sc)) hsc (hS sc)

@0 weakSubterm-sound :
  ∀ {ar p} {ctx : DescentCtx α} {env : SizeEnv α}
    {als : List (SourcePatAlias α)} {eqs : List (PatEq α)} {t : Term α} →
  SizeEnvSound ctx env →
  PatEqsAligned als eqs →
  WeakSubterm ctx als p t →
  NonIncreasing (rowNth p (termSizeRow ar env eqs t))
weakSubterm-sound hS _ (wsParam {v = v} eq) =
  transport (λ st → StatusMatchesRow st (lookupSizeEnv _ v)) eq (hS v)
weakSubterm-sound {ar = ar} hS hal (wsStrict h) =
  transport NonIncreasing (sym (strictSubterm-sound {ar = ar} hS hal h)) niLt
weakSubterm-sound hS hal (wsAnn h) = weakSubterm-sound hS hal h
weakSubterm-sound {env = env} hS hal (wsAlias {d = d} {c = c} {v = v} {vs = vs} {sc = sc} hargs hfind hsc)
  rewrite sourceTermSAlias-sound hal hargs
        | findPatEq-aligned d c (v ∷ vs) hal
        | hfind =
  transport (λ st → StatusMatchesRow st (lookupSizeEnv env sc)) hsc (hS sc)
