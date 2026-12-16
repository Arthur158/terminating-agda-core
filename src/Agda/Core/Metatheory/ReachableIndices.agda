{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.StableConversion using (TermEq; terms; common)
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-idem; ReducesTo-refl-Data; ReducesTo-refl-DataCon; ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDefNone; EvCRec; EvCSort; EvCLevel; EvCPrimTy)

module Agda.Core.Metatheory.ReachableIndices
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private
  @0 back : ∀ {u v w} → ReducesTo CtxEmpty u v → ReducesTo CtxEmpty v w → ReducesTo CtxEmpty u w
  back r t = transport (ReducesTo _ _) (ReducesTo-idem r t) r

-- Keep each comparison at its own left parameters. Composing the
-- conversions directly would require dependent transport.
module Family (d : NameData) where
  Pars = TermS mempty (dataParScope d)
  Indices = TermS mempty (dataIxScope d)

  data Path : Pars → Indices → Pars → Indices → Set where
    origin : ∀ {ps is} → Path ps is ps is
    link : ∀ {ps qs rs is js ks}
      → CtxEmpty ⊢ˢ ps ⇔ qs ∶ instDataParTel (sigData sig d)
      → CtxEmpty ⊢ˢ is ⇔ js ∶ instDataIxTel (sigData sig d) ps
      → Path qs js rs ks → Path ps is rs ks

  data At (qs : Pars) (js : Indices) (u : Term mempty) : Set where
    at-data : ∀ {ps is} → ReducesTo CtxEmpty u (TData d ps is)
      → Path ps is qs js → At qs js u

  record Reached (c : NameDataCon d) (us : TermS mempty (dataFieldScope c))
      (qs : Pars) (js : Indices) : Set where
    constructor reached
    field
      @0 pars : Pars
      @0 fields : CtxEmpty ⊢ˢ us ∶ instConIndTel (sigCons sig d c) pars
      @0 path : Path pars (instConIx (sigCons sig d c) pars us) qs js

  @0 rewind : ∀ {u v qs js} → CtxEmpty ⊢ u ≅ᵀᵐ v → At qs js v → At qs js u
  rewind CTRefl h = h
  rewind (CTNeu n) (at-data t _) with ReducesTo-det t (neutral n)
  ... | refl with n
  ...   | ()
  rewind (CTRedR r cv) (at-data t h) with ReducesTo-det r t
  ... | refl = rewind cv (at-data ReducesTo-refl-Data h)
  rewind (CTRedL r cv) h with rewind cv h
  ... | at-data t p = at-data (back r t) p
  rewind (CTData _ ps is) (at-data t h) with ReducesTo-det t ReducesTo-refl-Data
  ... | refl = at-data ReducesTo-refl-Data (link ps is h)
  rewind (CTRec _ _) (at-data t _) with ReducesTo-det t (evalC-reduces EvCRec)
  ... | ()
  rewind (CTPi _ _) (at-data t _) with ReducesTo-det t ReducesTo-refl-Pi
  ... | ()
  rewind (CTSort _) (at-data t _) with ReducesTo-det t (evalC-reduces EvCSort)
  ... | ()
  rewind CTLevel (at-data t _) with ReducesTo-det t (evalC-reduces EvCLevel)
  ... | ()
  rewind (CTPrimTy _ _ _) (at-data t _) with ReducesTo-det t (evalC-reduces EvCPrimTy)
  ... | ()

  @0 recover : ∀ {c us a qs js} → CtxEmpty ⊢ TDataCon {d = d} c us ∶ a
    → At qs js (unType a) → Reached c us qs js
  recover (TyConv t CTypeRefl) h = recover t h
  recover (TyConv t (CType _ cv)) h = recover t (rewind cv h)
  recover (TyDataCon t) (at-data r h) with ReducesTo-det r ReducesTo-refl-Data
  ... | refl = reached _ t h

  @0 reachable : ∀ {c us s qs js} → CtxEmpty ⊢ TDataCon {d = d} c us ∶ El s (TData d qs js)
    → Reached c us qs js
  reachable t = recover t (at-data ReducesTo-refl-Data origin)

-- A computational datatype comparison preserves the constructor tag.
-- Its fields need not be syntactically identical.
module Tag (d : NameData) (c : NameDataCon d) where
  Args = TermS mempty (dataFieldScope c)

  data Seen (u : Term mempty) : Set where
    exposes : ∀ {us : Args} → ReducesTo CtxEmpty u (TDataCon c us) → Seen u

  -- Each comparison has its own parameter spine. The tail of a field
  -- telescope is instantiated at the left fields of that comparison.
  data Fields : Args → Args → Set where
    identical : ∀ {us} → Fields us us
    compare-fields : ∀ {ps us vs ws}
      → CtxEmpty ⊢ˢ us ⇔ vs ∶ instConIndTel (sigCons sig d c) ps
      → Fields vs ws → Fields us ws

  data Leads (vs : Args) (u : Term mempty) : Set where
    leads : ∀ {us} → ReducesTo CtxEmpty u (TDataCon c us) → Fields us vs → Leads vs u

  @0 rewind-fields : ∀ {s ps is u v vs} → isPropSort s ≡ False
    → CtxEmpty ⊢ u ≅ v ∶ El s (TData d ps is) → Leads vs v → Leads vs u
  rewind-fields np CRefl h = h
  rewind-fields np (CPropIrrel p) _ with trans (sym np) p
  ... | ()
  rewind-fields np (CNeu n) (leads r _) with ReducesTo-det r (neutral n)
  ... | refl with n
  ...   | ()
  rewind-fields np (CTyRed r cv) h with ReducesTo-det r ReducesTo-refl-Data
  ... | refl = rewind-fields np cv h
  rewind-fields np (CRedL r cv) h with rewind-fields np cv h
  ... | leads t p = leads (back r t) p
  rewind-fields np (CRedR r cv) (leads t p) with ReducesTo-det r t
  ... | refl = rewind-fields np cv (leads ReducesTo-refl-DataCon p)
  rewind-fields np (CDataCon _ {pars = ps} cs) (leads r p)
    with ReducesTo-det r ReducesTo-refl-DataCon
  ... | refl = leads ReducesTo-refl-DataCon (compare-fields {ps = ps} cs p)

  @0 invert-fields : ∀ {u us vs} → ReducesTo CtxEmpty u (TDataCon c us)
    → Leads vs u → Fields us vs
  invert-fields r (leads t p) with ReducesTo-det r t
  ... | refl = p

  @0 rewind-tag : ∀ {s ps is u v} → isPropSort s ≡ False
    → CtxEmpty ⊢ u ≅ v ∶ El s (TData d ps is) → Seen v → Seen u
  rewind-tag np cv (exposes r) with rewind-fields np cv (leads r identical)
  ... | leads t _ = exposes t

-- A bare opaque definition is also rigid. A neutral comparison
-- ending at that definition must be CNDef, even in a signature with
-- other definitions and arbitrary elimination spines.
module Constant (d : NameData) (f : NameIn defScope) (ax : getBody sig f ≡ Nothing) where
  @0 stops : Term mempty → Set
  stops u = ReducesTo CtxEmpty u (TDef f)

  @0 rewind-def : ∀ {s ps is u v} → isPropSort s ≡ False
    → CtxEmpty ⊢ u ≅ v ∶ El s (TData d ps is) → stops v → stops u
  rewind-def np CRefl r = r
  rewind-def np (CPropIrrel p) _ with trans (sym np) p
  ... | ()
  rewind-def np (CNeu n) t with ReducesTo-det t (neutral n)
  ... | refl with n
  ...   | CNDef _ = evalC-reduces (EvCDefNone ax)
  rewind-def np (CTyRed r cv) t with ReducesTo-det r ReducesTo-refl-Data
  ... | refl = rewind-def np cv t
  rewind-def np (CRedL r cv) t = back r (rewind-def np cv t)
  rewind-def np (CRedR r cv) t with ReducesTo-det r t
  ... | refl = rewind-def np cv (evalC-reduces (EvCDefNone ax))
  rewind-def np (CDataCon _ _) t with ReducesTo-det t ReducesTo-refl-DataCon
  ... | ()

@0 Preserves : NameData → (Term mempty → Set) → Set
Preserves b P = ∀ {s ps js u v} → isPropSort s ≡ False
  → CtxEmpty ⊢ u ≅ v ∶ El s (TData b ps js) → P v → P u

-- Select an index even when its type depends on earlier indices.
data Slot : (@0 r : RScope Name) → Set where
  first : ∀ {@0 x r} → Slot (x ◂ r)
  next : ∀ {@0 x r} → Slot r → Slot (x ◂ r)

data AtData (b : NameData) : Type mempty → Set where
  computational : ∀ {s ps js} → isPropSort s ≡ False → AtData b (El s (TData b ps js))

opaque
  unfolding ScopeThings RScope

  @0 read-index : ∀ {@0 r} → Slot r → TermS mempty r → Term mempty
  read-index first (TSCons u _) = u
  read-index (next i) (TSCons _ us) = read-index i us

  -- Check the sort at every possible left prefix, including untyped
  -- intermediate spines introduced by raw conversion.
  @0 Computational : ∀ {@0 r} → Slot r → NameData → Telescope mempty r → Set
  Computational first b (ExtendTel _ _ a _) = AtData b a
  Computational (next i) b (ExtendTel _ x _ tel) =
    (u : Term (mempty {{iMonoidScope}})) → Computational i b (substTelescope (idSubst (singScope CtxEmpty) ▹ x ↦ u) tel)

  @0 project-index : ∀ {@0 r} (i : Slot r) {b} {us vs tel}
    (P : Term mempty → Set) → Preserves b P
    → Computational i b tel → CtxEmpty ⊢ˢ us ⇔ vs ∶ tel
    → P (read-index i vs) → P (read-index i us)
  project-index first {tel = ExtendTel _ _ _ _} P keep
    (computational np) (CSCons cv _) = keep np cv
  project-index (next i) P keep h (CSCons {u = u} _ cs) = project-index i P keep (h u) cs

-- Project a path to one computational slot. No transitivity of raw
-- conversion is assumed, even when the intermediate types differ.
data Chain (b : NameData) : Term mempty → Term mempty → Set where
  stop : ∀ {u} → Chain b u u
  more : ∀ {s ps js u v w} → isPropSort s ≡ False
    → CtxEmpty ⊢ u ≅ v ∶ El s (TData b ps js) → Chain b v w → Chain b u w

@0 carry : ∀ {b u v} (P : Term mempty → Set) → Preserves b P → Chain b u v → P v → P u
carry P keep stop h = h
carry P keep (more np cv p) h = keep np cv (carry P keep p h)

@0 inject : ∀ {b u v} {c : NameDataCon b} {us vs}
  → Chain b u v
  → ReducesTo CtxEmpty u (TDataCon c us) → ReducesTo CtxEmpty v (TDataCon c vs)
  → Tag.Fields b c us vs
inject {b} {c = c} {vs = vs} p r t = Tag.invert-fields b c r
  (carry (Tag.Leads b c vs) (Tag.rewind-fields b c) p (Tag.leads t Tag.identical))

-- At any depth, a chain ending at a nullary constructor gives a
-- typed equation once both endpoints have typings at the same type.
@0 chain-equation : ∀ {b u v a} {c : NameDataCon b}
  {args : TermS mempty (dataFieldScope c)}
  → ((xs : TermS mempty (dataFieldScope c)) → xs ≡ args)
  → Chain b u v → ReducesTo CtxEmpty v (TDataCon c args)
  → CtxEmpty ⊢ unType a ∶ sortType (typeSort a)
  → CtxEmpty ⊢ u ∶ a → CtxEmpty ⊢ v ∶ a → TermEq CtxEmpty a u v
chain-equation {b} {c = c} unique p r ta tu tv
  with carry (Tag.Seen b c) (Tag.rewind-tag b c) p (Tag.exposes r)
... | Tag.exposes {us = us} t with unique us
...   | refl = terms ta tu tv (common t r tt)

module Observe (d : NameData) (i : Slot (dataIxScope d)) (b : NameData)
  (computes : ∀ ps → Computational i b (instDataIxTel (sigData sig d) ps)) where
  open Family d
  @0 propagate : ∀ {ps qs is js} (P : Term mempty → Set) → Preserves b P
    → Path ps is qs js → P (read-index i js) → P (read-index i is)
  propagate P keep origin h = h
  propagate P keep (link {ps = ps} _ cs p) h =
    project-index i P keep (computes ps) cs (propagate P keep p h)

  @0 follow : ∀ {ps qs is js} {c : NameDataCon b}
    → Path ps is qs js → Tag.Seen b c (read-index i js) → Tag.Seen b c (read-index i is)
  follow {c = c} = propagate (Tag.Seen b c) (Tag.rewind-tag b c)

  @0 opaque-index : ∀ {ps qs is js f} → getBody sig f ≡ Nothing → Path ps is qs js
    → ReducesTo CtxEmpty (read-index i js) (TDef f)
    → ReducesTo CtxEmpty (read-index i is) (TDef f)
  opaque-index {f = f} ax = propagate (Constant.stops b f ax) (Constant.rewind-def b f ax)

  -- For nullary constructors the tag determines the whole value. Keep
  -- endpoint typing explicit since Path contains raw comparisons.
  @0 equation : ∀ {ps qs is js a} {c : NameDataCon b}
    {args : TermS mempty (dataFieldScope c)}
    → ((xs : TermS mempty (dataFieldScope c)) → xs ≡ args)
    → Path ps is qs js → ReducesTo CtxEmpty (read-index i js) (TDataCon c args)
    → CtxEmpty ⊢ unType a ∶ sortType (typeSort a)
    → CtxEmpty ⊢ read-index i is ∶ a → CtxEmpty ⊢ read-index i js ∶ a
    → TermEq CtxEmpty a (read-index i is) (read-index i js)
  equation {js = js} unique path = chain-equation unique
    (propagate (λ u → Chain b u (read-index i js)) more path stop)

  @0 conflict : ∀ {ps qs is js} {c c' : NameDataCon b}
    {us : TermS mempty (dataFieldScope c)} {vs : TermS mempty (dataFieldScope c')}
    → (c ≡ c' → ⊥) → Path ps is qs js
    → ReducesTo CtxEmpty (read-index i is) (TDataCon c us)
    → ReducesTo CtxEmpty (read-index i js) (TDataCon c' vs) → ⊥
  conflict ne path r t with follow path (Tag.exposes t)
  ... | Tag.exposes h with ReducesTo-det r h
  ...   | refl = ne refl

module Project (d : NameData) (b : NameData) where
  open Family d
  @0 index-chain : (i : Slot (dataIxScope d))
    → (∀ ps → Computational i b (instDataIxTel (sigData sig d) ps))
    → ∀ {ps qs is js} → Path ps is qs js → Chain b (read-index i is) (read-index i js)
  index-chain i comp {js = js} p = Observe.propagate d i b comp
    (λ u → Chain b u (read-index i js)) more p stop

  @0 parameter-chain : (i : Slot (dataParScope d))
    → Computational i b (instDataParTel (sigData sig d))
    → ∀ {ps qs is js} → Path ps is qs js → Chain b (read-index i ps) (read-index i qs)
  parameter-chain i comp origin = stop
  parameter-chain i comp {qs = qs} (link cs _ p) =
    project-index i (λ u → Chain b u (read-index i qs)) more comp cs (parameter-chain i comp p)

  @0 field-chain : {c : NameDataCon d} (i : Slot (dataFieldScope c))
    → (∀ ps → Computational i b (instConIndTel (sigCons sig d c) ps))
    → ∀ {us vs} → Tag.Fields d c us vs → Chain b (read-index i us) (read-index i vs)
  field-chain i comp Tag.identical = stop
  field-chain i comp {vs = vs} (Tag.compare-fields {ps = ps} cs p) =
    project-index i (λ u → Chain b u (read-index i vs)) more (comp ps) cs (field-chain i comp p)
