{-# OPTIONS --erasure #-}

-- Follow a dependent slot through conversions at the actual left
-- prefixes. Only the final field type needs a known datatype head.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.StableConversion using (TermEq)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReachableIndices
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (ReducesTo-refl-Data; ReducesTo-refl-Rec; ReducesTo-refl-Sort;
         ReducesTo-refl-Pi; ReducesTo-refl-Level; ReducesTo-refl-PrimTy)

module Agda.Core.Metatheory.DependentIndices
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 r : RScope Name

opaque
  unfolding ScopeThings RScope read-index

  @0 slot-type : Slot r → Telescope mempty r → TermS mempty r → Type mempty
  slot-type first (ExtendTel _ _ a _) (TSCons _ _) = a
  slot-type (next i) (ExtendTel _ x _ tel) (TSCons u us) =
    slot-type i (substTelescope (idSubst (singScope CtxEmpty) ▹ x ↦ u) tel) us

  @0 slot-conv : ∀ (i : Slot r) {us vs tel} → CtxEmpty ⊢ˢ us ⇔ vs ∶ tel
    → CtxEmpty ⊢ read-index i us ≅ read-index i vs ∶ slot-type i tel us
  slot-conv first (CSCons cv _) = cv
  slot-conv (next i) (CSCons _ cs) = slot-conv i cs

-- Exposing the head of the comparison type is admissible. In
-- particular CTyRed must expose the same head by determinism.
@0 expose : ∀ {u v s a b ps js} → ReducesTo CtxEmpty a (TData b ps js)
  → CtxEmpty ⊢ u ≅ v ∶ El s a → CtxEmpty ⊢ u ≅ v ∶ El s (TData b ps js)
expose r CRefl = CRefl
expose r (CPropIrrel p) = CPropIrrel p
expose r (CNeu n) = CNeu n
expose r (CTyRed t cv) with ReducesTo-det t r
... | refl = cv
expose r (CRedL t cv) = CRedL t (expose r cv)
expose r (CRedR t cv) = CRedR t (expose r cv)
expose r (CDataCon c cs) with ReducesTo-det r ReducesTo-refl-Data
... | refl = CDataCon c cs
expose r (CFunEta _) with ReducesTo-det r ReducesTo-refl-Pi
... | ()
expose r (CRecEta _ _ _ _) with ReducesTo-det r ReducesTo-refl-Rec
... | ()
expose r (CRecCon _ _) with ReducesTo-det r ReducesTo-refl-Rec
... | ()
expose r (CTypeTerm _) with ReducesTo-det r ReducesTo-refl-Sort
... | ()
expose r (CLevel _ _) with ReducesTo-det r ReducesTo-refl-Level
... | ()
expose r (CLit _ _ _ _ _) with ReducesTo-det r ReducesTo-refl-PrimTy
... | ()

@0 universe : ∀ {u v s l} → isPropSort s ≡ False
  → CtxEmpty ⊢ u ≅ v ∶ El s (TSort l) → CtxEmpty ⊢ u ≅ᵀᵐ v
universe np CRefl = CTRefl
universe np (CPropIrrel p) with trans (sym np) p
... | ()
universe np (CNeu n) = CTNeu n
universe np (CTyRed r cv) with ReducesTo-det r ReducesTo-refl-Sort
... | refl = universe np cv
universe np (CRedL r cv) = CTRedL r (universe np cv)
universe np (CRedR r cv) = CTRedR r (universe np cv)
universe np (CTypeTerm cv) = cv

-- The comparisons of the type and the payload must come from the
-- same step. In particular neither position may use proof irrelevance.
record Layer (s : Sort mempty) (i : Slot r) (F : TermS mempty r → Term mempty)
    (us vs : TermS mempty r) : Set where
  constructor layer
  field
    @0 computational-sort : isPropSort s ≡ False
    @0 type-step : CtxEmpty ⊢ F us ≅ᵀᵐ F vs
    @0 value-step : CtxEmpty ⊢ read-index i us ≅ read-index i vs ∶ El s (F us)

data Kind (l : Sort mempty) : Type mempty → Set where
  kind : ∀ {s} → isPropSort s ≡ False → Kind l (El s (TSort l))

data Payload (s : Sort mempty) (u : Term mempty) : Type mempty → Set where
  payload : isPropSort s ≡ False → Payload s u (El s u)

-- Specialization to a value whose type is supplied by another slot.
@0 from-type-slot : ∀ (j i : Slot r) {s us vs tel}
  → Kind s (slot-type j tel us)
  → Payload s (read-index j us) (slot-type i tel us)
  → CtxEmpty ⊢ˢ us ⇔ vs ∶ tel → Layer s i (read-index j) us vs
from-type-slot j i {s} {us} {vs} k p cs = assemble k p (slot-conv j cs) (slot-conv i cs)
  where
    @0 assemble : ∀ {a b} → Kind s a → Payload s (read-index j us) b
      → CtxEmpty ⊢ read-index j us ≅ read-index j vs ∶ a
      → CtxEmpty ⊢ read-index i us ≅ read-index i vs ∶ b
      → Layer s i (read-index j) us vs
    assemble (kind np) (payload nq) cv w = layer nq (universe np cv) w

data Trace (s : Sort mempty) (i : Slot r) (F : TermS mempty r → Term mempty)
    : TermS mempty r → TermS mempty r → Set where
  end : ∀ {us} → Trace s i F us us
  cons : ∀ {us vs ws} → Layer s i F us vs → Trace s i F vs ws → Trace s i F us ws

@0 fields : ∀ {d : NameData} {c : NameDataCon d}
  {i : Slot (dataFieldScope c)} {s F} {us vs}
  → (∀ {xs ys} ps → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instConIndTel (sigCons sig d c) ps
                    → Layer s i F xs ys)
  → Tag.Fields d c us vs → Trace s i F us vs
fields make Tag.identical = end
fields make (Tag.compare-fields {ps = ps} cs rest) = cons (make ps cs) (fields make rest)

@0 indices : ∀ {d : NameData} {i : Slot (dataIxScope d)} {s F} {us vs ps qs}
  → (∀ {xs ys} rs → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instDataIxTel (sigData sig d) rs
                    → Layer s i F xs ys)
  → Family.Path d ps us qs vs → Trace s i F us vs
indices make Family.origin = end
indices make (Family.link {ps = ps} _ cs rest) = cons (make ps cs) (indices make rest)

-- Replay individual casts at the same universe as the payload.
-- No transitivity principle for raw type comparisons is used.
@0 move : ∀ {i : Slot r} {s F us vs u}
  → Trace s i F us vs → CtxEmpty ⊢ u ∶ El s (F us) → CtxEmpty ⊢ u ∶ El s (F vs)
move end t = t
move (cons (layer _ cv _) rest) t = move rest (TyConv t (CType CSortRefl cv))

-- Rewind the type path before exposing the payload comparison. No
-- datatype-head assumption is needed on unrelated instantiations.
module Recover (b : NameData) where
  open Family b
  @0 rewind-trace : ∀ {i : Slot r} {s F us vs ps js}
    → Trace s i F us vs → At ps js (F vs)
    → At ps js (F us) × Chain b (read-index i us) (read-index i vs)
  rewind-trace end h = h , stop
  rewind-trace (cons (layer np cv w) rest) h with rewind-trace rest h
  ... | k , p with rewind cv k
  ...   | a@(at-data t _) = a , more np (expose t w) p

  @0 project : ∀ {i : Slot r} {s F us vs ps js}
    → Trace s i F us vs → ReducesTo CtxEmpty (F vs) (TData b ps js)
    → Chain b (read-index i us) (read-index i vs)
  project p t = snd (rewind-trace p (at-data t origin))

  @0 equation : ∀ {i : Slot r} {s F us vs ps js} {c : NameDataCon b}
    {args : TermS mempty (dataFieldScope c)}
    → ((xs : TermS mempty (dataFieldScope c)) → xs ≡ args)
    → Trace s i F us vs → ReducesTo CtxEmpty (F vs) (TData b ps js)
    → ReducesTo CtxEmpty (read-index i vs) (TDataCon c args)
    → CtxEmpty ⊢ F vs ∶ sortType s
    → CtxEmpty ⊢ read-index i us ∶ El s (F us)
    → CtxEmpty ⊢ read-index i vs ∶ El s (F vs)
    → TermEq CtxEmpty (El s (F vs)) (read-index i us) (read-index i vs)
  equation unique p t r ta tu tv =
    chain-equation unique (project p t) r ta (move p tu) tv

-- A family can compute its result type by inspecting an earlier
-- field. Only require its behavior on the selected constructor.
module Computed (j i : Slot r) (s : Sort mempty) (f : Term mempty → Term mempty)
  (d : NameData) (c : NameDataCon d) (result : Term mempty)
  (run : ∀ {u} → Tag.Seen d c u → ReducesTo CtxEmpty (f u) result) where

  @0 family : TermS mempty r → Term mempty
  family us = f (read-index j us)

  @0 selected : TermS mempty r → Set
  selected us = Tag.Seen d c (read-index j us)

  @0 compare-step : ∀ {us vs tel}
    → Computational j d tel → Payload s (family us) (slot-type i tel us)
    → CtxEmpty ⊢ˢ us ⇔ vs ∶ tel → selected vs
    → selected us × Layer s i family us vs
  compare-step {us} {vs} comp p cs h =
    let k = project-index j (Tag.Seen d c) (Tag.rewind-tag d c) comp cs h
    in k , build p (slot-conv i cs) (CTRedL (run k) (CTRedR (run h) CTRefl))
    where
      @0 build : ∀ {a} → Payload s (family us) a
        → CtxEmpty ⊢ read-index i us ≅ read-index i vs ∶ a
        → CtxEmpty ⊢ family us ≅ᵀᵐ family vs → Layer s i family us vs
      build (payload np) w cv = layer np cv w

  -- Later steps supply the constructor evidence for the preceding
  -- comparison. There is no assumption that all prefixes select c.
  @0 follow-fields : ∀ {b : NameData} {k : NameDataCon b}
    {us vs : TermS mempty (dataFieldScope k)}
    (embed : TermS mempty (dataFieldScope k) → TermS mempty r)
    → (∀ {xs ys} ps → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instConIndTel (sigCons sig b k) ps
       → selected (embed ys) → selected (embed xs) × Layer s i family (embed xs) (embed ys))
    → Tag.Fields b k us vs → selected (embed vs)
    → selected (embed us) × Trace s i family (embed us) (embed vs)
  follow-fields e make Tag.identical h = h , end
  follow-fields e make (Tag.compare-fields {ps = ps} cs rest) h
    with follow-fields e make rest h
  ... | k , p with make ps cs k
  ...   | l , a = l , cons a p

  @0 follow-indices : ∀ {b : NameData} {ps qs}
    {us vs : TermS mempty (dataIxScope b)}
    (embed : TermS mempty (dataIxScope b) → TermS mempty r)
    → (∀ {xs ys} rs → CtxEmpty ⊢ˢ xs ⇔ ys ∶ instDataIxTel (sigData sig b) rs
       → selected (embed ys) → selected (embed xs) × Layer s i family (embed xs) (embed ys))
    → Family.Path b ps us qs vs → selected (embed vs)
    → selected (embed us) × Trace s i family (embed us) (embed vs)
  follow-indices e make Family.origin h = h , end
  follow-indices e make (Family.link {ps = ps} _ cs rest) h
    with follow-indices e make rest h
  ... | k , p with make ps cs k
  ...   | l , a = l , cons a p

  -- Generated guards ask for equality at the original left type.
  -- Transport the declared value back using the selected computation,
  -- without assuming that arbitrary raw conversions are symmetric.
  @0 payload-guard : ∀ {us vs b ps js} {k : NameDataCon b}
    {args : TermS mempty (dataFieldScope k)}
    → ((xs : TermS mempty (dataFieldScope k)) → xs ≡ args)
    → result ≡ TData b ps js
    → selected vs → selected us × Trace s i family us vs
    → ReducesTo CtxEmpty (read-index i vs) (TDataCon k args)
    → CtxEmpty ⊢ family us ∶ sortType s
    → CtxEmpty ⊢ read-index i us ∶ El s (family us)
    → CtxEmpty ⊢ read-index i vs ∶ El s result
    → TermEq CtxEmpty (El s (family us)) (read-index i us) (read-index i vs)
  payload-guard {b = b} unique eq h (left , p) r ta tu tv =
    let path = Recover.project b p (transport (ReducesTo CtxEmpty _) eq (run h))
    in chain-equation unique path r ta tu (TyConv tv (CType CSortRefl (CTRedR (run left) CTRefl)))
