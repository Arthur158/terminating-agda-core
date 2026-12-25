{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax using (Signature)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness

module Agda.Core.Metatheory.RawSignatureExtension where

-- Order is significant. Each old declaration, including its body, stays
-- at the same numeric slot. A suffix may mention earlier declarations.
data Prefix : List RawDefEntry → List RawDefEntry → Set where
  start : ∀ {ys} → Prefix [] ys
  keep : ∀ {x xs ys} → Prefix xs ys → Prefix (x ∷ xs) (x ∷ ys)

private variable
  xs ys zs : List RawDefEntry

@0 same : ∀ xs → Prefix xs xs
same [] = start
same (_ ∷ xs) = keep (same xs)

@0 compose : Prefix xs ys → Prefix ys zs → Prefix xs zs
compose start _ = start
compose (keep p) (keep q) = keep (compose p q)

@0 bound : ∀ {i} → Prefix xs ys → i <ℕ lenL xs → i <ℕ lenL ys
bound (keep p) z<s = z<s
bound (keep p) (s<s h) = s<s (bound p h)

@0 old-lookup : (p : Prefix xs ys) (i : Nat) (h : i <ℕ lenL xs) →
  nthL ys i (bound p h) ≡ nthL xs i h
old-lookup (keep p) zero z<s = refl
old-lookup (keep p) (suc i) (s<s h) = old-lookup p i h

@0 map-all : ∀ {A : Set} {P Q : A → Set} {as} →
  (∀ {x} → P x → Q x) → AllL P as → AllL Q as
map-all f allNil = allNil
map-all f (allCons x xs) = allCons (f x) (map-all f xs)

-- Only new entries have to be scoped in the target.
data New (P : RawDefEntry → Set) : ∀ {xs ys} → Prefix xs ys → Set where
  suffix : ∀ {ys} → AllL P ys → New P (start {ys})
  old : ∀ {x xs ys} {p : Prefix xs ys} → New P p → New P (keep {x} p)

@0 combine : ∀ {P} {p : Prefix xs ys} → AllL P xs → New P p → AllL P ys
combine allNil (suffix h) = h
combine (allCons x xs) (old h) = allCons x (combine xs h)

module Extend {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where
  private
    src = MkRawSignature xs ds rs
    dst = MkRawSignature ys ds rs

  @0 term : ∀ {n t} → RawTermScoped src n t → RawTermScoped dst n t
  @0 ty : ∀ {n a} → RawTypeScoped src n a → RawTypeScoped dst n a
  @0 kind : ∀ {n s} → RawSortScoped src n s → RawSortScoped dst n s
  @0 args : ∀ {n k us} → RawTermSScoped src n k us → RawTermSScoped dst n k us
  @0 branches : ∀ {n cs i bs} → RawBranchesScoped src n cs i bs → RawBranchesScoped dst n cs i bs

  term (rtVar h) = rtVar h
  term (rtDef h) = rtDef (bound p h)
  term (rtData h ps is) = rtData h (args ps) (args is)
  term (rtRec h ps) = rtRec h (args ps)
  term (rtDataCon h k us) = rtDataCon h k (args us)
  term (rtRecCon h us) = rtRecCon h (args us)
  term (rtLam u) = rtLam (term u)
  term (rtApp u v) = rtApp (term u) (term v)
  term (rtProj h k u) = rtProj h k (term u)
  term (rtCase h u bs m) = rtCase h (term u) (branches bs) (ty m)
  term (rtPi a b) = rtPi (ty a) (ty b)
  term (rtSort s) = rtSort (kind s)
  term rtLevel = rtLevel
  term rtLZero = rtLZero
  term (rtLSuc l) = rtLSuc (term l)
  term (rtLMax l k) = rtLMax (term l) (term k)
  term (rtPrimTy t) = rtPrimTy t
  term (rtLit l) = rtLit l
  term (rtLet u v) = rtLet (term u) (term v)
  term (rtAnn u a) = rtAnn (term u) (ty a)

  ty (rtyScoped s t) = rtyScoped (kind s) (term t)
  kind (rssTyp l) = rssTyp (term l)
  kind (rssProp l) = rssProp (term l)
  kind (rssSSet l) = rssSSet (term l)
  kind (rssInf i) = rssInf i
  kind (rssPropInf i) = rssPropInf i
  kind (rssSSetInf i) = rssSSetInf i
  args rtsNil = rtsNil
  args (rtsCons u us) = rtsCons (term u) (args us)
  branches rbsNil = rbsNil
  branches (rbsBranch h u bs) = rbsBranch h (term u) (branches bs)
  branches (rbsAbsurd h bs) = rbsAbsurd h (branches bs)

  @0 tel : ∀ {n ts} → RawTelScoped src n ts → RawTelScoped dst n ts
  tel rtelNil = rtelNil
  tel (rtelCons a bs) = rtelCons (ty a) (tel bs)

  @0 body : ∀ {b} → RawSigDefScoped src b → RawSigDefScoped dst b
  body rsdAxiom = rsdAxiom
  body (rsdFun t) = rsdFun (term t)

  @0 signature : RawSignatureScoped src → New (RawDefEntryScoped dst) p → RawSignatureScoped dst
  signature (rawSignatureScoped defs datas recs) new = rawSignatureScoped
    (combine (map-all (λ { (rawDefEntryScoped a b) → rawDefEntryScoped (ty a) (body b) }) defs) new)
    (map-all (λ { (rawDataEntryScoped s ps is cs) → rawDataEntryScoped (kind s) (tel ps) (tel is)
      (map-all (λ { (rawConEntryScoped fs ix) → rawConEntryScoped (tel fs) (args ix) }) cs) }) datas)
    (map-all (λ { (rawRecEntryScoped s ps fs) → rawRecEntryScoped (kind s) (tel ps) (tel fs) }) recs)

open import Agda.Core.Metatheory.RawDefinitionDependencies using
  (RawDefOrder; RawDefsOrdered; rdoCons; rawCheckAcyclic; raw-acyclic-check-sound; raw-acyclic-check-complete)

-- Preserve the declaration numbers used by the order, including for
-- additions after an already extended prefix. No fresh analysis of the
-- old bodies is needed. This concerns body dependencies only.
@0 NewOrder : RawDefOrder → Nat → Prefix xs ys → Set
NewOrder ord i (start {ys}) = RawDefsOrdered ord i ys
NewOrder ord i (keep p) = NewOrder ord (suc i) p

@0 ordered : ∀ {ord i} (p : Prefix xs ys) →
  RawDefsOrdered ord i xs → NewOrder ord i p → RawDefsOrdered ord i ys
ordered start _ extra = extra
ordered (keep p) (rdoCons h hs) extra = rdoCons h (ordered p hs extra)

@0 acyclic : ∀ {ord} (p : Prefix xs ys) ds rs →
  rawCheckAcyclic (MkRawSignature xs ds rs) ord ≡ True → NewOrder ord 0 p →
  rawCheckAcyclic (MkRawSignature ys ds rs) ord ≡ True
acyclic {xs = xs} {ys} {ord} p ds rs eq extra =
  raw-acyclic-check-complete {rs = MkRawSignature ys ds rs} {ord}
    (ordered p (raw-acyclic-check-sound (MkRawSignature xs ds rs) ord eq) extra)

@0 scope-success : (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) →
  let target = MkRawSignature ys ds rs in
  RawSignatureScoped (MkRawSignature xs ds rs) → New (RawDefEntryScoped target) p →
  Σ[ sig ∈ Signature {{SC.buildGlobals target}} ] (SC.Scoped.scopeCheckSignature target ≡ Right sig)
scope-success p ds rs src new = scopeCheckSignature-complete _ (Extend.signature p ds rs src new)

@0 Slot : List RawDefEntry → Set
Slot xs = NameIn (SC.listToScope rawDefName xs)

opaque
  unfolding ScopeThings SC.listToScope SC.lookupList
  @0 embed : Prefix xs ys → Slot xs → Slot ys
  embed start (⟨ _ ⟩ (_ ⟨ () ⟩))
  embed (keep p) (⟨ x ⟩ (Zero ⟨ IsZero e ⟩)) = ⟨ x ⟩ (Zero ⟨ IsZero e ⟩)
  embed (keep p) (⟨ x ⟩ (Suc i ⟨ IsSuc h ⟩)) with embed p (⟨ x ⟩ (i ⟨ h ⟩))
  ... | ⟨ y ⟩ (j ⟨ k ⟩) = ⟨ y ⟩ (Suc j ⟨ IsSuc k ⟩)

  @0 embed-lookup : (p : Prefix xs ys) (i : Slot xs) →
    SC.lookupList {f = rawDefName} ys (embed p i) ≡ SC.lookupList {f = rawDefName} xs i
  embed-lookup start (⟨ _ ⟩ (_ ⟨ () ⟩))
  embed-lookup (keep p) (⟨ x ⟩ (Zero ⟨ IsZero e ⟩)) = refl
  embed-lookup (keep p) (⟨ x ⟩ (Suc i ⟨ IsSuc h ⟩))
    with embed p (⟨ x ⟩ (i ⟨ h ⟩)) | embed-lookup p (⟨ x ⟩ (i ⟨ h ⟩))
  ... | ⟨ y ⟩ (j ⟨ k ⟩) | eq = eq
