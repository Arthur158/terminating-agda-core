{-# OPTIONS --erasure #-}

-- | Independent inductive raw well-scopedness and general completeness of
-- `Checkers.ScopeCheck.Scoped.scopeCheckSignature` (C02 Section 4).
--
-- Defines `RawSortScoped`, `RawTermScoped`, `RawTypeScoped`, `RawTermSScoped`,
-- `RawBranchesScoped`, `RawTelScoped`, and `RawSignatureScoped` purely in
-- terms of raw list lengths and de Bruijn index bounds — with ZERO references
-- to `scopeCheckSignature` or any production scope-checking function.
--
-- Proves:
--   1. `scopeCheckNatIn-complete` & `scopeCheckNatIn-rejects-oob`
--   2. `scopeCheckNatInR-complete` & `scopeCheckNatInR-rejects-oob`
--   3. Mutual completeness of `scopeCheckSort`, `scopeCheckTerm`,
--      `scopeCheckType`, `scopeCheckTermS`, `scopeCheckBranches`, `scopeCheckTel`
--   4. Entry & table completeness (`buildDefTab`, `buildDataTab`, `buildConTab`,
--      `buildAllConTab`, `buildRecTab`)
--   5. `scopeCheckSignature-complete : RawSignatureScoped rs →
--        Σ[ sig ∈ Signature ] (SC.Scoped.scopeCheckSignature rs ≡ Right sig)`
--   6. Independent decidable recognizer `recognizeRawSignatureScoped` (sound
--      by construction, never invoking `scopeCheckSignature`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.RawScopeCompleteness where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC

------------------------------------------------------------------------
-- 1. Natural-number arithmetic & list-indexing helpers (self-contained)

data _<ℕ_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero <ℕ suc n
  s<s : ∀ {m n} → m <ℕ n → suc m <ℕ suc n

data _≤ℕ'_ : Nat → Nat → Set where
  z≤' : ∀ {n} → zero ≤ℕ' n
  s≤' : ∀ {m n} → m ≤ℕ' n → suc m ≤ℕ' suc n

lenL : ∀ {A : Set} → List A → Nat
lenL []       = zero
lenL (_ ∷ xs) = suc (lenL xs)

nthL : ∀ {A : Set} (xs : List A) (n : Nat) → n <ℕ lenL xs → A
nthL (x ∷ _)  zero    z<s      = x
nthL (_ ∷ xs) (suc n) (s<s lt) = nthL xs n lt

data AllL {A : Set} (P : A → Set) : List A → Set where
  allNil  : AllL P []
  allCons : ∀ {x xs} → P x → AllL P xs → AllL P (x ∷ xs)

@0 allL-lookup : ∀ {A : Set} {P : A → Set} {xs : List A} →
  AllL P xs → (n : Nat) → (lt : n <ℕ lenL xs) → P (nthL xs n lt)
allL-lookup (allCons px _)   zero    z<s      = px
allL-lookup (allCons _  pxs) (suc n) (s<s lt) = allL-lookup pxs n lt

@0 addZeroR : ∀ (n : Nat) → (n + 0) ≡ n
addZeroR zero    = refl
addZeroR (suc n) = cong suc (addZeroR n)

@0 addSucR : ∀ (m n : Nat) → (m + suc n) ≡ suc (m + n)
addSucR zero    _ = refl
addSucR (suc m) n = cong suc (addSucR m n)

@0 addAssoc : ∀ (a b c : Nat) → ((a + b) + c) ≡ (a + (b + c))
addAssoc zero    _ _ = refl
addAssoc (suc a) b c = cong suc (addAssoc a b c)

@0 natEq-refl : ∀ (n : Nat) → (n == n) ≡ True
natEq-refl zero    = refl
natEq-refl (suc n) = natEq-refl n

@0 natEq-add-suc : ∀ (cur k : Nat) → (cur == (cur + suc k)) ≡ False
natEq-add-suc zero    _ = refl
natEq-add-suc (suc n) k = natEq-add-suc n k

@0 addOne-shift : ∀ (cur k : Nat) → ((cur + 1) + k) ≡ (cur + suc k)
addOne-shift zero    _ = refl
addOne-shift (suc n) k = cong suc (addOne-shift n k)

lt-dec : ∀ (m n : Nat) → Either (n ≤ℕ' m) (m <ℕ n)
lt-dec _       zero    = Left z≤'
lt-dec zero    (suc _) = Right z<s
lt-dec (suc m) (suc n) with lt-dec m n
... | Left le  = Left (s≤' le)
... | Right lt = Right (s<s lt)

natEq-dec : ∀ (m n : Nat) → Either (m ≡ n → ⊥) (m ≡ n)
natEq-dec zero    zero    = Right refl
natEq-dec zero    (suc _) = Left (λ ())
natEq-dec (suc _) zero    = Left (λ ())
natEq-dec (suc m) (suc n) with natEq-dec m n
... | Left neq = Left (λ eq → neq (cong (λ { zero → zero ; (suc k) → k }) eq))
... | Right eq = Right (cong suc eq)

idxToNat : Index → Nat
idxToNat Zero    = zero
idxToNat (Suc i) = suc (idxToNat i)

------------------------------------------------------------------------
-- 2. Independent inductive raw well-scopedness predicates
--    (Zero mentions of `Scope`, `Singleton`, `NameIn`, or `scopeCheck*`!)

data RawSortScoped     (rs : RawSignature) (n : Nat) : RawSort → Set
data RawTermScoped     (rs : RawSignature) (n : Nat) : RawTerm → Set
data RawTypeScoped     (rs : RawSignature) (n : Nat) : RawType → Set
data RawTermSScoped    (rs : RawSignature) (n : Nat) : Nat → List RawTerm → Set
data RawBranchesScoped (rs : RawSignature) (n : Nat) : List RawConEntry → Nat → List RawBranch → Set
data RawTelScoped      (rs : RawSignature) (n : Nat) : List (Qty × RawType) → Set

data RawSortScoped rs n where
  rssTyp     : ∀ {l} → RawTermScoped rs n l → RawSortScoped rs n (RSTyp l)
  rssProp    : ∀ {l} → RawTermScoped rs n l → RawSortScoped rs n (RSProp l)
  rssSSet    : ∀ {l} → RawTermScoped rs n l → RawSortScoped rs n (RSSSet l)
  rssInf     : ∀ k → RawSortScoped rs n (RSInf k)
  rssPropInf : ∀ k → RawSortScoped rs n (RSPropInf k)
  rssSSetInf : ∀ k → RawSortScoped rs n (RSSSetInf k)

data RawTypeScoped rs n where
  rtyScoped : ∀ {s t} → RawSortScoped rs n s → RawTermScoped rs n t →
              RawTypeScoped rs n (REl s t)

data RawTermSScoped rs n where
  rtsNil  : RawTermSScoped rs n zero []
  rtsCons : ∀ {k t ts} → RawTermScoped rs n t → RawTermSScoped rs n k ts →
            RawTermSScoped rs n (suc k) (t ∷ ts)

data RawBranchesScoped rs n where
  rbsNil    : ∀ {idx} → RawBranchesScoped rs n [] idx []
  rbsBranch : ∀ {c cs idx conNat body bs} →
              conNat ≡ idx →
              RawTermScoped rs (lenL (rawConFields c) + n) body →
              RawBranchesScoped rs n cs (suc idx) bs →
              RawBranchesScoped rs n (c ∷ cs) idx (RBBranch conNat body ∷ bs)
  rbsAbsurd : ∀ {c cs idx conNat bs} →
              conNat ≡ idx →
              RawBranchesScoped rs n cs (suc idx) bs →
              RawBranchesScoped rs n (c ∷ cs) idx (RBAbsurd conNat ∷ bs)

data RawTelScoped rs n where
  rtelNil  : RawTelScoped rs n []
  rtelCons : ∀ {q ty rest} →
             RawTypeScoped rs n ty →
             RawTelScoped rs (suc n) rest →
             RawTelScoped rs n ((q , ty) ∷ rest)

data RawTermScoped rs n where
  rtVar     : ∀ {i} → i <ℕ n → RawTermScoped rs n (RVar i)
  rtDef     : ∀ {f} → f <ℕ lenL (rawDefs rs) → RawTermScoped rs n (RDef f)
  rtData    : ∀ {d ps is} (lt : d <ℕ lenL (rawDatas rs)) →
              let dE = nthL (rawDatas rs) d lt in
              RawTermSScoped rs n (lenL (rawDataPars dE)) ps →
              RawTermSScoped rs n (lenL (rawDataIxs dE)) is →
              RawTermScoped rs n (RData d ps is)
  rtRec     : ∀ {r ps} (lt : r <ℕ lenL (rawRecs rs)) →
              let rE = nthL (rawRecs rs) r lt in
              RawTermSScoped rs n (lenL (rawRecPars rE)) ps →
              RawTermScoped rs n (RRec r ps)
  rtDataCon : ∀ {d c us} (ltD : d <ℕ lenL (rawDatas rs)) →
              let dE = nthL (rawDatas rs) d ltD in
              (ltC : c <ℕ lenL (rawDataCons dE)) →
              let cE = nthL (rawDataCons dE) c ltC in
              RawTermSScoped rs n (lenL (rawConFields cE)) us →
              RawTermScoped rs n (RDataCon d c us)
  rtRecCon  : ∀ {r us} (lt : r <ℕ lenL (rawRecs rs)) →
              let rE = nthL (rawRecs rs) r lt in
              RawTermSScoped rs n (lenL (rawRecFields rE)) us →
              RawTermScoped rs n (RRecCon r us)
  rtLam     : ∀ {body} → RawTermScoped rs (suc n) body → RawTermScoped rs n (RLam body)
  rtApp     : ∀ {u v} → RawTermScoped rs n u → RawTermScoped rs n v →
              RawTermScoped rs n (RApp u v)
  rtProj    : ∀ {r u f} (ltR : r <ℕ lenL (rawRecs rs)) →
              let rE = nthL (rawRecs rs) r ltR in
              f <ℕ lenL (rawRecFields rE) →
              RawTermScoped rs n u →
              RawTermScoped rs n (RProj r u f)
  rtCase    : ∀ {d scrut bs m} (ltD : d <ℕ lenL (rawDatas rs)) →
              let dE = nthL (rawDatas rs) d ltD in
              RawTermScoped rs n scrut →
              RawBranchesScoped rs n (rawDataCons dE) 0 bs →
              RawTypeScoped rs (suc (lenL (rawDataIxs dE) + n)) m →
              RawTermScoped rs n (RCase d scrut bs m)
  rtPi      : ∀ {q a b} → RawTypeScoped rs n a → RawTypeScoped rs (suc n) b →
              RawTermScoped rs n (RPi q a b)
  rtSort    : ∀ {s} → RawSortScoped rs n s → RawTermScoped rs n (RSort s)
  rtLevel   : RawTermScoped rs n RLevel
  rtLZero   : RawTermScoped rs n RLZero
  rtLSuc    : ∀ {l} → RawTermScoped rs n l → RawTermScoped rs n (RLSuc l)
  rtLMax    : ∀ {l1 l2} → RawTermScoped rs n l1 → RawTermScoped rs n l2 →
              RawTermScoped rs n (RLMax l1 l2)
  rtPrimTy  : ∀ pt → RawTermScoped rs n (RPrimTy pt)
  rtLit     : ∀ lit → RawTermScoped rs n (RLit lit)
  rtLet     : ∀ {u v} → RawTermScoped rs n u → RawTermScoped rs (suc n) v →
              RawTermScoped rs n (RLet u v)
  rtAnn     : ∀ {u ty} → RawTermScoped rs n u → RawTypeScoped rs n ty →
              RawTermScoped rs n (RAnn u ty)

-- Entry-level & whole-signature raw well-scopedness.
data RawSigDefScoped (rs : RawSignature) : RawSigDef → Set where
  rsdAxiom : RawSigDefScoped rs RAxiomDef
  rsdFun   : ∀ {body} → RawTermScoped rs 0 body → RawSigDefScoped rs (RFunctionDef body)

record RawDefEntryScoped (rs : RawSignature) (e : RawDefEntry) : Set where
  constructor rawDefEntryScoped
  field
    rdesType : RawTypeScoped rs 0 (rawDefType e)
    rdesBody : RawSigDefScoped rs (rawDefBody e)

record RawConEntryScoped (rs : RawSignature) (dE : RawDataEntry) (cE : RawConEntry) : Set where
  constructor rawConEntryScoped
  field
    rcesFields : RawTelScoped rs (lenL (rawDataPars dE)) (rawConFields cE)
    rcesIx     : RawTermSScoped rs (lenL (rawConFields cE) + lenL (rawDataPars dE))
                   (lenL (rawDataIxs dE)) (rawConIx cE)

record RawDataEntryScoped (rs : RawSignature) (dE : RawDataEntry) : Set where
  constructor rawDataEntryScoped
  field
    rdasSort : RawSortScoped rs (lenL (rawDataPars dE)) (rawDataSort dE)
    rdasPars : RawTelScoped rs 0 (rawDataPars dE)
    rdasIxs  : RawTelScoped rs (lenL (rawDataPars dE)) (rawDataIxs dE)
    rdasCons : AllL (RawConEntryScoped rs dE) (rawDataCons dE)

record RawRecEntryScoped (rs : RawSignature) (rE : RawRecEntry) : Set where
  constructor rawRecEntryScoped
  field
    rresSort   : RawSortScoped rs (lenL (rawRecPars rE)) (rawRecSort rE)
    rresPars   : RawTelScoped rs 0 (rawRecPars rE)
    rresFields : RawTelScoped rs (lenL (rawRecPars rE)) (rawRecFields rE)

record RawSignatureScoped (rs : RawSignature) : Set where
  constructor rawSignatureScoped
  field
    rssDefs  : AllL (RawDefEntryScoped rs) (rawDefs rs)
    rssDatas : AllL (RawDataEntryScoped rs) (rawDatas rs)
    rssRecs  : AllL (RawRecEntryScoped rs) (rawRecs rs)

open RawDefEntryScoped  public
open RawConEntryScoped  public
open RawDataEntryScoped public
open RawRecEntryScoped  public
open RawSignatureScoped public

------------------------------------------------------------------------
-- 3. Scope-length bridge & `scopeCheckNatIn` / `scopeCheckNatInR` proofs

opaque
  unfolding Scope RScope ScopeThings
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatInGo SC.scopeCheckNatIn SC.scopeCheckNatInRGo SC.scopeCheckNatInR

  scopeLen : Scope Name → Nat
  scopeLen []       = zero
  scopeLen (_ ∷ xs) = suc (scopeLen xs)

  rscopeLen : RScope Name → Nat
  rscopeLen []       = zero
  rscopeLen (_ ∷ xs) = suc (rscopeLen xs)

  @0 listToScope-len : ∀ {A : Set} (f : A → Name) (xs : List A) →
    scopeLen (SC.listToScope f xs) ≡ lenL xs
  listToScope-len _ []       = refl
  listToScope-len f (_ ∷ xs) = cong suc (listToScope-len f xs)

  @0 listToRScope-len : ∀ {A : Set} (f : A → Name) (xs : List A) →
    rscopeLen (SC.listToRScope f xs) ≡ lenL xs
  listToRScope-len _ []       = refl
  listToRScope-len f (_ ∷ xs) = cong suc (listToRScope-len f xs)

  @0 extScope-len : ∀ {@0 α : Scope Name} {@0 rβ : RScope Name} →
    scopeLen (extScope α rβ) ≡ rscopeLen rβ + scopeLen α
  extScope-len {rβ = []}          = refl
  extScope-len {α = α} {rβ = Erased x ∷ s} =
    trans (extScope-len {α = Erased x ∷ α} {rβ = s}) (addSucR (rscopeLen s) (scopeLen α))

  -- Helper mirroring `SC.scopeCheckNatIn`'s inner loop `go`
  private
    @0 if-true : ∀ {A : Set} {b : Bool} {t : @0 ⦃ b ≡ True ⦄ → A} {e : @0 ⦃ b ≡ False ⦄ → A} →
      (eq : b ≡ True) → (if b then t else e) ≡ t ⦃ eq ⦄
    if-true refl = refl

    @0 if-false : ∀ {A : Set} {b : Bool} {t : @0 ⦃ b ≡ True ⦄ → A} {e : @0 ⦃ b ≡ False ⦄ → A} →
      (eq : b ≡ False) → (if b then t else e) ≡ e ⦃ eq ⦄
    if-false refl = refl

    @0 either-r : ∀ {A B C : Set} {f : B → C} {e : Either A B} {b : B} →
      e ≡ Right b → either Left (λ x → Right (f x)) e ≡ Right (f b)
    either-r refl = refl

    @0 either-l : ∀ {A B C : Set} {f : B → Either A C} {e : Either A B} {a : A} →
      e ≡ Left a → either Left f e ≡ Left a
    either-l refl = refl

    @0 goNatIn-ok : ∀ {@0 β : Scope Name} (target cur k : Nat) (s : Singleton β) →
      target ≡ cur + k → k <ℕ scopeLen β →
      Σ[ x ∈ NameIn β ]
        (SC.scopeCheckNatInGo target cur s ≡ Right x × idxToNat (value (proj₂ x)) ≡ k)
    goNatIn-ok target cur zero ((Erased x ∷ s) ⟨ refl ⟩) eqT z<s =
      let eq0 : cur ≡ target
          eq0 = sym (trans eqT (addZeroR cur))
          eqB : (cur == target) ≡ True
          eqB = trans (cong (cur ==_) (sym eq0)) (natEq-refl cur)
      in (⟨ x ⟩ (Zero ⟨ IsZero refl ⟩)) , if-true eqB , refl
    goNatIn-ok target cur (suc k) ((Erased x ∷ s) ⟨ refl ⟩) eqT (s<s lt) =
      let eqB : (cur == target) ≡ False
          eqB = trans (cong (cur ==_) eqT) (natEq-add-suc cur k)
          eqT' : target ≡ (cur + 1) + k
          eqT' = trans eqT (sym (addOne-shift cur k))
          ((⟨ y ⟩ (idx ⟨ p ⟩)) , eqRec , eqIdx) = goNatIn-ok target (cur + 1) k (s ⟨ refl ⟩) eqT' lt
      in (⟨ y ⟩ (Suc idx ⟨ IsSuc p ⟩)) ,
         trans (if-false eqB) (either-r eqRec) ,
         cong suc eqIdx

    @0 goNatIn-oob : ∀ {@0 β : Scope Name} (target cur k : Nat) (s : Singleton β) →
      target ≡ cur + k → scopeLen β ≤ℕ' k →
      SC.scopeCheckNatInGo target cur s ≡ Left "index out of scope"
    goNatIn-oob _ _ _ ([] ⟨ refl ⟩) _ _ = refl
    goNatIn-oob target cur (suc k) ((Erased x ∷ s) ⟨ refl ⟩) eqT (s≤' le) =
      let eqB : (cur == target) ≡ False
          eqB = trans (cong (cur ==_) eqT) (natEq-add-suc cur k)
          eqT' : target ≡ (cur + 1) + k
          eqT' = trans eqT (sym (addOne-shift cur k))
          eqRec = goNatIn-oob target (cur + 1) k (s ⟨ refl ⟩) eqT' le
      in trans (if-false eqB) (either-l eqRec)

  @0 scopeCheckNatIn-complete :
    ∀ {@0 α : Scope Name} (n : Nat) (s : Singleton α) →
    n <ℕ scopeLen α →
    Σ[ x ∈ NameIn α ] (SC.scopeCheckNatIn n s ≡ Right x × idxToNat (value (proj₂ x)) ≡ n)
  scopeCheckNatIn-complete n s lt = goNatIn-ok n 0 n s refl lt

  @0 scopeCheckNatIn-rejects-oob :
    ∀ {@0 α : Scope Name} (n : Nat) (s : Singleton α) →
    scopeLen α ≤ℕ' n →
    SC.scopeCheckNatIn n s ≡ Left "index out of scope"
  scopeCheckNatIn-rejects-oob n s le = goNatIn-oob n 0 n s refl le

  private
    @0 goNatInR-ok : ∀ {@0 rβ : RScope Name} (target cur k : Nat) (s : Singleton rβ) →
      target ≡ cur + k → k <ℕ rscopeLen rβ →
      Σ[ x ∈ NameInR rβ ]
        (SC.scopeCheckNatInRGo target cur s ≡ Right x × idxToNat (value (proj₂ x)) ≡ k)
    goNatInR-ok target cur zero ((Erased x ∷ s) ⟨ refl ⟩) eqT z<s =
      let eq0 : cur ≡ target
          eq0 = sym (trans eqT (addZeroR cur))
          eqB : (cur == target) ≡ True
          eqB = trans (cong (cur ==_) (sym eq0)) (natEq-refl cur)
      in (⟨ x ⟩ (Zero ⟨ IsZeroR refl ⟩)) , if-true eqB , refl
    goNatInR-ok target cur (suc k) ((Erased x ∷ s) ⟨ refl ⟩) eqT (s<s lt) =
      let eqB : (cur == target) ≡ False
          eqB = trans (cong (cur ==_) eqT) (natEq-add-suc cur k)
          eqT' : target ≡ (cur + 1) + k
          eqT' = trans eqT (sym (addOne-shift cur k))
          ((⟨ y ⟩ (idx ⟨ p ⟩)) , eqRec , eqIdx) = goNatInR-ok target (cur + 1) k (s ⟨ refl ⟩) eqT' lt
      in (⟨ y ⟩ (Suc idx ⟨ IsSucR p ⟩)) ,
         trans (if-false eqB) (either-r eqRec) ,
         cong suc eqIdx

    @0 goNatInR-oob : ∀ {@0 rβ : RScope Name} (target cur k : Nat) (s : Singleton rβ) →
      target ≡ cur + k → rscopeLen rβ ≤ℕ' k →
      SC.scopeCheckNatInRGo target cur s ≡ Left "reverse-scope index out of bounds"
    goNatInR-oob _ _ _ ([] ⟨ refl ⟩) _ _ = refl
    goNatInR-oob target cur (suc k) ((Erased x ∷ s) ⟨ refl ⟩) eqT (s≤' le) =
      let eqB : (cur == target) ≡ False
          eqB = trans (cong (cur ==_) eqT) (natEq-add-suc cur k)
          eqT' : target ≡ (cur + 1) + k
          eqT' = trans eqT (sym (addOne-shift cur k))
          eqRec = goNatInR-oob target (cur + 1) k (s ⟨ refl ⟩) eqT' le
      in trans (if-false eqB) (either-l eqRec)

  @0 scopeCheckNatInR-complete :
    ∀ {@0 rβ : RScope Name} (n : Nat) (s : Singleton rβ) →
    n <ℕ rscopeLen rβ →
    Σ[ x ∈ NameInR rβ ] (SC.scopeCheckNatInR n s ≡ Right x × idxToNat (value (proj₂ x)) ≡ n)
  scopeCheckNatInR-complete n s lt = goNatInR-ok n 0 n s refl lt

  @0 scopeCheckNatInR-rejects-oob :
    ∀ {@0 rβ : RScope Name} (n : Nat) (s : Singleton rβ) →
    rscopeLen rβ ≤ℕ' n →
    SC.scopeCheckNatInR n s ≡ Left "reverse-scope index out of bounds"
  scopeCheckNatInR-rejects-oob n s le = goNatInR-oob n 0 n s refl le

  @0 ifEqualNamesInR-refl :
    ∀ {@0 rβ : RScope Name} {A : Set} (c : NameInR rβ)
      {t : ⦃ @0 _ : c ≡ c ⦄ → A} {e : A} →
    ifEqualNamesInR c c (λ ⦃ p ⦄ → t ⦃ p ⦄) e ≡ t ⦃ refl ⦄
  ifEqualNamesInR-refl c with decNamesInR c c
  ... | True  ⟨ refl ⟩ = refl
  ... | False ⟨ neq ⟩  = case neq refl of λ ()

  @0 lookupList-nthL :
    ∀ {A : Set} {f : A → Name} (xs : List A) (x : NameIn (SC.listToScope f xs))
      (n : Nat) (lt : n <ℕ lenL xs) →
    idxToNat (value (proj₂ x)) ≡ n →
    SC.lookupList {f = f} xs x ≡ nthL xs n lt
  lookupList-nthL (a ∷ _)  (⟨ _ ⟩ (Zero  ⟨ IsZero _ ⟩))  zero    z<s      refl = refl
  lookupList-nthL (_ ∷ xs) (⟨ _ ⟩ (Suc i ⟨ IsSuc p ⟩))   (suc n) (s<s lt) eq =
    lookupList-nthL xs (⟨ _ ⟩ (i ⟨ p ⟩)) n lt (cong (λ { zero → zero ; (suc k) → k }) eq)

  @0 lookupListR-nthL :
    ∀ {A : Set} {f : A → Name} (xs : List A) (x : NameInR (SC.listToRScope f xs))
      (n : Nat) (lt : n <ℕ lenL xs) →
    idxToNat (value (proj₂ x)) ≡ n →
    SC.lookupListR {f = f} xs x ≡ nthL xs n lt
  lookupListR-nthL (a ∷ _)  (⟨ _ ⟩ (Zero  ⟨ IsZeroR _ ⟩))  zero    z<s      refl = refl
  lookupListR-nthL (_ ∷ xs) (⟨ _ ⟩ (Suc i ⟨ IsSucR p ⟩))   (suc n) (s<s lt) eq =
    lookupListR-nthL xs (⟨ _ ⟩ (i ⟨ p ⟩)) n lt (cong (λ { zero → zero ; (suc k) → k }) eq)

  -- Uniqueness of `NameInR` at the same numeric index!
  @0 nameInR-idx-unique :
    ∀ {@0 rβ : RScope Name} (x y : NameInR rβ) →
    idxToNat (value (proj₂ x)) ≡ idxToNat (value (proj₂ y)) →
    x ≡ y
  nameInR-idx-unique (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) refl = refl
  nameInR-idx-unique (⟨ _ ⟩ (Suc i ⟨ IsSucR p ⟩)) (⟨ _ ⟩ (Suc j ⟨ IsSucR q ⟩)) eq =
    let eq' = nameInR-idx-unique (⟨ _ ⟩ (i ⟨ p ⟩)) (⟨ _ ⟩ (j ⟨ q ⟩))
                (cong (λ { zero → zero ; (suc k) → k }) eq)
    in cong (λ where (⟨ z ⟩ (k ⟨ r ⟩)) → (⟨ z ⟩ (Suc k ⟨ IsSucR r ⟩))) eq'

  @0 ifEqualNamesInR-refl-right :
    ∀ {@0 rβ : RScope Name} {A : Set} (c : NameInR rβ)
      {t : ⦃ @0 _ : c ≡ c ⦄ → A} {e : A} {v : A} →
    t ⦃ refl ⦄ ≡ v →
    ifEqualNamesInR c c (λ ⦃ p ⦄ → t ⦃ p ⦄) e ≡ v
  ifEqualNamesInR-refl-right c {t = t} h = trans (ifEqualNamesInR-refl c {t = λ ⦃ p ⦄ → t ⦃ p ⦄}) h

emptyS : Scope Name
emptyS = Monoid.mempty iMonoidScope

singEmptyS : Singleton emptyS
singEmptyS = sing emptyS

------------------------------------------------------------------------
-- 4. Mutual completeness of `scopeCheckSort`, `scopeCheckTerm`,
--    `scopeCheckType`, `scopeCheckTermS`, `scopeCheckBranches`, `scopeCheckTel`

module ScopedProofs (rs : RawSignature) where
  private
    instance
      ig : Globals
      ig = SC.buildGlobals rs

  open Globals ig
  open SC.Scoped rs

  private
    @0 tr : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
    tr _ refl p = p

    @0 either-bind-ok : ∀ {A B : Set} {e : Either String A} {f : A → Either String B} {a b} →
      e ≡ Right a → f a ≡ Right b → (e >>= f) ≡ Right b
    either-bind-ok refl h = h

    @0 either-map-ok : ∀ {A B : Set} (f : A → B) {e : Either String A} {a} →
      e ≡ Right a → (f <$> e) ≡ Right (f a)
    either-map-ok _ refl = refl

    @0 either-ap-ok : ∀ {A B : Set} {ef : Either String (A → B)} {ea : Either String A} {f a} →
      ef ≡ Right f → ea ≡ Right a → (ef <*> ea) ≡ Right (f a)
    either-ap-ok refl refl = refl

  data ConRunAlign (d : NameData) :
      {@0 cs : RScope (NameDataCon d)} → SC.RList (NameDataCon d) cs →
      List RawConEntry → Nat → Set where
    craNil  : ∀ {idx} → ConRunAlign d SC.RLNil [] idx
    craCons : ∀ {c : NameDataCon d} {@0 cs : RScope (NameDataCon d)} {rl : SC.RList (NameDataCon d) cs}
                {cE : RawConEntry} {cEs : List RawConEntry} {idx} →
              idxToNat (value (proj₂ c)) ≡ idx →
              idx <ℕ lenL (rawDataCons (SC.lookupList (rawDatas rs) d)) →
              SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) c ≡ cE →
              ConRunAlign d rl cEs (suc idx) →
              ConRunAlign d (SC.RLCons c rl) (cE ∷ cEs) idx

  opaque
    unfolding Scope RScope ScopeThings SC.Scoped.ScopeCheckThings
              scopeLen rscopeLen
              SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
              SC.lookupList SC.lookupListR
              SC.scopeCheckNatInGo SC.scopeCheckNatIn SC.scopeCheckNatInRGo SC.scopeCheckNatInR SC.mapRList SC.rScopeRun

    private
      @0 conRunAlign-map-comp :
        ∀ {d} {A B : Set} {@0 xs : RScope A}
        (f : B → NameDataCon d) (g : A → B) (rl : SC.RList A xs) {suf idx} →
        ConRunAlign d (SC.mapRList (λ a → f (g a)) rl) suf idx →
        ConRunAlign d (SC.mapRList f (SC.mapRList g rl)) suf idx
      conRunAlign-map-comp _ _ SC.RLNil         craNil = craNil
      conRunAlign-map-comp f g (SC.RLCons x xs) (craCons e1 e2 e3 rest) =
        craCons e1 e2 e3 (conRunAlign-map-comp f g xs rest)

      @0 conRunAlign-map-id :
        ∀ {d} {@0 xs : RScope (NameDataCon d)} (rl : SC.RList (NameDataCon d) xs) {suf idx} →
        ConRunAlign d (SC.mapRList id rl) suf idx →
        ConRunAlign d rl suf idx
      conRunAlign-map-id SC.RLNil         craNil = craNil
      conRunAlign-map-id (SC.RLCons x xs) (craCons e1 e2 e3 rest) =
        craCons e1 e2 e3 (conRunAlign-map-id xs rest)

      @0 conRunAlign-map :
        ∀ (d : NameData) (dE : RawDataEntry) (eqD : SC.lookupList (rawDatas rs) d ≡ dE)
          (pre : List RawConEntry) (suf : List RawConEntry)
          (eqCons : rawDataCons dE ≡ pre ++ suf)
          {@0 rα : RScope Name} (s : Singleton rα)
          (emb : NameInR rα → NameDataCon d) →
          (∀ (y : NameInR rα) → idxToNat (value (proj₂ (emb y))) ≡ lenL pre + idxToNat (value (proj₂ y))) →
          (∀ (y : NameInR rα) (k : Nat) (lt : k <ℕ lenL suf) →
            idxToNat (value (proj₂ y)) ≡ k →
            SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) (emb y) ≡ nthL suf k lt) →
          rscopeLen rα ≡ lenL suf →
          ConRunAlign d (SC.mapRList emb (SC.rScopeRun s)) suf (lenL pre)
      conRunAlign-map d dE eqD pre [] eqCons ([] ⟨ refl ⟩) emb _ _ _ = craNil
      conRunAlign-map d dE eqD pre (cE ∷ suf) eqCons ((Erased x ∷ s) ⟨ refl ⟩) emb hIdx hLook hLen =
        let lt0 : lenL pre <ℕ lenL (rawDataCons (SC.lookupList (rawDatas rs) d))
            lt0 = subst0 (lenL pre <ℕ_) (sym (cong (λ e → lenL (rawDataCons e)) eqD))
                    (subst0 (lenL pre <ℕ_) (sym (cong lenL eqCons)) (len-append-lt pre cE suf))
            eq0 : idxToNat (value (proj₂ (emb (⟨ x ⟩ inRHere)))) ≡ lenL pre
            eq0 = trans (hIdx (⟨ x ⟩ inRHere)) (addZeroR (lenL pre))
            eqL : SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) (emb (⟨ x ⟩ inRHere)) ≡ cE
            eqL = hLook (⟨ x ⟩ inRHere) zero z<s refl
            pre' = pre ++ (cE ∷ [])
            eqCons' : rawDataCons dE ≡ pre' ++ suf
            eqCons' = trans eqCons (sym (append-snoc pre cE suf))
            eqLenPre : lenL pre' ≡ suc (lenL pre)
            eqLenPre = len-snoc pre cE
            rest = conRunAlign-map d dE eqD pre' suf eqCons' (s ⟨ refl ⟩)
                     (λ y → emb (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
                     (λ y → trans (hIdx (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
                              (trans (addSucR (lenL pre) (idxToNat (value (proj₂ y))))
                                     (cong (λ m → m + idxToNat (value (proj₂ y))) (sym eqLenPre))))
                     (λ y k lt eqK → hLook (⟨ proj₁ y ⟩ inRThere (proj₂ y)) (suc k) (s<s lt) (cong suc eqK))
                     (cong (λ { zero → zero ; (suc m) → m }) hLen)
        in craCons eq0 lt0 eqL
             (conRunAlign-map-comp emb (λ y → ⟨ proj₁ y ⟩ (inRThere (proj₂ y))) (SC.rScopeRun (s ⟨ refl ⟩))
               (subst0 (λ (@0 m) → ConRunAlign d (SC.mapRList (λ y → emb (⟨ proj₁ y ⟩ inRThere (proj₂ y))) (SC.rScopeRun (s ⟨ refl ⟩))) suf m) eqLenPre rest))
        where
          @0 len-append-lt : ∀ {A : Set} (xs : List A) (a : A) (ys : List A) → lenL xs <ℕ lenL (xs ++ (a ∷ ys))
          len-append-lt []       _ _  = z<s
          len-append-lt (_ ∷ xs) a ys = s<s (len-append-lt xs a ys)

          @0 append-snoc : ∀ {A : Set} (xs : List A) (a : A) (ys : List A) → ((xs ++ (a ∷ [])) ++ ys) ≡ (xs ++ (a ∷ ys))
          append-snoc []       _ _  = refl
          append-snoc (x ∷ xs) a ys = cong (x ∷_) (append-snoc xs a ys)

          @0 len-snoc : ∀ {A : Set} (xs : List A) (a : A) → lenL (xs ++ (a ∷ [])) ≡ suc (lenL xs)
          len-snoc []       _ = refl
          len-snoc (_ ∷ xs) a = cong suc (len-snoc xs a)

      @0 allConRun-align : ∀ (d : NameData) →
        ConRunAlign d (allConRun d) (rawDataCons (SC.lookupList (rawDatas rs) d)) 0
      allConRun-align d =
        let dE = SC.lookupList (rawDatas rs) d
            h = conRunAlign-map d dE refl [] (rawDataCons dE) refl (singDataCons d) id
                  (λ _ → refl)
                  (λ y k lt eqK → lookupListR-nthL (rawDataCons dE) y k lt eqK)
                  (listToRScope-len rawConName (rawDataCons dE))
        in conRunAlign-map-id (SC.rScopeRun (singDataCons d)) h

    -- Mutual completeness theorems!
    @0 scopeCheckSort-complete :
      ∀ {@0 α : Scope Name} (rα : Singleton α) {s : RawSort} →
      RawSortScoped rs (scopeLen α) s →
      Σ[ s' ∈ Sort α ] (scopeCheckSort rα s ≡ Right s')

    @0 scopeCheckTerm-complete :
      ∀ {@0 α : Scope Name} (rα : Singleton α) {t : RawTerm} →
      RawTermScoped rs (scopeLen α) t →
      Σ[ u ∈ Term α ] (scopeCheckTerm rα t ≡ Right u)

    @0 scopeCheckType-complete :
      ∀ {@0 α : Scope Name} (rα : Singleton α) {a : RawType} →
      RawTypeScoped rs (scopeLen α) a →
      Σ[ A ∈ Type α ] (scopeCheckType rα a ≡ Right A)

    @0 scopeCheckTermS-complete :
      ∀ {@0 α : Scope Name} {@0 rβ : RScope Name} (rα : Singleton α) (rβs : Singleton rβ)
      {ts : List RawTerm} →
      RawTermSScoped rs (scopeLen α) (rscopeLen rβ) ts →
      Σ[ us ∈ TermS α rβ ] (scopeCheckTermS rα rβs ts ≡ Right us)

    @0 scopeCheckBranches-complete :
      ∀ {@0 α : Scope Name} (rα : Singleton α) (d : NameData)
      {@0 cs : RScope (NameDataCon d)} (rl : SC.RList (NameDataCon d) cs)
      {cEs : List RawConEntry} {idx : Nat} {bs : List RawBranch} →
      ConRunAlign d rl cEs idx →
      RawBranchesScoped rs (scopeLen α) cEs idx bs →
      Σ[ bs' ∈ Branches α d cs ] (scopeCheckBranches rα d rl bs ≡ Right bs')

    scopeCheckSort-complete rα (rssTyp hl) =
      let (l' , eq) = scopeCheckTerm-complete rα hl
      in STyp l' , either-map-ok STyp eq
    scopeCheckSort-complete rα (rssProp hl) =
      let (l' , eq) = scopeCheckTerm-complete rα hl
      in SProp l' , either-map-ok SProp eq
    scopeCheckSort-complete rα (rssSSet hl) =
      let (l' , eq) = scopeCheckTerm-complete rα hl
      in SSSet l' , either-map-ok SSSet eq
    scopeCheckSort-complete _ (rssInf k)     = SInf k , refl
    scopeCheckSort-complete _ (rssPropInf k) = SPropInf k , refl
    scopeCheckSort-complete _ (rssSSetInf k) = SSSetInf k , refl

    scopeCheckType-complete rα (rtyScoped hs ht) =
      let (s' , eqS) = scopeCheckSort-complete rα hs
          (t' , eqT) = scopeCheckTerm-complete rα ht
      in El s' t' , either-ap-ok (either-map-ok El eqS) eqT

    scopeCheckTermS-complete _ ([] ⟨ refl ⟩) rtsNil = TSNil , refl
    scopeCheckTermS-complete rα ((Erased x ∷ s) ⟨ refl ⟩) (rtsCons ht hts) =
      let (u  , eqU)  = scopeCheckTerm-complete rα ht
          (us , eqUs) = scopeCheckTermS-complete rα (s ⟨ refl ⟩) hts
      in TSCons {x = x} u us , either-ap-ok (either-map-ok (TSCons {x = x}) eqU) eqUs

    scopeCheckBranches-complete _ _ SC.RLNil craNil rbsNil = BsNil , refl
    scopeCheckBranches-complete rα d (SC.RLCons c cs) (craCons eqC ltC eqLook restAlign) (rbsBranch {body = body} refl hBody hRest) =
      let dE = SC.lookupList (rawDatas rs) d
          ltR : idxToNat (value (proj₂ c)) <ℕ rscopeLen (Globals.dataConstructors ig d)
          ltR = subst0 (idxToNat (value (proj₂ c)) <ℕ_) (sym (listToRScope-len rawConName (rawDataCons dE)))
                  (subst0 (_<ℕ lenL (rawDataCons dE)) (sym eqC) ltC)
          (c' , eqNat , eqIdx) = scopeCheckNatInR-complete (idxToNat (value (proj₂ c))) (singDataCons d) ltR
          eqCC' : c ≡ c'
          eqCC' = nameInR-idx-unique c c' (sym eqIdx)
          rFields = singDataFieldScope c
          eqLenF : scopeLen (extScope _ (dataFieldScope c)) ≡ lenL (rawConFields (SC.lookupListR (rawDataCons dE) c)) + scopeLen _
          eqLenF = trans (extScope-len {rβ = dataFieldScope c})
                     (cong (_+ scopeLen _) (listToRScope-len (const "f") (rawConFields (SC.lookupListR (rawDataCons dE) c))))
          hBody' = tr (λ m → RawTermScoped rs m body) (sym (trans eqLenF (cong (λ ce → lenL (rawConFields ce) + scopeLen _) eqLook))) hBody
          (body' , eqBody) = scopeCheckTerm-complete (singExtScope rα rFields) hBody'
          (rest' , eqRest) = scopeCheckBranches-complete rα d cs restAlign hRest
      in BsCons (BBranch (sing c) rFields body') rest' ,
         either-bind-ok (trans (tr (λ n → SC.scopeCheckNatInR n (singDataCons d) ≡ Right c') eqC eqNat) (cong Right (sym eqCC')))
           (ifEqualNamesInR-refl-right c (either-bind-ok eqBody (either-bind-ok eqRest refl)))
    scopeCheckBranches-complete rα d (SC.RLCons c cs) (craCons eqC ltC _ restAlign) (rbsAbsurd refl hRest) =
      let dE = SC.lookupList (rawDatas rs) d
          ltR : idxToNat (value (proj₂ c)) <ℕ rscopeLen (Globals.dataConstructors ig d)
          ltR = subst0 (idxToNat (value (proj₂ c)) <ℕ_) (sym (listToRScope-len rawConName (rawDataCons dE)))
                  (subst0 (_<ℕ lenL (rawDataCons dE)) (sym eqC) ltC)
          (c' , eqNat , eqIdx) = scopeCheckNatInR-complete (idxToNat (value (proj₂ c))) (singDataCons d) ltR
          eqCC' : c ≡ c'
          eqCC' = nameInR-idx-unique c c' (sym eqIdx)
          (rest' , eqRest) = scopeCheckBranches-complete rα d cs restAlign hRest
      in BsCons (BAbsurd (sing c) (singDataFieldScope c)) rest' ,
         either-bind-ok (trans (tr (λ n → SC.scopeCheckNatInR n (singDataCons d) ≡ Right c') eqC eqNat) (cong Right (sym eqCC')))
           (ifEqualNamesInR-refl-right c (either-bind-ok eqRest refl))

    scopeCheckTerm-complete rα (rtVar lt) =
      let (x , eq , _) = scopeCheckNatIn-complete _ rα lt
      in TVar x , either-map-ok TVar eq
    scopeCheckTerm-complete _ (rtDef lt) =
      let lt' = tr (_ <ℕ_) (sym (listToScope-len rawDefName (rawDefs rs))) lt
          (f , eq , _) = scopeCheckNatIn-complete _ singDefScope lt'
      in TDef f , either-map-ok TDef eq
    scopeCheckTerm-complete rα (rtData ltD hPs hIs) =
      let ltD' = tr (_ <ℕ_) (sym (listToScope-len rawDataName (rawDatas rs))) ltD
          (d , eqD , eqIdx) = scopeCheckNatIn-complete _ singDataScope ltD'
          eqLook = lookupList-nthL (rawDatas rs) d _ ltD eqIdx
          hPs' = tr (λ m → RawTermSScoped rs _ m _)
                   (sym (trans (listToRScope-len (const "p") (rawDataPars (SC.lookupList (rawDatas rs) d)))
                               (cong (λ e → lenL (rawDataPars e)) eqLook))) hPs
          hIs' = tr (λ m → RawTermSScoped rs _ m _)
                   (sym (trans (listToRScope-len (const "i") (rawDataIxs (SC.lookupList (rawDatas rs) d)))
                               (cong (λ e → lenL (rawDataIxs e)) eqLook))) hIs
          (ps' , eqPs) = scopeCheckTermS-complete rα (singDataParScope d) hPs'
          (is' , eqIs) = scopeCheckTermS-complete rα (singDataIxScope d) hIs'
      in TData d ps' is' , either-bind-ok eqD (either-bind-ok eqPs (either-bind-ok eqIs refl))
    scopeCheckTerm-complete rα (rtRec ltR hPs) =
      let ltR' = tr (_ <ℕ_) (sym (listToScope-len rawRecName (rawRecs rs))) ltR
          (rn , eqR , eqIdx) = scopeCheckNatIn-complete _ singRecScope ltR'
          eqLook = lookupList-nthL (rawRecs rs) rn _ ltR eqIdx
          hPs' = tr (λ m → RawTermSScoped rs _ m _)
                   (sym (trans (listToRScope-len (const "p") (rawRecPars (SC.lookupList (rawRecs rs) rn)))
                               (cong (λ e → lenL (rawRecPars e)) eqLook))) hPs
          (ps' , eqPs) = scopeCheckTermS-complete rα (singRecParScope rn) hPs'
      in TRec rn ps' , either-bind-ok eqR (either-bind-ok eqPs refl)
    scopeCheckTerm-complete rα (rtDataCon ltD ltC hUs) =
      let ltD' = tr (_ <ℕ_) (sym (listToScope-len rawDataName (rawDatas rs))) ltD
          (d , eqD , eqIdxD) = scopeCheckNatIn-complete _ singDataScope ltD'
          eqLookD = lookupList-nthL (rawDatas rs) d _ ltD eqIdxD
          ltC' = tr (_ <ℕ_)
                   (sym (trans (listToRScope-len rawConName (rawDataCons (SC.lookupList (rawDatas rs) d)))
                               (cong (λ e → lenL (rawDataCons e)) eqLookD))) ltC
          (c , eqC , eqIdxC) = scopeCheckNatInR-complete _ (singDataCons d) ltC'
          eqLookC : SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) c ≡ nthL (rawDataCons (nthL (rawDatas rs) _ ltD)) _ ltC
          eqLookC = trans (lookupListR-nthL (rawDataCons (SC.lookupList (rawDatas rs) d)) c _
                             (tr (_ <ℕ_) (sym (cong (λ e → lenL (rawDataCons e)) eqLookD)) ltC) eqIdxC)
                          (goNth eqLookD ltC)
          hUs' = tr (λ m → RawTermSScoped rs _ m _)
                   (sym (trans (listToRScope-len (const "f") (rawConFields (SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) c)))
                               (cong (λ e → lenL (rawConFields e)) eqLookC))) hUs
          (us' , eqUs) = scopeCheckTermS-complete rα (singDataFieldScope c) hUs'
      in TDataCon {d = d} c us' , either-bind-ok eqD (either-bind-ok eqC (either-bind-ok eqUs refl))
      where
        @0 goNth : ∀ {d1 d2 : RawDataEntry} {k : Nat} (eq : d1 ≡ d2) (lt : k <ℕ lenL (rawDataCons d2)) →
          nthL (rawDataCons d1) k (tr (k <ℕ_) (sym (cong (λ e → lenL (rawDataCons e)) eq)) lt) ≡ nthL (rawDataCons d2) k lt
        goNth refl _ = refl
    scopeCheckTerm-complete rα (rtRecCon ltR hUs) =
      let ltR' = tr (_ <ℕ_) (sym (listToScope-len rawRecName (rawRecs rs))) ltR
          (rn , eqR , eqIdx) = scopeCheckNatIn-complete _ singRecScope ltR'
          eqLook = lookupList-nthL (rawRecs rs) rn _ ltR eqIdx
          hUs' = tr (λ m → RawTermSScoped rs _ m _)
                   (sym (trans (listToRScope-len (const "f") (rawRecFields (SC.lookupList (rawRecs rs) rn)))
                               (cong (λ e → lenL (rawRecFields e)) eqLook))) hUs
          (us' , eqUs) = scopeCheckTermS-complete rα (singRecFieldScope rn) hUs'
      in TRecCon rn us' , either-bind-ok eqR (either-bind-ok eqUs refl)
    scopeCheckTerm-complete rα (rtLam hBody) =
      let (b' , eq) = scopeCheckTerm-complete (singBind rα) hBody
      in TLam "x" b' , either-map-ok (TLam "x") eq
    scopeCheckTerm-complete rα (rtApp hu hv) =
      let (u' , eqU) = scopeCheckTerm-complete rα hu
          (v' , eqV) = scopeCheckTerm-complete rα hv
      in TApp u' v' , either-ap-ok (either-map-ok TApp eqU) eqV
    scopeCheckTerm-complete rα (rtProj ltR ltF hu) =
      let ltR' = tr (_ <ℕ_) (sym (listToScope-len rawRecName (rawRecs rs))) ltR
          (rn , eqR , eqIdxR) = scopeCheckNatIn-complete _ singRecScope ltR'
          eqLook = lookupList-nthL (rawRecs rs) rn _ ltR eqIdxR
          ltF' = tr (_ <ℕ_)
                   (sym (trans (listToRScope-len (const "f") (rawRecFields (SC.lookupList (rawRecs rs) rn)))
                               (cong (λ e → lenL (rawRecFields e)) eqLook))) ltF
          (f , eqF , _) = scopeCheckNatInR-complete _ (singRecFieldScope rn) ltF'
          (u' , eqU) = scopeCheckTerm-complete rα hu
      in TProj {rn = rn} u' f , either-bind-ok eqR (either-bind-ok eqF (either-bind-ok eqU refl))
    scopeCheckTerm-complete rα (rtCase {m = m} ltD hScrut hBs hM) =
      let ltD' = tr (_ <ℕ_) (sym (listToScope-len rawDataName (rawDatas rs))) ltD
          (d , eqD , eqIdxD) = scopeCheckNatIn-complete _ singDataScope ltD'
          eqLook = lookupList-nthL (rawDatas rs) d _ ltD eqIdxD
          rIxs = singDataIxScope d
          (scrut' , eqS) = scopeCheckTerm-complete rα hScrut
          hBs' = tr (λ cs → RawBranchesScoped rs _ cs 0 _) (sym (cong rawDataCons eqLook)) hBs
          (bs' , eqBs) = scopeCheckBranches-complete rα d (allConRun d) (allConRun-align d) hBs'
          eqLenM : scopeLen (extScope _ (dataIxScope d) ▸ "x") ≡ suc (lenL (rawDataIxs (nthL (rawDatas rs) _ ltD)) + scopeLen _)
          eqLenM = cong suc (trans (extScope-len {rβ = dataIxScope d})
                     (cong (_+ scopeLen _) (trans (listToRScope-len (const "i") (rawDataIxs (SC.lookupList (rawDatas rs) d)))
                                                  (cong (λ e → lenL (rawDataIxs e)) eqLook))))
          hM' = tr (λ k → RawTypeScoped rs k m) (sym eqLenM) hM
          (m' , eqM) = scopeCheckType-complete (singBind (singExtScope rα rIxs)) hM'
      in TCase {x = "x"} d rIxs scrut' bs' m' ,
         either-bind-ok eqD (either-bind-ok eqS (either-bind-ok eqBs (either-bind-ok eqM refl)))
    scopeCheckTerm-complete rα (rtPi ha hb) =
      let (a' , eqA) = scopeCheckType-complete rα ha
          (b' , eqB) = scopeCheckType-complete (singBind rα) hb
      in TPi _ "x" a' b' , either-ap-ok (either-map-ok (TPi _ "x") eqA) eqB
    scopeCheckTerm-complete rα (rtSort hs) =
      let (s' , eq) = scopeCheckSort-complete rα hs
      in TSort s' , either-map-ok TSort eq
    scopeCheckTerm-complete _ rtLevel       = TLevel , refl
    scopeCheckTerm-complete _ rtLZero       = TLZero , refl
    scopeCheckTerm-complete rα (rtLSuc hl)  =
      let (l' , eq) = scopeCheckTerm-complete rα hl
      in TLSuc l' , either-map-ok TLSuc eq
    scopeCheckTerm-complete rα (rtLMax h1 h2) =
      let (l1' , eq1) = scopeCheckTerm-complete rα h1
          (l2' , eq2) = scopeCheckTerm-complete rα h2
      in TLMax l1' l2' , either-ap-ok (either-map-ok TLMax eq1) eq2
    scopeCheckTerm-complete _ (rtPrimTy pt) = TPrimTy pt , refl
    scopeCheckTerm-complete _ (rtLit lit)   = TLit lit , refl
    scopeCheckTerm-complete rα (rtLet hu hv) =
      let (u' , eqU) = scopeCheckTerm-complete rα hu
          (v' , eqV) = scopeCheckTerm-complete (singBind rα) hv
      in TLet "x" u' v' , either-ap-ok (either-map-ok (TLet "x") eqU) eqV
    scopeCheckTerm-complete rα (rtAnn hu ha) =
      let (u' , eqU) = scopeCheckTerm-complete rα hu
          (a' , eqA) = scopeCheckType-complete rα ha
      in TAnn u' a' , either-ap-ok (either-map-ok TAnn eqU) eqA

    -- Telescope completeness
    @0 scopeCheckTel-complete :
      ∀ {@0 α : Scope Name} {@0 rβ : RScope Name}
      (rα : Singleton α) (rβs : Singleton rβ) {tel : List (Qty × RawType)} →
      rscopeLen rβ ≡ lenL tel →
      RawTelScoped rs (scopeLen α) tel →
      Σ[ t' ∈ Telescope α rβ ] (scopeCheckTel rα rβs tel ≡ Right t')
    scopeCheckTel-complete _ ([] ⟨ refl ⟩) _ rtelNil = EmptyTel , refl
    scopeCheckTel-complete rα ((Erased x ∷ s) ⟨ refl ⟩) eqL (rtelCons hTy hRest) =
      let (a'    , eqA) = scopeCheckType-complete rα hTy
          (rest' , eqR) = scopeCheckTel-complete (singBind rα) (s ⟨ refl ⟩)
                            (cong (λ { zero → zero ; (suc k) → k }) eqL) hRest
      in ExtendTel _ x a' rest' , either-ap-ok (either-map-ok (ExtendTel _ x) eqA) eqR

    ------------------------------------------------------------------------
    -- 5. Entry & table completeness, and `scopeCheckSignature-complete`

    private
      @0 allL-lookupList : ∀ {A : Set} {f : A → Name} {P : A → Set}
        (xs : List A) → AllL P xs → (x : NameIn (SC.listToScope f xs)) → P (SC.lookupList xs x)
      allL-lookupList (a ∷ _)  (allCons pa _)   (⟨ _ ⟩ (Zero  ⟨ IsZero _ ⟩)) = pa
      allL-lookupList (_ ∷ xs) (allCons _  pxs) (⟨ _ ⟩ (Suc i ⟨ IsSuc p ⟩))  =
        allL-lookupList xs pxs (⟨ _ ⟩ (i ⟨ p ⟩))

      @0 allL-lookupListR : ∀ {A : Set} {f : A → Name} {P : A → Set}
        (xs : List A) → AllL P xs → (x : NameInR (SC.listToRScope f xs)) → P (SC.lookupListR xs x)
      allL-lookupListR (a ∷ _)  (allCons pa _)   (⟨ _ ⟩ (Zero  ⟨ IsZeroR _ ⟩)) = pa
      allL-lookupListR (_ ∷ xs) (allCons _  pxs) (⟨ _ ⟩ (Suc i ⟨ IsSucR p ⟩))  =
        allL-lookupListR xs pxs (⟨ _ ⟩ (i ⟨ p ⟩))

    @0 scopeCheckDefBody-complete :
      ∀ {b : RawSigDef} →
      RawSigDefScoped rs b →
      Σ[ d ∈ SigDefinition ] (scopeCheckDefBody b ≡ Right d)
    scopeCheckDefBody-complete rsdAxiom = AxiomDef , refl
    scopeCheckDefBody-complete (rsdFun hB) =
      let (b' , eqB) = scopeCheckTerm-complete singEmptyS hB
      in FunctionDef b' , either-map-ok FunctionDef eqB

    @0 scopeCheckDefEntry-complete :
      ∀ (f : NameIn defScope) →
      RawDefEntryScoped rs (SC.lookupList (rawDefs rs) f) →
      Σ[ v ∈ (Type emptyS × SigDefinition) ] (scopeCheckDefEntry f ≡ Right v)
    scopeCheckDefEntry-complete f (rawDefEntryScoped hTy hBody) =
      let (ty'  , eqTy)   = scopeCheckType-complete singEmptyS hTy
          (defn , eqDefn) = scopeCheckDefBody-complete hBody
      in (ty' , defn) , either-bind-ok eqTy (either-bind-ok eqDefn refl)

    @0 scopeCheckDataEntry-complete :
      ∀ (d : NameData) →
      RawDataEntryScoped rs (SC.lookupList (rawDatas rs) d) →
      Σ[ dt ∈ Datatype d ] (scopeCheckDataEntry d ≡ Right dt)
    scopeCheckDataEntry-complete d (rawDataEntryScoped hSort hPars hIxs _) =
      let dE = SC.lookupList (rawDatas rs) d
          rPars = singDataParScope d
          rIxs  = singDataIxScope d
          αPars = singExtScope singEmptyS rPars
          eqLenP : scopeLen (extScope emptyS (dataParScope d)) ≡ lenL (rawDataPars dE)
          eqLenP = trans (extScope-len {α = emptyS} {rβ = dataParScope d})
                     (trans (addZeroR (rscopeLen (dataParScope d)))
                            (listToRScope-len (const "p") (rawDataPars dE)))
          (dSort , eqS) = scopeCheckSort-complete αPars (tr (λ k → RawSortScoped rs k (rawDataSort dE)) (sym eqLenP) hSort)
          (parTel , eqP) = scopeCheckTel-complete singEmptyS rPars (listToRScope-len (const "p") (rawDataPars dE)) hPars
          (ixTel , eqI) = scopeCheckTel-complete αPars rIxs (listToRScope-len (const "i") (rawDataIxs dE))
                            (tr (λ k → RawTelScoped rs k (rawDataIxs dE)) (sym eqLenP) hIxs)
      in record { dataSort = dSort ; dataParTel = parTel ; dataIxTel = ixTel ; dataConstructors = allDataConList d } ,
         either-bind-ok eqS (either-bind-ok eqP (either-bind-ok eqI refl))

    @0 scopeCheckConEntry-complete :
      ∀ (d : NameData) (c : NameDataCon d) →
      RawConEntryScoped rs (SC.lookupList (rawDatas rs) d)
        (SC.lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d)) c) →
      Σ[ con ∈ DataConstructor {d = d} c ] (scopeCheckConEntry d c ≡ Right con)
    scopeCheckConEntry-complete d c (rawConEntryScoped hFields hIx) =
      let dE = SC.lookupList (rawDatas rs) d
          cE = SC.lookupListR (rawDataCons dE) c
          rPars   = singDataParScope d
          rFields = singDataFieldScope c
          rIxs    = singDataIxScope d
          αPars   = singExtScope singEmptyS rPars
          eqLenP : scopeLen (extScope emptyS (dataParScope d)) ≡ lenL (rawDataPars dE)
          eqLenP = trans (extScope-len {α = emptyS} {rβ = dataParScope d})
                     (trans (addZeroR (rscopeLen (dataParScope d)))
                            (listToRScope-len (const "p") (rawDataPars dE)))
          (indTel , eqF) = scopeCheckTel-complete αPars rFields (listToRScope-len (const "f") (rawConFields cE))
                             (tr (λ k → RawTelScoped rs k (rawConFields cE)) (sym eqLenP) hFields)
          eqLenPF : scopeLen (extScope (extScope emptyS (dataParScope d)) (dataFieldScope c)) ≡ lenL (rawConFields cE) + lenL (rawDataPars dE)
          eqLenPF = trans (extScope-len {α = extScope emptyS (dataParScope d)} {rβ = dataFieldScope c})
                      (trans (cong (_+ scopeLen (extScope emptyS (dataParScope d))) (listToRScope-len (const "f") (rawConFields cE)))
                             (cong (lenL (rawConFields cE) +_) eqLenP))
          hIx' = tr (λ k → RawTermSScoped rs (scopeLen (extScope (extScope emptyS (dataParScope d)) (dataFieldScope c))) k (rawConIx cE))
                   (sym (listToRScope-len (const "i") (rawDataIxs dE)))
                   (tr (λ m → RawTermSScoped rs m (lenL (rawDataIxs dE)) (rawConIx cE)) (sym eqLenPF) hIx)
          (ixs , eqIx) = scopeCheckTermS-complete (singExtScope αPars rFields) rIxs hIx'
      in record { conIndTel = indTel ; conIx = ixs } ,
         either-bind-ok eqF (either-bind-ok eqIx refl)

    @0 scopeCheckRecEntry-complete :
      ∀ (rn : NameRec) →
      RawRecEntryScoped rs (SC.lookupList (rawRecs rs) rn) →
      Σ[ rt ∈ Record rn ] (scopeCheckRecEntry rn ≡ Right rt)
    scopeCheckRecEntry-complete rn (rawRecEntryScoped hSort hPars hFields) =
      let rE = SC.lookupList (rawRecs rs) rn
          rPars   = singRecParScope rn
          rFields = singRecFieldScope rn
          αPars   = singExtScope singEmptyS rPars
          eqLenP : scopeLen (extScope emptyS (recParScope rn)) ≡ lenL (rawRecPars rE)
          eqLenP = trans (extScope-len {α = emptyS} {rβ = recParScope rn})
                     (trans (addZeroR (rscopeLen (recParScope rn)))
                            (listToRScope-len (const "p") (rawRecPars rE)))
          (rSort , eqS) = scopeCheckSort-complete αPars (tr (λ k → RawSortScoped rs k (rawRecSort rE)) (sym eqLenP) hSort)
          (parTel , eqP) = scopeCheckTel-complete singEmptyS rPars (listToRScope-len (const "p") (rawRecPars rE)) hPars
          (fieldTel , eqF) = scopeCheckTel-complete αPars rFields (listToRScope-len (const "f") (rawRecFields rE))
                               (tr (λ k → RawTelScoped rs k (rawRecFields rE)) (sym eqLenP) hFields)
      in record { recSort = rSort ; recEta = rawRecEta rE ; recCoinductive = rawRecCoinductive rE
                ; recParTel = parTel ; recConArgTel = fieldTel } ,
         either-bind-ok eqS (either-bind-ok eqP (either-bind-ok eqF refl))

    -- Table-building completeness
    @0 buildDefTab-complete :
      ∀ {@0 α : Scope Name} (s : Singleton α)
      (fn : NameIn α → Either String (Type emptyS × SigDefinition)) →
      (∀ x → Σ[ v ∈ (Type emptyS × SigDefinition) ] (fn x ≡ Right v)) →
      Σ[ tab ∈ DefTab α ] (buildDefTab s fn ≡ Right tab)
    buildDefTab-complete ([] ⟨ refl ⟩) _ _ = DefTabNil , refl
    buildDefTab-complete ((Erased x ∷ s) ⟨ refl ⟩) fn ok =
      let (v  , eqH) = ok (⟨ x ⟩ inHere)
          (vs , eqT) = buildDefTab-complete (s ⟨ refl ⟩) (λ where (⟨ y ⟩ p) → fn (⟨ y ⟩ inThere p))
                         (λ where (⟨ y ⟩ p) → ok (⟨ y ⟩ inThere p))
      in DefTabCons v vs , either-ap-ok (either-map-ok DefTabCons eqH) eqT

    @0 buildDataTab-complete :
      ∀ {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameData)
      (fn : (d : NameData) → Either String (Datatype d)) →
      (∀ y → Σ[ dt ∈ Datatype (f y) ] (fn (f y) ≡ Right dt)) →
      Σ[ tab ∈ DataTab α f ] (buildDataTab s f fn ≡ Right tab)
    buildDataTab-complete ([] ⟨ refl ⟩) _ _ _ = DTNil , refl
    buildDataTab-complete ((Erased x ∷ s) ⟨ refl ⟩) f fn ok =
      let (v  , eqH) = ok (⟨ x ⟩ inHere)
          (vs , eqT) = buildDataTab-complete (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) fn
                         (λ y → ok (⟨ proj₁ y ⟩ inThere (proj₂ y)))
      in DTCons v vs , either-ap-ok (either-map-ok DTCons eqH) eqT

    @0 buildRecTab-complete :
      ∀ {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameRec)
      (fn : (r : NameRec) → Either String (Record r)) →
      (∀ y → Σ[ rt ∈ Record (f y) ] (fn (f y) ≡ Right rt)) →
      Σ[ tab ∈ RecTab α f ] (buildRecTab s f fn ≡ Right tab)
    buildRecTab-complete ([] ⟨ refl ⟩) _ _ _ = RTNil , refl
    buildRecTab-complete ((Erased x ∷ s) ⟨ refl ⟩) f fn ok =
      let (v  , eqH) = ok (⟨ x ⟩ inHere)
          (vs , eqT) = buildRecTab-complete (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) fn
                         (λ y → ok (⟨ proj₁ y ⟩ inThere (proj₂ y)))
      in RTCons v vs , either-ap-ok (either-map-ok RTCons eqH) eqT

    @0 buildConTab-complete :
      ∀ (d : NameData) {@0 rα : RScope Name} (s : Singleton rα) (f : NameInR rα → NameDataCon d)
      (fn : (c : NameDataCon d) → Either String (DataConstructor {d = d} c)) →
      (∀ y → Σ[ con ∈ DataConstructor {d = d} (f y) ] (fn (f y) ≡ Right con)) →
      Σ[ tab ∈ ConTab d rα f ] (buildConTab d s f fn ≡ Right tab)
    buildConTab-complete _ ([] ⟨ refl ⟩) _ _ _ = CTNil , refl
    buildConTab-complete d ((Erased x ∷ s) ⟨ refl ⟩) f fn ok =
      let (v  , eqH) = ok (⟨ x ⟩ inRHere)
          (vs , eqT) = buildConTab-complete d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) fn
                         (λ y → ok (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
      in CTCons v vs , either-ap-ok (either-map-ok CTCons eqH) eqT

    @0 buildAllConTab-complete :
      ∀ {@0 α : Scope Name} (s : Singleton α) (f : NameIn α → NameData) →
      (∀ y c → Σ[ con ∈ DataConstructor {d = f y} c ] (scopeCheckConEntry (f y) c ≡ Right con)) →
      Σ[ tab ∈ AllConTab α f ] (buildAllConTab s f ≡ Right tab)
    buildAllConTab-complete ([] ⟨ refl ⟩) _ _ = ACTNil , refl
    buildAllConTab-complete ((Erased x ∷ s) ⟨ refl ⟩) f ok =
      let d = f (⟨ x ⟩ inHere)
          (v  , eqH) = buildConTab-complete d (singDataCons d) id (scopeCheckConEntry d) (ok (⟨ x ⟩ inHere))
          (vs , eqT) = buildAllConTab-complete (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
                         (λ y c → ok (⟨ proj₁ y ⟩ inThere (proj₂ y)) c)
      in ACTCons v vs , either-ap-ok (either-map-ok ACTCons eqH) eqT

    -- MAIN THEOREM: Independent raw well-scopedness implies `scopeCheckSignature` succeeds!
    @0 scopeCheckSignature-complete :
      RawSignatureScoped rs →
      Σ[ sig ∈ Signature ] (scopeCheckSignature ≡ Right sig)
    scopeCheckSignature-complete (rawSignatureScoped hDefs hDatas hRecs) =
      let (defTab  , eqDef)  = buildDefTab-complete singDefScope scopeCheckDefEntry
                                 (λ f → scopeCheckDefEntry-complete f (allL-lookupList (rawDefs rs) hDefs f))
          (dataTab , eqData) = buildDataTab-complete singDataScope id scopeCheckDataEntry
                                 (λ d → scopeCheckDataEntry-complete d (allL-lookupList (rawDatas rs) hDatas d))
          (conTabs , eqCon)  = buildAllConTab-complete singDataScope id
                                 (λ d c → scopeCheckConEntry-complete d c
                                            (allL-lookupListR (rawDataCons (SC.lookupList (rawDatas rs) d))
                                               (rdasCons (allL-lookupList (rawDatas rs) hDatas d)) c))
          (recTab  , eqRec)  = buildRecTab-complete singRecScope id scopeCheckRecEntry
                                 (λ r → scopeCheckRecEntry-complete r (allL-lookupList (rawRecs rs) hRecs r))
      in record
           { sigData   = lookupDataTab dataTab
           ; sigDefs   = lookupDefTab defTab
           ; sigDefQty = λ f → rawDefQty (SC.lookupList (rawDefs rs) f)
           ; sigCons   = λ d c → lookupConTab (lookupAllConTab conTabs d) c
           ; sigRecs   = lookupRecTab recTab
           } ,
         either-bind-ok eqDef (either-bind-ok eqData (either-bind-ok eqCon (either-bind-ok eqRec refl)))

-- Top-level alias for convenient downstream import.
@0 scopeCheckSignature-complete :
  ∀ (rs : RawSignature) →
  RawSignatureScoped rs →
  Σ[ sig ∈ Signature {{SC.buildGlobals rs}} ] (SC.Scoped.scopeCheckSignature rs ≡ Right sig)
scopeCheckSignature-complete rs = ScopedProofs.scopeCheckSignature-complete rs

------------------------------------------------------------------------
-- 6. Independent decidable raw-scope recognizer (sound by construction,
--    NEVER calls `scopeCheckSignature`!)

recogSort     : (rs : RawSignature) (n : Nat) (s : RawSort) → Maybe (RawSortScoped rs n s)
recogTerm     : (rs : RawSignature) (n : Nat) (t : RawTerm) → Maybe (RawTermScoped rs n t)
recogType     : (rs : RawSignature) (n : Nat) (a : RawType) → Maybe (RawTypeScoped rs n a)
recogTermS    : (rs : RawSignature) (n k : Nat) (ts : List RawTerm) → Maybe (RawTermSScoped rs n k ts)
recogBranches : (rs : RawSignature) (n : Nat) (cs : List RawConEntry) (idx : Nat) (bs : List RawBranch) →
                Maybe (RawBranchesScoped rs n cs idx bs)
recogTel      : (rs : RawSignature) (n : Nat) (tel : List (Qty × RawType)) → Maybe (RawTelScoped rs n tel)

recogSort rs n (RSTyp l)     = rssTyp <$> recogTerm rs n l
recogSort rs n (RSProp l)    = rssProp <$> recogTerm rs n l
recogSort rs n (RSSSet l)    = rssSSet <$> recogTerm rs n l
recogSort _  _ (RSInf k)     = Just (rssInf k)
recogSort _  _ (RSPropInf k) = Just (rssPropInf k)
recogSort _  _ (RSSSetInf k) = Just (rssSSetInf k)

recogType rs n (REl s t) = rtyScoped <$> recogSort rs n s <*> recogTerm rs n t

recogTermS _  _ zero    []       = Just rtsNil
recogTermS _  _ zero    (_ ∷ _)  = Nothing
recogTermS _  _ (suc _) []       = Nothing
recogTermS rs n (suc k) (t ∷ ts) = rtsCons <$> recogTerm rs n t <*> recogTermS rs n k ts

recogBranches _  _ []       _   []       = Just rbsNil
recogBranches _  _ []       _   (_ ∷ _)  = Nothing
recogBranches _  _ (_ ∷ _)  _   []       = Nothing
recogBranches rs n (c ∷ cs) idx (RBBranch conNat body ∷ bs) with natEq-dec conNat idx
... | Left _     = Nothing
... | Right eqId = rbsBranch eqId <$> recogTerm rs (lenL (rawConFields c) + n) body
                                  <*> recogBranches rs n cs (suc idx) bs
recogBranches rs n (c ∷ cs) idx (RBAbsurd conNat ∷ bs) with natEq-dec conNat idx
... | Left _     = Nothing
... | Right eqId = rbsAbsurd eqId <$> recogBranches rs n cs (suc idx) bs

recogTel _  _ []               = Just rtelNil
recogTel rs n ((_ , ty) ∷ rest) = rtelCons <$> recogType rs n ty <*> recogTel rs (suc n) rest

recogTerm rs n (RVar i) with lt-dec i n
... | Left _   = Nothing
... | Right lt = Just (rtVar lt)
recogTerm rs _ (RDef f) with lt-dec f (lenL (rawDefs rs))
... | Left _   = Nothing
... | Right lt = Just (rtDef lt)
recogTerm rs n (RData d ps is) with lt-dec d (lenL (rawDatas rs))
... | Left _    = Nothing
... | Right ltD =
      let dE = nthL (rawDatas rs) d ltD
      in rtData ltD <$> recogTermS rs n (lenL (rawDataPars dE)) ps
                    <*> recogTermS rs n (lenL (rawDataIxs dE)) is
recogTerm rs n (RRec r ps) with lt-dec r (lenL (rawRecs rs))
... | Left _    = Nothing
... | Right ltR =
      let rE = nthL (rawRecs rs) r ltR
      in rtRec ltR <$> recogTermS rs n (lenL (rawRecPars rE)) ps
recogTerm rs n (RDataCon d c us) with lt-dec d (lenL (rawDatas rs))
... | Left _    = Nothing
... | Right ltD with lt-dec c (lenL (rawDataCons (nthL (rawDatas rs) d ltD)))
...   | Left _    = Nothing
...   | Right ltC =
        let cE = nthL (rawDataCons (nthL (rawDatas rs) d ltD)) c ltC
        in rtDataCon ltD ltC <$> recogTermS rs n (lenL (rawConFields cE)) us
recogTerm rs n (RRecCon r us) with lt-dec r (lenL (rawRecs rs))
... | Left _    = Nothing
... | Right ltR =
      let rE = nthL (rawRecs rs) r ltR
      in rtRecCon ltR <$> recogTermS rs n (lenL (rawRecFields rE)) us
recogTerm rs n (RLam body) = rtLam <$> recogTerm rs (suc n) body
recogTerm rs n (RApp u v)  = rtApp <$> recogTerm rs n u <*> recogTerm rs n v
recogTerm rs n (RProj r u f) with lt-dec r (lenL (rawRecs rs))
... | Left _    = Nothing
... | Right ltR with lt-dec f (lenL (rawRecFields (nthL (rawRecs rs) r ltR)))
...   | Left _    = Nothing
...   | Right ltF = rtProj ltR ltF <$> recogTerm rs n u
recogTerm rs n (RCase d scrut bs m) with lt-dec d (lenL (rawDatas rs))
... | Left _    = Nothing
... | Right ltD =
      let dE = nthL (rawDatas rs) d ltD
      in rtCase ltD <$> recogTerm rs n scrut
                    <*> recogBranches rs n (rawDataCons dE) 0 bs
                    <*> recogType rs (suc (lenL (rawDataIxs dE) + n)) m
recogTerm rs n (RPi _ a b) = rtPi <$> recogType rs n a <*> recogType rs (suc n) b
recogTerm rs n (RSort s)   = rtSort <$> recogSort rs n s
recogTerm _  _ RLevel      = Just rtLevel
recogTerm _  _ RLZero      = Just rtLZero
recogTerm rs n (RLSuc l)   = rtLSuc <$> recogTerm rs n l
recogTerm rs n (RLMax a b) = rtLMax <$> recogTerm rs n a <*> recogTerm rs n b
recogTerm _  _ (RPrimTy p) = Just (rtPrimTy p)
recogTerm _  _ (RLit lit)  = Just (rtLit lit)
recogTerm rs n (RLet u v)  = rtLet <$> recogTerm rs n u <*> recogTerm rs (suc n) v
recogTerm rs n (RAnn u ty) = rtAnn <$> recogTerm rs n u <*> recogType rs n ty

recogAllL : ∀ {A : Set} {P : A → Set} → ((x : A) → Maybe (P x)) → (xs : List A) → Maybe (AllL P xs)
recogAllL _ []       = Just allNil
recogAllL f (x ∷ xs) = allCons <$> f x <*> recogAllL f xs

recogDefEntry : (rs : RawSignature) (e : RawDefEntry) → Maybe (RawDefEntryScoped rs e)
recogDefEntry rs e = rawDefEntryScoped <$> recogType rs 0 (rawDefType e) <*> go (rawDefBody e)
  where
    go : (b : RawSigDef) → Maybe (RawSigDefScoped rs b)
    go RAxiomDef          = Just rsdAxiom
    go (RFunctionDef body) = rsdFun <$> recogTerm rs 0 body

recogConEntry : (rs : RawSignature) (dE : RawDataEntry) (cE : RawConEntry) → Maybe (RawConEntryScoped rs dE cE)
recogConEntry rs dE cE =
  rawConEntryScoped
    <$> recogTel rs (lenL (rawDataPars dE)) (rawConFields cE)
    <*> recogTermS rs (lenL (rawConFields cE) + lenL (rawDataPars dE)) (lenL (rawDataIxs dE)) (rawConIx cE)

recogDataEntry : (rs : RawSignature) (dE : RawDataEntry) → Maybe (RawDataEntryScoped rs dE)
recogDataEntry rs dE =
  rawDataEntryScoped
    <$> recogSort rs (lenL (rawDataPars dE)) (rawDataSort dE)
    <*> recogTel rs 0 (rawDataPars dE)
    <*> recogTel rs (lenL (rawDataPars dE)) (rawDataIxs dE)
    <*> recogAllL (recogConEntry rs dE) (rawDataCons dE)

recogRecEntry : (rs : RawSignature) (rE : RawRecEntry) → Maybe (RawRecEntryScoped rs rE)
recogRecEntry rs rE =
  rawRecEntryScoped
    <$> recogSort rs (lenL (rawRecPars rE)) (rawRecSort rE)
    <*> recogTel rs 0 (rawRecPars rE)
    <*> recogTel rs (lenL (rawRecPars rE)) (rawRecFields rE)

recognizeRawSignatureScoped : (rs : RawSignature) → Maybe (RawSignatureScoped rs)
recognizeRawSignatureScoped rs =
  rawSignatureScoped
    <$> recogAllL (recogDefEntry rs) (rawDefs rs)
    <*> recogAllL (recogDataEntry rs) (rawDatas rs)
    <*> recogAllL (recogRecEntry rs) (rawRecs rs)

-- Corollary: any raw signature recognized by `recognizeRawSignatureScoped`
-- is guaranteed to pass `SC.Scoped.scopeCheckSignature`!
@0 recognized-raw-scope-complete :
  ∀ (rs : RawSignature) {w : RawSignatureScoped rs} →
  recognizeRawSignatureScoped rs ≡ Just w →
  Σ[ sig ∈ Signature {{SC.buildGlobals rs}} ] (SC.Scoped.scopeCheckSignature rs ≡ Right sig)
recognized-raw-scope-complete rs {w = w} _ = scopeCheckSignature-complete rs w
