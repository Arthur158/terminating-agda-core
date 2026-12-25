{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.ScopedSignatureExtension
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name

-- Only global definition slots move across this boundary. In particular
-- no local variable is shifted when crossing a case motive or branch.
opaque
  unfolding Globals.AllNameCon ScopeThings
  @0 term : Term {{src}} α → Term {{dst}} α
  @0 ty : Type {{src}} α → Type {{dst}} α
  @0 kind : Sort {{src}} α → Sort {{dst}} α
  @0 args : ∀ {@0 r} → TermS {{src}} α r → TermS {{dst}} α r
  @0 branch : ∀ {@0 d} {@0 c : NameDataCon d} → Branch {{src}} α c → Branch {{dst}} α c
  @0 branches : ∀ {@0 d cs} → Branches {{src}} α d cs → Branches {{dst}} α d cs

  term (TVar i) = TVar i
  term (TDef f) = TDef (embed p f)
  term (TData d ps is) = TData d (args ps) (args is)
  term (TRec r ps) = TRec r (args ps)
  term (TDataCon {d} c us) = TDataCon {{dst}} {d = d} c (args us)
  term (TRecCon r us) = TRecCon r (args us)
  term (TLam x u) = TLam x (term u)
  term (TApp u v) = TApp (term u) (term v)
  term (TProj {rn} u f) = TProj {{dst}} {rn = rn} (term u) f
  term (TCase {x} d r u bs a) = TCase {{dst}} {x = x} d r (term u) (branches bs) (ty a)
  term (TPi q x a b) = TPi q x (ty a) (ty b)
  term (TSort s) = TSort (kind s)
  term TLevel = TLevel
  term TLZero = TLZero
  term (TLSuc l) = TLSuc (term l)
  term (TLMax l k) = TLMax (term l) (term k)
  term (TPrimTy t) = TPrimTy t
  term (TLit l) = TLit l
  term (TLet x u v) = TLet x (term u) (term v)
  term (TAnn u a) = TAnn (term u) (ty a)
  ty (El s u) = El (kind s) (term u)
  kind (STyp l) = STyp (term l)
  kind (SProp l) = SProp (term l)
  kind (SSSet l) = SSSet (term l)
  kind (SInf n) = SInf n
  kind (SPropInf n) = SPropInf n
  kind (SSSetInf n) = SSSetInf n
  args TSNil = TSNil
  args (TSCons u us) = TSCons (term u) (args us)
  branch (BBranch c r u) = BBranch c r (term u)
  branch (BAbsurd c r) = BAbsurd c r
  branches BsNil = BsNil
  branches (BsCons b bs) = BsCons (branch b) (branches bs)

  @0 context : Context {{src}} α → Context {{dst}} α
  context CtxEmpty = CtxEmpty
  context (CtxExtend Γ x a) = CtxExtend (context Γ) x (ty a)
  context (CtxLet Γ x u a) = CtxLet (context Γ) x (term u) (ty a)

  @0 tel : ∀ {@0 r} → Telescope {{src}} α r → Telescope {{dst}} α r
  tel EmptyTel = EmptyTel
  tel (ExtendTel q x a ts) = ExtendTel q x (ty a) (tel ts)

  private variable
    @0 β : Scope Name

  @0 wk : (w : α ⊆ β) (u : Term {{src}} α) → term (weakenTerm {{src}} w u) ≡ weakenTerm {{dst}} w (term u)
  @0 wk-ty : (w : α ⊆ β) (a : Type {{src}} α) → ty (weakenType {{src}} w a) ≡ weakenType {{dst}} w (ty a)
  @0 wk-kind : (w : α ⊆ β) (s : Sort {{src}} α) → kind (weakenSort {{src}} w s) ≡ weakenSort {{dst}} w (kind s)
  @0 wk-args : ∀ {@0 r} (w : α ⊆ β) (us : TermS {{src}} α r) →
    args (weakenTermS {{src}} w us) ≡ weakenTermS {{dst}} w (args us)
  @0 wk-branch : ∀ {@0 d} {@0 c : NameDataCon d} (w : α ⊆ β) (b : Branch {{src}} α c) →
    branch (weakenBranch {{src}} w b) ≡ weakenBranch {{dst}} w (branch b)
  @0 wk-branches : ∀ {@0 d cs} (w : α ⊆ β) (bs : Branches {{src}} α d cs) →
    branches (weakenBranches {{src}} w bs) ≡ weakenBranches {{dst}} w (branches bs)

  wk w (TVar (⟨ x ⟩ i)) = refl
  wk w (TDef f) = refl
  wk w (TData d ps is) rewrite wk-args w ps | wk-args w is = refl
  wk w (TRec r ps) rewrite wk-args w ps = refl
  wk w (TDataCon c us) rewrite wk-args w us = refl
  wk w (TRecCon r us) rewrite wk-args w us = refl
  wk w (TLam x u) rewrite wk (subBindKeep w) u = refl
  wk w (TApp u v) rewrite wk w u | wk w v = refl
  wk w (TProj u f) rewrite wk w u = refl
  wk w (TCase d r u bs a) rewrite wk w u | wk-branches w bs
    | wk-ty (subBindKeep (subExtScopeKeep r w)) a = refl
  wk w (TPi q x a b) rewrite wk-ty w a | wk-ty (subBindKeep w) b = refl
  wk w (TSort s) rewrite wk-kind w s = refl
  wk w TLevel = refl
  wk w TLZero = refl
  wk w (TLSuc l) rewrite wk w l = refl
  wk w (TLMax l k) rewrite wk w l | wk w k = refl
  wk w (TPrimTy t) = refl
  wk w (TLit l) = refl
  wk w (TLet x u v) rewrite wk w u | wk (subBindKeep w) v = refl
  wk w (TAnn u a) rewrite wk w u | wk-ty w a = refl
  wk-ty w (El s u) rewrite wk-kind w s | wk w u = refl
  wk-kind w (STyp l) rewrite wk w l = refl
  wk-kind w (SProp l) rewrite wk w l = refl
  wk-kind w (SSSet l) rewrite wk w l = refl
  wk-kind w (SInf n) = refl
  wk-kind w (SPropInf n) = refl
  wk-kind w (SSSetInf n) = refl
  wk-args w TSNil = refl
  wk-args w (TSCons u us) rewrite wk w u | wk-args w us = refl
  wk-branch w (BBranch c r u) rewrite wk (subExtScopeKeep r w) u = refl
  wk-branch w (BAbsurd c r) = refl
  wk-branches w BsNil = refl
  wk-branches w (BsCons b bs) rewrite wk-branch w b | wk-branches w bs = refl

  @0 wk-tel : ∀ {@0 r} (w : α ⊆ β) (ts : Telescope {{src}} α r) →
    tel (weakenTel {{src}} w ts) ≡ weakenTel {{dst}} w (tel ts)
  wk-tel w EmptyTel = refl
  wk-tel w (ExtendTel q x a ts) rewrite wk-ty w a | wk-tel (subBindKeep w) ts = refl

  @0 variable-type : (Γ : Context {{src}} α) (i : NameIn α) →
    ty (lookupVar {{src}} Γ i) ≡ lookupVar {{dst}} (context Γ) i
  variable-type CtxEmpty (⟨ _ ⟩ (_ ⟨ () ⟩))
  variable-type (CtxExtend Γ x a) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    wk-ty (subBindDrop subRefl) a
  variable-type (CtxLet Γ x u a) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    wk-ty (subBindDrop subRefl) a
  variable-type (CtxExtend Γ x a) (⟨ y ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    trans (wk-ty (subBindDrop {y = x} subRefl) (lookupVar {{src}} Γ (⟨ y ⟩ (Zero ⟨ IsZero refl ⟩))))
      (cong (weakenType {{dst}} (subBindDrop subRefl)) (variable-type Γ (⟨ y ⟩ (Zero ⟨ IsZero refl ⟩))))
  variable-type (CtxExtend Γ x a) (⟨ y ⟩ (Suc (Suc j) ⟨ IsSuc (IsSuc k) ⟩)) =
    trans (wk-ty (subBindDrop {y = x} subRefl) (lookupVar {{src}} Γ (⟨ y ⟩ ((Suc j) ⟨ IsSuc k ⟩))))
      (cong (weakenType {{dst}} (subBindDrop subRefl)) (variable-type Γ (⟨ y ⟩ ((Suc j) ⟨ IsSuc k ⟩))))
  variable-type (CtxLet Γ x u a) (⟨ y ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    trans (wk-ty (subBindDrop {y = x} subRefl) (lookupVar {{src}} Γ (⟨ y ⟩ (Zero ⟨ IsZero refl ⟩))))
      (cong (weakenType {{dst}} (subBindDrop subRefl)) (variable-type Γ (⟨ y ⟩ (Zero ⟨ IsZero refl ⟩))))
  variable-type (CtxLet Γ x u a) (⟨ y ⟩ (Suc (Suc j) ⟨ IsSuc (IsSuc k) ⟩)) =
    trans (wk-ty (subBindDrop {y = x} subRefl) (lookupVar {{src}} Γ (⟨ y ⟩ ((Suc j) ⟨ IsSuc k ⟩))))
      (cong (weakenType {{dst}} (subBindDrop subRefl)) (variable-type Γ (⟨ y ⟩ ((Suc j) ⟨ IsSuc k ⟩))))

  private
    @0 move : (w : α ⊆ β) (m : Maybe (Term {{src}} α)) →
      fmap {{iFunctorMaybe}} term (fmap {{iFunctorMaybe}} (weakenTerm {{src}} w) m) ≡ fmap {{iFunctorMaybe}} (weakenTerm {{dst}} w) (fmap {{iFunctorMaybe}} term m)
    move w Nothing = refl
    move w (Just u) = cong Just (wk w u)

  @0 let-value : (Γ : Context {{src}} α) {@0 y : Name} (i : y ∈ α) →
    fmap {{iFunctorMaybe}} term (lookupLet {{src}} Γ i) ≡ lookupLet {{dst}} (context Γ) i
  let-value CtxEmpty (_ ⟨ () ⟩)
  let-value (CtxExtend Γ x a) (Zero ⟨ IsZero refl ⟩) = refl
  let-value (CtxLet Γ x u a) (Zero ⟨ IsZero refl ⟩) = cong Just (wk (subBindDrop subRefl) u)
  let-value (CtxExtend Γ x a) (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) =
    trans (move (subBindDrop {y = x} subRefl) (lookupLet {{src}} Γ (Zero ⟨ IsZero refl ⟩)))
      (cong (fmap {{iFunctorMaybe}} (weakenTerm {{dst}} (subBindDrop subRefl))) (let-value Γ (Zero ⟨ IsZero refl ⟩)))
  let-value (CtxExtend Γ x a) (Suc (Suc j) ⟨ IsSuc (IsSuc k) ⟩) =
    trans (move (subBindDrop {y = x} subRefl) (lookupLet {{src}} Γ ((Suc j) ⟨ IsSuc k ⟩)))
      (cong (fmap {{iFunctorMaybe}} (weakenTerm {{dst}} (subBindDrop subRefl))) (let-value Γ ((Suc j) ⟨ IsSuc k ⟩)))
  let-value (CtxLet Γ x u a) (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) =
    trans (move (subBindDrop {y = x} subRefl) (lookupLet {{src}} Γ (Zero ⟨ IsZero refl ⟩)))
      (cong (fmap {{iFunctorMaybe}} (weakenTerm {{dst}} (subBindDrop subRefl))) (let-value Γ (Zero ⟨ IsZero refl ⟩)))
  let-value (CtxLet Γ x u a) (Suc (Suc j) ⟨ IsSuc (IsSuc k) ⟩) =
    trans (move (subBindDrop {y = x} subRefl) (lookupLet {{src}} Γ ((Suc j) ⟨ IsSuc k ⟩)))
      (cong (fmap {{iFunctorMaybe}} (weakenTerm {{dst}} (subBindDrop subRefl))) (let-value Γ ((Suc j) ⟨ IsSuc k ⟩)))
