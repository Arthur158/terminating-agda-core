{-# OPTIONS --erasure #-}

-- Total fallback for Core observations. Retain all arguments, fields and
-- definition bodies, including proof data. Only inert type syntax is boxed.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.ErasedCorrectness
open import Agda.Core.Metatheory.ErasureCorrectness
open import Agda.Core.Metatheory.ObservableCorrectness

module Agda.Core.Metatheory.Conservative
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 α β γ : Scope Name
  @0 r : RScope Name
  @0 d : NameData
  @0 c : NameDataCon d
  @0 cs : RScope (NameDataCon d)
  @0 x : Name

keep : Term α → ETerm α
fields : TermS α r → List (ETerm α)
branch : Branch α {d = d} c → EBranch α {d = d} c
branches : Branches α d cs → EBranches α d cs

keep (TVar z) = EVar z
keep (TDef f) = EDef f
keep (TDataCon {d = d} c us) = ECon d c (fields us)
keep (TRecCon rn us) = ERecCon rn (fields us)
keep (TLam y b) = ELam y (keep b)
keep (TApp u a) = EApp (keep u) (keep a)
keep (TProj {rn = rn} u f) = EProj rn (keep u) (value (proj₂ f))
keep (TCase d _ u bs _) = ECase d (keep u) (branches bs)
keep (TLit l) = ELit l
keep (TLet y u b) = ELet y (keep u) (keep b)
keep (TAnn u _) = keep u
keep _ = EBox
fields TSNil = []
fields (TSCons u us) = keep u ∷ fields us
branch (BBranch rc rf b) = EBBranch rc rf (keep b)
branch (BAbsurd rc rf) = EBAbsurd rc rf
branches BsNil = EBsNil
branches (BsCons b bs) = EBsCons (branch b) (branches bs)

@0 table : ESignature
table f = keep <$> getBody sig f

env : α ⇒ β → ESubst α β
env SNil = ESNil
env (SCons s u) = ESCons (env s) (keep u)
@0 wk : (p : α ⊆ β) (u : Term α) → keep (weakenTerm p u) ≡ weakenETerm p (keep u)
@0 wks : (p : α ⊆ β) (u : TermS α r) → fields (weakenTermS p u) ≡ weakenETermList p (fields u)
@0 wkB : (p : α ⊆ β) (u : Branch α {d = d} c) → branch (weakenBranch p u) ≡ weakenEBranch p (branch u)
@0 wkBs : (p : α ⊆ β) (u : Branches α d cs) → branches (weakenBranches p u) ≡ weakenEBranches p (branches u)
wk p (TVar (⟨ y ⟩ k)) = refl
wk p (TDataCon {d = d} c us) = cong (ECon d c) (wks p us)
wk p (TRecCon rn us) = cong (ERecCon rn) (wks p us)
wk p (TApp u a) = cong₂ EApp (wk p u) (wk p a)
wk p (TProj {rn = rn} u f) = cong (λ z → EProj rn z (value (proj₂ f))) (wk p u)
wk p (TCase d _ u bs _) = cong₂ (ECase d) (wk p u) (wkBs p bs)
wk p (TAnn u _) = wk p u
wk p (TLam y b) = cong (ELam y) (wk (subBindKeep p) b)
wk p (TLet y u b) = cong₂ (ELet y) (wk p u) (wk (subBindKeep p) b)
wk p (TDef _) = refl
wk p (TData _ _ _) = refl
wk p (TRec _ _) = refl
wk p (TSort _) = refl
wk p (TPi _ _ _ _) = refl
wk p (TLevel) = refl
wk p (TLZero) = refl
wk p (TLSuc _) = refl
wk p (TLMax _ _) = refl
wk p (TPrimTy _) = refl
wk p (TLit _) = refl
wks p TSNil = refl
wks p (TSCons u us) = cong₂ _∷_ (wk p u) (wks p us)
wkBs p BsNil = refl
wkBs p (BsCons b bs) = cong₂ EBsCons (wkB p b) (wkBs p bs)
wkB p (BAbsurd _ _) = refl
wkB p (BBranch rc rf b) = cong (EBBranch rc rf) (wk (subExtScopeKeep rf p) b)

@0 env-wk : (p : α ⊆ β) (s : γ ⇒ α) → env (weakenSubst p s) ≡ weakenESubst p (env s)
env-wk p SNil = refl
env-wk p (SCons s u) = cong₂ ESCons (env-wk p s) (wk p u)

@0 lift : (s : α ⇒ β) → env (liftBindSubst {x = x} {y = x} s) ≡ liftBindESubst (env s)
lift s = cong (λ z → ESCons z (EVar (⟨ _ ⟩ inHere))) (env-wk (subBindDrop subRefl) s)

opaque
  unfolding ScopeThings RScope extScope substExtScopeKeep extESubstKeep
  @0 many : (rf : Singleton r) (s : α ⇒ β) → env (substExtScopeKeep rf s) ≡ extESubstKeep rf (env s)
  many ([] ⟨ refl ⟩) s = refl
  many ((Erased y ∷ ys) ⟨ refl ⟩) s =
    trans (many (ys ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} s))
          (cong (extESubstKeep (ys ⟨ refl ⟩)) (lift {x = y} s))

opaque
  unfolding ScopeThings RScope
  @0 var : (s : α ⇒ β) (k : x ∈ α) → keep (lookupSubst s x k) ≡ lookupESubst (env s) x k
  var SNil (_ ⟨ () ⟩)
  var (SCons s u) (Zero ⟨ IsZero refl ⟩) = refl
  var (SCons s u) (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = var s (Zero ⟨ IsZero refl ⟩)
  var (SCons s u) (Suc (Suc n) ⟨ IsSuc (IsSuc q) ⟩) = var s (Suc n ⟨ IsSuc q ⟩)

@0 sub : (s : α ⇒ β) (u : Term α) → keep (substTerm s u) ≡ substETerm (env s) (keep u)
@0 subs : (s : α ⇒ β) (u : TermS α r) → fields (substTermS s u) ≡ substETermList (env s) (fields u)
@0 subB : (s : α ⇒ β) (u : Branch α {d = d} c) → branch (substBranch s u) ≡ substEBranch (env s) (branch u)
@0 subBs : (s : α ⇒ β) (u : Branches α d cs) → branches (substBranches s u) ≡ substEBranches (env s) (branches u)
sub s (TVar (⟨ y ⟩ k)) = var s k
sub s (TDataCon {d = d} c us) = cong (ECon d c) (subs s us)
sub s (TRecCon rn us) = cong (ERecCon rn) (subs s us)
sub s (TApp u a) = cong₂ EApp (sub s u) (sub s a)
sub s (TProj {rn = rn} u f) = cong (λ z → EProj rn z (value (proj₂ f))) (sub s u)
sub s (TCase d _ u bs _) = cong₂ (ECase d) (sub s u) (subBs s bs)
sub s (TAnn u _) = sub s u
sub s (TLam y b) = cong (ELam y) (trans (sub (liftBindSubst s) b) (cong (λ z → substETerm z (keep b)) (lift s)))
sub s (TLet y u b) = cong₂ (ELet y) (sub s u) (trans (sub (liftBindSubst s) b) (cong (λ z → substETerm z (keep b)) (lift s)))
sub s (TDef _) = refl
sub s (TData _ _ _) = refl
sub s (TRec _ _) = refl
sub s (TSort _) = refl
sub s (TPi _ _ _ _) = refl
sub s (TLevel) = refl
sub s (TLZero) = refl
sub s (TLSuc _) = refl
sub s (TLMax _ _) = refl
sub s (TPrimTy _) = refl
sub s (TLit _) = refl
subs s TSNil = refl
subs s (TSCons u us) = cong₂ _∷_ (sub s u) (subs s us)
subBs s BsNil = refl
subBs s (BsCons b bs) = cong₂ EBsCons (subB s b) (subBs s bs)
subB s (BAbsurd _ _) = refl
subB s (BBranch rc rf b) = cong (EBBranch rc rf) (trans (sub (substExtScopeKeep rf s) b) (cong (λ z → substETerm z (keep b)) (many rf s)))

opaque
  unfolding ScopeThings RScope extScope extESubstList
  @0 extend : (rf : Singleton r) (s : α ⇒ β) (us : TermS β r)
    → extESubstList rf (env s) (fields us) ≡ Just (env (extSubst s us))
  extend ([] ⟨ refl ⟩) s TSNil = refl
  extend ((Erased y ∷ ys) ⟨ refl ⟩) s (TSCons u us) =
    extend (ys ⟨ refl ⟩) (SCons {x = y} s u) us

  @0 field-at : (us : TermS α r) (f : NameInR r)
    → lookupEListIdx (fields us) (value (proj₂ f)) ≡ Just (keep (lookupNameRinTermS us f))
  field-at TSNil (⟨ _ ⟩ (_ ⟨ () ⟩))
  field-at (TSCons u us) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = refl
  field-at (TSCons u us) (⟨ z ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) =
    field-at us (⟨ z ⟩ (Zero ⟨ IsZeroR refl ⟩))
  field-at (TSCons u us) (⟨ z ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR p) ⟩)) =
    field-at us (⟨ z ⟩ (Suc n ⟨ IsSucR p ⟩))

  @0 select : (bs : Branches α d cs) (c : NameDataCon d)
    {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    → lookupBranch bs c ≡ Just (rf , b)
    → lookupEBranch c (branches bs) ≡ Just (EBBranch (sing c) rf (keep b))
  select BsNil c ()
  select (BsCons (BBranch (sing k) rf u) bs) c eq with decNamesInR k c | decNamesInR c k
  ... | True ⟨ refl ⟩ | True ⟨ refl ⟩ = cong (λ z → Just (EBBranch (sing c) (fst z) (keep (snd z)))) (just-inj eq)
  ... | True ⟨ refl ⟩ | False ⟨ n ⟩ = ⊥-elim (n refl)
  ... | False ⟨ n ⟩ | True ⟨ refl ⟩ = ⊥-elim (n refl)
  ... | False ⟨ _ ⟩ | False ⟨ _ ⟩ = select bs c eq
  select (BsCons (BAbsurd (sing k) rf) bs) c eq with decNamesInR k c | decNamesInR c k
  ... | True ⟨ refl ⟩ | _ = ⊥-elim (bad eq)
    where
      bad : ∀ {A : Set} {z : A} → Nothing ≡ Just z → ⊥
      bad ()
  ... | False ⟨ n ⟩ | True ⟨ refl ⟩ = ⊥-elim (n refl)
  ... | False ⟨ _ ⟩ | False ⟨ _ ⟩ = select bs c eq

@0 simulate : ∀ {u v} → EvalC u v → EvalE table (keep u) (keep v)
simulate EvCLam = EvLam
simulate EvCDataCon = EvCon
simulate EvCRecCon = EvRecCon
simulate EvCLit = EvLit
simulate EvCData = EvBox
simulate EvCRec = EvBox
simulate EvCPi = EvBox
simulate EvCSort = EvBox
simulate EvCLevel = EvBox
simulate EvCLZero = EvBox
simulate EvCLSuc = EvBox
simulate EvCLMax = EvBox
simulate EvCPrimTy = EvBox
simulate (EvCDefSome eq e) = EvDefSome (cong (keep <$>_) eq) (simulate e)
simulate (EvCDefNone eq) = EvDefNone (cong (keep <$>_) eq)
simulate (EvCAnn e) = simulate e
simulate (EvCLet {u = a} {body = b} e) =
  EvLet (transport (λ z → EvalE table z _) (trans (sub (SCons SNil a) b) (substESNil-eq-substETop (keep a) (keep b))) (simulate e))
simulate (EvCAppBeta {a = a} {b = b} h e) =
  EvAppBeta (simulate h) (transport (λ z → EvalE table z _) (trans (sub (SCons SNil a) b) (substESNil-eq-substETop (keep a) (keep b))) (simulate e))
simulate (EvCProjRec {args = us} {f = f} h e) =
  EvProjRec (simulate h) (field-at us f) (simulate e)
simulate (EvCCaseBranch {c = c} {args = us} {bs = bs} {rF = rf} {body = b} h eq e) =
  EvCaseBranch (simulate h) (select bs c eq) (extend rf SNil us)
    (transport (λ z → EvalE table z _) (sub (extSubst SNil us) b) (simulate e))

mutual
  @0 preserves : ∀ {u ov} → EvalCObs u ov → EvalEObs table (keep u) ov
  preserves OCErased = OEErased
  preserves (OCLit e) = OELit (simulate e)
  preserves (OCCon _ _ e os) = OECon (simulate e) (preserves-fields os)
  preserves (OCRec _ _ e os) = OERec (simulate e) (preserves-fields os)

  @0 preserves-fields : ∀ {qs} {us : TermS mempty r} {os}
    → EvalCObsS qs us os → EvalEObsList table (fields us) os
  preserves-fields OCSNil = OENil
  preserves-fields (OCSConsΩ o os) = OECons (preserves o) (preserves-fields os)
  preserves-fields (OCSCons0 os) = OECons OEErased (preserves-fields os)
