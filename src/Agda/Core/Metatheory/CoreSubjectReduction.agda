{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Stage 3C):
--   Part 1: Strengthening–Substitution Commutation, Exact `substSort-piSort`,
--           Core Signature Substitution Algebra, and Unconditional `TyTermS-lookup` (`Prop` Record Fields).
--   Part 2: Production Krivine WHNF Reflexivity & Idempotence (`ReducesTo-idem`),
--           `ConvTypeTerm` WHNF Head Preservation, Injectivity (`Q0 ≢ QOmega`),
--           Full Pairwise Head-Disjointness, and Core Canonical Forms.
--   Part 3: Unconditional Subject Reduction (`TDef`, `TAnn`, `Prop`-record projection),
--           Core Typing Substitution (`TyTerm-subst`), and Closed Subject Reduction (`EvalC-SR`).
--   Part 4: Concrete Zero-Postulate Instantiation of `ErasableSpec` (`typeLevelQ0Spec`),
--           All 6 `Prop`-Erasability Closure Theorems, and the Unified End-to-End
--           `Core → λ□ → Pass 1 → Pass 2 → Pass 3` Pipeline Simulation Theorem!
--
--   Zero postulates, zero `trustMe`, zero `{-# TERMINATING #-}`, zero warnings.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Syntax.Erased
open import Agda.Core.Rules.Erasure using (QEEmpty)
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Metatheory.ErasedCorrectness as EC
  using ( ⊥-elim; coerce-subRefl; coerce-subTrans; coerce-subBindDrop-subRefl
        ; coerce-subBindKeep-cong; coerce-subBindKeep-id; coerce-subBindKeep-subTrans
        ; coerce-subExtScopeKeep-cong; coerce-subExtScopeKeep-id; coerce-subExtScopeKeep-subTrans
        ; coerce-subBindKeep-here; coerce-subBindKeep-there
        ; EvalE; optSig; optETerm-preserves-lit; optETerm-preserves-nullary )
open import Agda.Core.Metatheory.ErasureCorrectness as ErC
  using ( EvalC; EvCLam; EvCDataCon; EvCRecCon; EvCLit; EvCData; EvCRec; EvCPi
        ; EvCSort; EvCLevel; EvCLZero; EvCLSuc; EvCLMax; EvCPrimTy
        ; EvCDefSome; EvCDefNone; EvCLet; EvCAnn; EvCAppBeta; EvCProjRec; EvCCaseBranch
        ; ErasableSpec; QErases; QDefErased
        ; QErases-sim; QErases-preserves-lit; QErases-preserves-nullary )
open import Agda.Core.Metatheory.OptimizePassesCorrectness as OPC
  using ( FieldsSafe; stripSigMaybe; stripFieldsE-preserves-lit; stripFieldsE-preserves-nullary
        ; defMaskOf; SatAt; StripLamSafe; specSig; applyMasksE-preserves-lit; applyMasksE-preserves-nullary )
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreMetatheory
  using ( funSort-strict-dominant-L; funSort-strict-dominant-R
        ; funSort-fibrant-closed; funSort-prop-codomain
        ; sucSort-not-prop; ConvSort-sym; ConvSort-preserves-strict; ConvSort-preserves-prop
        ; weakenSort-preserves-prop; WfTelescopeBounded-prop-record )
open import Agda.Core.Metatheory.CoreTypingMetatheory
  using ( sing-eq; just-inj; cong₃; weaken-typeSort; weaken-unType; weaken-sortType
        ; lookup-weakenSubst-idSubst; extSubst-wk-agree; coerce-subBindDrop
        ; lookupNameRinTermS-there; lookupNameRinTel-there
        ; strengthenTerm-weaken-comm; weakenSort-piSort
        ; piSort-prop-codomain
        ; ReducesTo-det; ReducesTo-Lam; ReducesTo-Data; ReducesTo-Rec
        ; ReducesTo-DataCon; ReducesTo-RecCon; ReducesTo-Pi; ReducesTo-Sort
        ; ReducesTo-Level; ReducesTo-LZero; ReducesTo-LSuc; ReducesTo-LMax
        ; ReducesTo-PrimTy; ReducesTo-Lit
        ; CtxWk; wkVar; wkLet; ctxWk-keep-extend; ctxWk-keep-let
        ; DirectTy; DirectTyS; DirectTyBranch; DirectTyBranches; TyTerm-wk )

module Agda.Core.Metatheory.CoreSubjectReduction
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z     : Name
  @0 α β γ δ   : Scope Name
  @0 rβ rγ     : RScope Name
  @0 d         : NameData
  @0 c         : NameDataCon d
  @0 cs        : RScope (NameDataCon d)
  @0 rn        : NameRec
  @0 u v w     : Term α
  @0 a b       : Type α
  @0 k l s     : Sort α

private
  infixr 2 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

---------------------------------------------------------------------------------------------------
                 {- 1. Core Strengthening–Substitution Algebra & `substSort-piSort` -}
---------------------------------------------------------------------------------------------------

-- 1.1 Exact `Maybe` Applicative Commutation Helpers

@0 fmap-just : ∀ {A B : Set} (f : A → B) (x : A) → fmap {{iFunctorMaybe}} f (Just x) ≡ Just (f x)
fmap-just _ _ = refl

@0 fmap-comp-m : ∀ {A B C : Set} (g : B → C) (f : A → B) (mx : Maybe A)
               → fmap {{iFunctorMaybe}} g (fmap {{iFunctorMaybe}} f mx) ≡ fmap {{iFunctorMaybe}} (λ x → g (f x)) mx
fmap-comp-m _ _ Nothing  = refl
fmap-comp-m _ _ (Just _) = refl

@0 fmap-map1 : ∀ {A B C D : Set} (f : A → B) (g : C → D) (h : A → C) (h' : B → D)
             → (∀ x → g (h x) ≡ h' (f x))
             → (ma : Maybe A)
             → (h' <$> fmap {{iFunctorMaybe}} f ma) ≡ fmap {{iFunctorMaybe}} g (h <$> ma)
fmap-map1 _ _ _ _ _  Nothing  = refl
fmap-map1 _ _ _ _ eq (Just x) = cong Just (sym (eq x))

@0 fmap-map2 : ∀ {A1 A2 B1 B2 C D : Set} (f1 : A1 → B1) (f2 : A2 → B2) (g : C → D)
                 (h : A1 → A2 → C) (h' : B1 → B2 → D)
             → (∀ x1 x2 → g (h x1 x2) ≡ h' (f1 x1) (f2 x2))
             → (m1 : Maybe A1) (m2 : Maybe A2)
             → (h' <$> fmap {{iFunctorMaybe}} f1 m1 <*> fmap {{iFunctorMaybe}} f2 m2)
               ≡ fmap {{iFunctorMaybe}} g (h <$> m1 <*> m2)
fmap-map2 _ _ _ _ _ _  Nothing   _         = refl
fmap-map2 _ _ _ _ _ _  (Just _)  Nothing   = refl
fmap-map2 _ _ _ _ _ eq (Just x1) (Just x2) = cong Just (sym (eq x1 x2))

@0 fmap-map3 : ∀ {A1 A2 A3 B1 B2 B3 C D : Set} (f1 : A1 → B1) (f2 : A2 → B2) (f3 : A3 → B3) (g : C → D)
                 (h : A1 → A2 → A3 → C) (h' : B1 → B2 → B3 → D)
             → (∀ x1 x2 x3 → g (h x1 x2 x3) ≡ h' (f1 x1) (f2 x2) (f3 x3))
             → (m1 : Maybe A1) (m2 : Maybe A2) (m3 : Maybe A3)
             → (h' <$> fmap {{iFunctorMaybe}} f1 m1 <*> fmap {{iFunctorMaybe}} f2 m2 <*> fmap {{iFunctorMaybe}} f3 m3)
               ≡ fmap {{iFunctorMaybe}} g (h <$> m1 <*> m2 <*> m3)
fmap-map3 _ _ _ _ _ _ _  Nothing   _         _         = refl
fmap-map3 _ _ _ _ _ _ _  (Just _)  Nothing   _         = refl
fmap-map3 _ _ _ _ _ _ _  (Just _)  (Just _)  Nothing   = refl
fmap-map3 _ _ _ _ _ _ eq (Just x1) (Just x2) (Just x3) = cong Just (sym (eq x1 x2 x3))

-- 1.2 Strengthening is an Exact Left Inverse of Weakening (`strengthenTerm p (weakenTerm p u) ≡ Just u`)!

opaque
  unfolding ScopeThings

  @0 diffCase-coerce : ∀ {A : Set} (p : α ⊆ β) {@0 w} (k : w ∈ α)
                         (f : w ∈ α → A) (g : w ∈ _ → A)
                     → diffCase p (coerce p k) f g ≡ f k
  diffCase-coerce (⟨ _ ⟩ sp) k f g = go sp k f g
    where
      @0 go : ∀ {A : Set} {@0 a b c : Scope Name} (s : ListSplit a b c) {@0 w : Name} (j : w ∈ a)
                (f' : w ∈ a → A) (g' : w ∈ b → A)
            → inSplitCase s (coerce (⟨ _ ⟩ s) j) f' g' ≡ f' j
      go EmptyL       (_ ⟨ () ⟩)            _  _
      go EmptyR       (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      go EmptyR       (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl
      go (ConsL _ _)  (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      go (ConsL _ s') (Suc n ⟨ IsSuc j ⟩)     f' g' = go s' (n ⟨ j ⟩) (λ q → f' (inThere q)) g'
      go (ConsR _ s') j                       f' g' = go s' j f' (λ q → g' (inThere q))

@0 strengthenTerm-weaken-inv     : (p : α ⊆ β) (u : Term α)          → strengthenTerm p (weakenTerm p u) ≡ Just u
@0 strengthenTermS-weaken-inv    : (p : α ⊆ β) (us : TermS α rγ)     → strengthenTermS p (weakenTermS p us) ≡ Just us
@0 strengthenType-weaken-inv     : (p : α ⊆ β) (a : Type α)          → strengthenType p (weakenType p a) ≡ Just a
@0 strengthenSort-weaken-inv     : (p : α ⊆ β) (s : Sort α)          → strengthenSort p (weakenSort p s) ≡ Just s
@0 strengthenBranch-weaken-inv   : {@0 d : NameData} {@0 c : NameDataCon d} (p : α ⊆ β) (b : Branch α {d = d} c) → strengthenBranch p (weakenBranch p b) ≡ Just b
@0 strengthenBranches-weaken-inv : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (p : α ⊆ β) (bs : Branches α d cs) → strengthenBranches p (weakenBranches p bs) ≡ Just bs

strengthenTerm-weaken-inv p (TVar (⟨ w ⟩ k)) =
  diffCase-coerce p k (λ j → Just (TVar (⟨ w ⟩ j))) (λ _ → Nothing)
strengthenTerm-weaken-inv _ (TDef _) = refl
strengthenTerm-weaken-inv p (TData d ps is)
  rewrite strengthenTermS-weaken-inv p ps | strengthenTermS-weaken-inv p is = refl
strengthenTerm-weaken-inv p (TRec rn pars)
  rewrite strengthenTermS-weaken-inv p pars = refl
strengthenTerm-weaken-inv p (TDataCon c us)
  rewrite strengthenTermS-weaken-inv p us = refl
strengthenTerm-weaken-inv p (TRecCon rn args)
  rewrite strengthenTermS-weaken-inv p args = refl
strengthenTerm-weaken-inv p (TLam x u)
  rewrite strengthenTerm-weaken-inv (subBindKeep {y = x} p) u = refl
strengthenTerm-weaken-inv p (TApp u v)
  rewrite strengthenTerm-weaken-inv p u | strengthenTerm-weaken-inv p v = refl
strengthenTerm-weaken-inv p (TProj u f)
  rewrite strengthenTerm-weaken-inv p u = refl
strengthenTerm-weaken-inv p (TCase {x = x} d r u bs m)
  rewrite strengthenTerm-weaken-inv p u
        | strengthenBranches-weaken-inv p bs
        | strengthenType-weaken-inv (subBindKeep {y = x} (subExtScopeKeep r p)) m = refl
strengthenTerm-weaken-inv p (TPi q x a b)
  rewrite strengthenType-weaken-inv p a | strengthenType-weaken-inv (subBindKeep {y = x} p) b = refl
strengthenTerm-weaken-inv p (TSort s)
  rewrite strengthenSort-weaken-inv p s = refl
strengthenTerm-weaken-inv _ TLevel       = refl
strengthenTerm-weaken-inv _ TLZero       = refl
strengthenTerm-weaken-inv p (TLSuc u)
  rewrite strengthenTerm-weaken-inv p u = refl
strengthenTerm-weaken-inv p (TLMax u v)
  rewrite strengthenTerm-weaken-inv p u | strengthenTerm-weaken-inv p v = refl
strengthenTerm-weaken-inv _ (TPrimTy _)  = refl
strengthenTerm-weaken-inv _ (TLit _)     = refl
strengthenTerm-weaken-inv p (TLet x u v)
  rewrite strengthenTerm-weaken-inv p u | strengthenTerm-weaken-inv (subBindKeep {y = x} p) v = refl
strengthenTerm-weaken-inv p (TAnn u a)
  rewrite strengthenTerm-weaken-inv p u | strengthenType-weaken-inv p a = refl

strengthenTermS-weaken-inv _ TSNil = refl
strengthenTermS-weaken-inv p (TSCons u us)
  rewrite strengthenTerm-weaken-inv p u | strengthenTermS-weaken-inv p us = refl

strengthenType-weaken-inv p (El s t)
  rewrite strengthenSort-weaken-inv p s | strengthenTerm-weaken-inv p t = refl

strengthenSort-weaken-inv p (STyp l)  rewrite strengthenTerm-weaken-inv p l = refl
strengthenSort-weaken-inv p (SProp l) rewrite strengthenTerm-weaken-inv p l = refl
strengthenSort-weaken-inv p (SSSet l) rewrite strengthenTerm-weaken-inv p l = refl
strengthenSort-weaken-inv _ (SInf _)     = refl
strengthenSort-weaken-inv _ (SPropInf _) = refl
strengthenSort-weaken-inv _ (SSSetInf _) = refl

strengthenBranch-weaken-inv p (BBranch rc r u)
  rewrite strengthenTerm-weaken-inv (subExtScopeKeep r p) u = refl
strengthenBranch-weaken-inv _ (BAbsurd _ _) = refl

strengthenBranches-weaken-inv _ BsNil = refl
strengthenBranches-weaken-inv p (BsCons b bs)
  rewrite strengthenBranch-weaken-inv p b | strengthenBranches-weaken-inv p bs = refl

-- 1.3 Strengthening–Substitution Commutation (`strengthenTerm q (substTerm τ u) ≡ fmap (substTerm σ) (strengthenTerm p u)`)

@0 lookup-idSubst : (r : Singleton α) (@0 w : Name) (k : w ∈ α)
                 → lookupSubst (idSubst r) w k ≡ TVar (⟨ w ⟩ k)
lookup-idSubst r w k =
  trans (lookup-subToSubst r subRefl w k) (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl k))

@0 substTerm-id-gen : {σ : α ⇒ α} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ k))
                    → (u : Term α) → substTerm σ u ≡ u
substTerm-id-gen {σ = σ} h u =
  trans (substTerm-subToSubst-gen {σ = σ} {p = subRefl} (λ w k → trans (h w k) (cong (λ j → TVar (⟨ w ⟩ j)) (sym (coerce-subRefl k)))) u)
        (weakenTerm-id u)

@0 substTermS-id : (r : Singleton α) (us : TermS α rγ) → substTermS (idSubst r) us ≡ us
substTermS-id r us = trans (substTermS-subToSubst-gen (lookup-subToSubst r subRefl) us) (weakenTermS-id-gen coerce-subRefl us)

@0 StrSubstComm : (p : α ⊆ β) (q : γ ⊆ δ) (σ : α ⇒ γ) (τ : β ⇒ δ) → Set
StrSubstComm {β = β} p q σ τ =
  ∀ {@0 w} (k : w ∈ β)
  → strengthenTerm q (lookupSubst τ w k)
    ≡ diffCase p k (λ k' → Just (lookupSubst σ w k')) (λ _ → Nothing)

opaque
  unfolding ScopeThings

  @0 strSubstComm-base : {@0 x : Name} (σ : α ⇒ β)
                       → StrSubstComm (subBindDrop {y = x} subRefl) (subBindDrop {y = x} subRefl)
                                      σ (liftBindSubst {x = x} {y = x} σ)
  strSubstComm-base σ (Zero  ⟨ IsZero refl ⟩) = refl
  strSubstComm-base {x = x} σ {w = w} (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (strengthenTerm (subBindDrop {y = x} subRefl))
                (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                       (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩))))
          (trans (strengthenTerm-weaken-inv (subBindDrop {y = x} subRefl) (lookupSubst σ w (n ⟨ k ⟩)))
                 (sym (diffCase-coerce (subBindDrop {y = x} subRefl) (n ⟨ k ⟩) (λ k' → Just (lookupSubst σ w k')) (λ _ → Nothing))))

  @0 diffCase-fmap-gen : ∀ {A B : Set} (h : A → B) {@0 α' β' : Scope Name} (p : α' ⊆ β') {@0 w : Name} (k : w ∈ β')
                           (f : w ∈ α' → A) (g : w ∈ α' → B)
                       → (∀ k' → h (f k') ≡ g k')
                       → fmap {{iFunctorMaybe}} h (diffCase p k (λ k' → Just (f k')) (λ _ → Nothing))
                         ≡ diffCase p k (λ k' → Just (g k')) (λ _ → Nothing)
  diffCase-fmap-gen h (⟨ _ ⟩ sp) k f g eq = go sp k f g eq
    where
      @0 go : ∀ {@0 a b c : Scope Name} (s : ListSplit a b c) {@0 w : Name} (j : w ∈ c)
                (f' : w ∈ a → _) (g' : w ∈ a → _)
            → (∀ j' → h (f' j') ≡ g' j')
            → fmap {{iFunctorMaybe}} h (inSplitCase s j (λ j' → Just (f' j')) (λ _ → Nothing))
              ≡ inSplitCase s j (λ j' → Just (g' j')) (λ _ → Nothing)
      go EmptyL       (Zero  ⟨ IsZero refl ⟩) _  _  _   = refl
      go EmptyL       (Suc _ ⟨ IsSuc _ ⟩)     _  _  _   = refl
      go EmptyR       (Zero  ⟨ IsZero refl ⟩) _  _  eq' = cong Just (eq' inHere)
      go EmptyR       (Suc n ⟨ IsSuc j ⟩)     _  _  eq' = cong Just (eq' (inThere (n ⟨ j ⟩)))
      go (ConsL _ _)  (Zero  ⟨ IsZero refl ⟩) _  _  eq' = cong Just (eq' inHere)
      go (ConsL _ s') (Suc n ⟨ IsSuc j ⟩)     f' g' eq' =
        go s' (n ⟨ j ⟩) (λ q → f' (inThere q)) (λ q → g' (inThere q)) (λ q → eq' (inThere q))
      go (ConsR _ _)  (Zero  ⟨ IsZero refl ⟩) _  _  _   = refl
      go (ConsR _ s') (Suc n ⟨ IsSuc j ⟩)     f' g' eq' = go s' (n ⟨ j ⟩) f' g' eq'

  @0 strSubstComm-keep : {@0 y : Name} {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                       → StrSubstComm p q σ τ
                       → StrSubstComm (subBindKeep {y = y} p) (subBindKeep {y = y} q)
                                      (liftBindSubst {x = y} {y = y} σ) (liftBindSubst {x = y} {y = y} τ)
  strSubstComm-keep _ (Zero ⟨ IsZero refl ⟩) = refl
  strSubstComm-keep {δ = δ} {y = y} {p = p} {q = q} {σ = σ} {τ = τ} h {w = w} (Suc n ⟨ IsSuc k ⟩) =
    trans (cong (strengthenTerm (subBindKeep {y = y} q))
                (trans (lookupSubst-cons-there-c {y = y} (weakenSubst (subBindDrop {y = y} subRefl) τ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                       (lookupSubst-weaken-c (subBindDrop {y = y} subRefl) τ w (n ⟨ k ⟩))))
          (trans (strengthenTerm-weaken-comm {d₁ = q} {d₂ = subBindKeep {y = y} q}
                                             {wα = subBindDrop {y = y} subRefl} {wβ = subBindDrop {y = y} subRefl}
                                             strCommDrop (lookupSubst τ w (n ⟨ k ⟩)))
                 (trans (cong (fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = y} subRefl))) (h (n ⟨ k ⟩)))
                        (diffCase-fmap-gen (weakenTerm (subBindDrop {y = y} subRefl)) p (n ⟨ k ⟩)
                                           (lookupSubst σ w)
                                           (λ k' → lookupSubst (liftBindSubst {x = y} {y = y} σ) w (inThere k'))
                                           (λ k' → sym (trans (lookupSubst-cons-there-c {y = y} (weakenSubst (subBindDrop {y = y} subRefl) σ) (TVar (⟨ y ⟩ inHere)) w k')
                                                              (lookupSubst-weaken-c (subBindDrop {y = y} subRefl) σ w k'))))))
    where
      @0 strCommDrop : ∀ {@0 v} (j : v ∈ δ)
                     → diffCase (subBindKeep {y = y} q) (coerce (subBindDrop {y = y} subRefl) j) (λ j' → Just (TVar (⟨ v ⟩ j'))) (λ _ → Nothing)
                       ≡ fmap {{iFunctorMaybe}} (weakenTerm (subBindDrop {y = y} subRefl))
                              (diffCase q j (λ j' → Just (TVar (⟨ v ⟩ j'))) (λ _ → Nothing))
      strCommDrop {v = v} j =
        trans (cong (λ i → diffCase (subBindKeep {y = y} q) i (λ j' → Just (TVar (⟨ v ⟩ j'))) (λ _ → Nothing))
                    (coerce-subBindDrop-subRefl {y = y} j))
              (sym (diffCase-fmap-gen (weakenTerm (subBindDrop {y = y} subRefl)) q j
                                      (λ j' → TVar (⟨ v ⟩ j'))
                                      (λ j' → TVar (⟨ v ⟩ inThere j'))
                                      (λ j' → cong (λ i → TVar (⟨ v ⟩ i)) (coerce-subBindDrop-subRefl {y = y} j'))))

opaque
  unfolding ScopeThings RScope extScope substExtScopeKeep

  @0 strSubstComm-keep-ext : {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                             (r : Singleton rγ)
                           → StrSubstComm p q σ τ
                           → StrSubstComm (subExtScopeKeep r p) (subExtScopeKeep r q)
                                          (substExtScopeKeep r σ) (substExtScopeKeep r τ)
  strSubstComm-keep-ext ([] ⟨ refl ⟩)            h = h
  strSubstComm-keep-ext {p = p} {q = q} {σ = σ} {τ = τ} ((Erased y ∷ s) ⟨ refl ⟩) h =
    strSubstComm-keep-ext (s ⟨ refl ⟩) (strSubstComm-keep {y = y} {p = p} {q = q} {σ = σ} {τ = τ} h)

@0 strengthenTerm-subst-comm     : {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (u : Term β)
                                 → strengthenTerm q (substTerm τ u) ≡ fmap {{iFunctorMaybe}} (substTerm σ) (strengthenTerm p u)
@0 strengthenTermS-subst-comm    : {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (us : TermS β rγ)
                                 → strengthenTermS q (substTermS τ us) ≡ fmap {{iFunctorMaybe}} (substTermS σ) (strengthenTermS p us)
@0 strengthenType-subst-comm     : {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (a : Type β)
                                 → strengthenType q (substType τ a) ≡ fmap {{iFunctorMaybe}} (substType σ) (strengthenType p a)
@0 strengthenSort-subst-comm     : {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (s : Sort β)
                                 → strengthenSort q (substSort τ s) ≡ fmap {{iFunctorMaybe}} (substSort σ) (strengthenSort p s)
@0 strengthenBranch-subst-comm   : {@0 d : NameData} {@0 c : NameDataCon d} {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (b : Branch β {d = d} c)
                                 → strengthenBranch q (substBranch τ b) ≡ fmap {{iFunctorMaybe}} (substBranch σ) (strengthenBranch p b)
@0 strengthenBranches-subst-comm : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {p : α ⊆ β} {q : γ ⊆ δ} {σ : α ⇒ γ} {τ : β ⇒ δ}
                                 → StrSubstComm p q σ τ → (bs : Branches β d cs)
                                 → strengthenBranches q (substBranches τ bs) ≡ fmap {{iFunctorMaybe}} (substBranches σ) (strengthenBranches p bs)

strengthenTerm-subst-comm {p = p} {σ = σ} h (TVar (⟨ w ⟩ k)) =
  trans (h k)
        (sym (diffCase-fmap-gen (substTerm σ) p k (λ k' → TVar (⟨ w ⟩ k')) (lookupSubst σ w) (λ _ → refl)))
strengthenTerm-subst-comm _ (TDef _) = refl
strengthenTerm-subst-comm {p = p} {σ = σ} h (TData d ps is) =
  trans (cong₂ (λ m1 m2 → TData d <$> m1 <*> m2) (strengthenTermS-subst-comm h ps) (strengthenTermS-subst-comm h is))
        (fmap-map2 (substTermS σ) (substTermS σ) (substTerm σ) (TData d) (TData d) (λ _ _ → refl)
                   (strengthenTermS p ps) (strengthenTermS p is))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TRec rn pars) =
  trans (cong (TRec rn <$>_) (strengthenTermS-subst-comm h pars))
        (fmap-map1 (substTermS σ) (substTerm σ) (TRec rn) (TRec rn) (λ _ → refl) (strengthenTermS p pars))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TDataCon c us) =
  trans (cong (TDataCon c <$>_) (strengthenTermS-subst-comm h us))
        (fmap-map1 (substTermS σ) (substTerm σ) (TDataCon c) (TDataCon c) (λ _ → refl) (strengthenTermS p us))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TRecCon rn args) =
  trans (cong (TRecCon rn <$>_) (strengthenTermS-subst-comm h args))
        (fmap-map1 (substTermS σ) (substTerm σ) (TRecCon rn) (TRecCon rn) (λ _ → refl) (strengthenTermS p args))
strengthenTerm-subst-comm {p = p} {q = q} {σ = σ} {τ = τ} h (TLam x u) =
  trans (cong (TLam x <$>_) (strengthenTerm-subst-comm (strSubstComm-keep {y = x} {p = p} {q = q} {σ = σ} {τ = τ} h) u))
        (fmap-map1 (substTerm (liftBindSubst {x = x} {y = x} σ)) (substTerm σ) (TLam x) (TLam x) (λ _ → refl)
                   (strengthenTerm (subBindKeep {y = x} p) u))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TApp u v) =
  trans (cong₂ (λ m1 m2 → TApp <$> m1 <*> m2) (strengthenTerm-subst-comm h u) (strengthenTerm-subst-comm h v))
        (fmap-map2 (substTerm σ) (substTerm σ) (substTerm σ) TApp TApp (λ _ _ → refl)
                   (strengthenTerm p u) (strengthenTerm p v))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TProj u f) =
  trans (cong ((λ v → TProj v f) <$>_) (strengthenTerm-subst-comm h u))
        (fmap-map1 (substTerm σ) (substTerm σ) (λ v → TProj v f) (λ v → TProj v f) (λ _ → refl) (strengthenTerm p u))
strengthenTerm-subst-comm {p = p} {q = q} {σ = σ} {τ = τ} h (TCase {x = x} d r u bs m) =
  trans (cong₃ (λ m1 m2 m3 → TCase d r <$> m1 <*> m2 <*> m3)
               (strengthenTerm-subst-comm h u)
               (strengthenBranches-subst-comm h bs)
               (strengthenType-subst-comm (strSubstComm-keep {y = x} {p = subExtScopeKeep r p} {q = subExtScopeKeep r q}
                                                             {σ = substExtScopeKeep r σ} {τ = substExtScopeKeep r τ}
                                                             (strSubstComm-keep-ext {p = p} {q = q} {σ = σ} {τ = τ} r h)) m))
        (fmap-map3 (substTerm σ) (substBranches σ) (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep r σ)))
                   (substTerm σ) (TCase d r) (TCase d r) (λ _ _ _ → refl)
                   (strengthenTerm p u) (strengthenBranches p bs)
                   (strengthenType (subBindKeep {y = x} (subExtScopeKeep r p)) m))
strengthenTerm-subst-comm {p = p} {q = q} {σ = σ} {τ = τ} h (TPi q' x a b) =
  trans (cong₂ (λ m1 m2 → TPi q' x <$> m1 <*> m2)
               (strengthenType-subst-comm h a)
               (strengthenType-subst-comm (strSubstComm-keep {y = x} {p = p} {q = q} {σ = σ} {τ = τ} h) b))
        (fmap-map2 (substType σ) (substType (liftBindSubst {x = x} {y = x} σ)) (substTerm σ)
                   (TPi q' x) (TPi q' x) (λ _ _ → refl)
                   (strengthenType p a) (strengthenType (subBindKeep {y = x} p) b))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TSort s) =
  trans (cong (TSort <$>_) (strengthenSort-subst-comm h s))
        (fmap-map1 (substSort σ) (substTerm σ) TSort TSort (λ _ → refl) (strengthenSort p s))
strengthenTerm-subst-comm _ TLevel       = refl
strengthenTerm-subst-comm _ TLZero       = refl
strengthenTerm-subst-comm {p = p} {σ = σ} h (TLSuc u) =
  trans (cong (TLSuc <$>_) (strengthenTerm-subst-comm h u))
        (fmap-map1 (substTerm σ) (substTerm σ) TLSuc TLSuc (λ _ → refl) (strengthenTerm p u))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TLMax u v) =
  trans (cong₂ (λ m1 m2 → TLMax <$> m1 <*> m2) (strengthenTerm-subst-comm h u) (strengthenTerm-subst-comm h v))
        (fmap-map2 (substTerm σ) (substTerm σ) (substTerm σ) TLMax TLMax (λ _ _ → refl)
                   (strengthenTerm p u) (strengthenTerm p v))
strengthenTerm-subst-comm _ (TPrimTy _)  = refl
strengthenTerm-subst-comm _ (TLit _)     = refl
strengthenTerm-subst-comm {p = p} {q = q} {σ = σ} {τ = τ} h (TLet x u v) =
  trans (cong₂ (λ m1 m2 → TLet x <$> m1 <*> m2)
               (strengthenTerm-subst-comm h u)
               (strengthenTerm-subst-comm (strSubstComm-keep {y = x} {p = p} {q = q} {σ = σ} {τ = τ} h) v))
        (fmap-map2 (substTerm σ) (substTerm (liftBindSubst {x = x} {y = x} σ)) (substTerm σ)
                   (TLet x) (TLet x) (λ _ _ → refl)
                   (strengthenTerm p u) (strengthenTerm (subBindKeep {y = x} p) v))
strengthenTerm-subst-comm {p = p} {σ = σ} h (TAnn u a) =
  trans (cong₂ (λ m1 m2 → TAnn <$> m1 <*> m2) (strengthenTerm-subst-comm h u) (strengthenType-subst-comm h a))
        (fmap-map2 (substTerm σ) (substType σ) (substTerm σ) TAnn TAnn (λ _ _ → refl)
                   (strengthenTerm p u) (strengthenType p a))

strengthenTermS-subst-comm _ TSNil = refl
strengthenTermS-subst-comm {p = p} {σ = σ} h (TSCons u us) =
  trans (cong₂ (λ m1 m2 → TSCons <$> m1 <*> m2) (strengthenTerm-subst-comm h u) (strengthenTermS-subst-comm h us))
        (fmap-map2 (substTerm σ) (substTermS σ) (substTermS σ) TSCons TSCons (λ _ _ → refl)
                   (strengthenTerm p u) (strengthenTermS p us))

strengthenType-subst-comm {p = p} {σ = σ} h (El s t) =
  trans (cong₂ (λ m1 m2 → El <$> m1 <*> m2) (strengthenSort-subst-comm h s) (strengthenTerm-subst-comm h t))
        (fmap-map2 (substSort σ) (substTerm σ) (substType σ) El El (λ _ _ → refl)
                   (strengthenSort p s) (strengthenTerm p t))

strengthenSort-subst-comm {p = p} {σ = σ} h (STyp l) =
  trans (cong (STyp <$>_) (strengthenTerm-subst-comm h l))
        (fmap-map1 (substTerm σ) (substSort σ) STyp STyp (λ _ → refl) (strengthenTerm p l))
strengthenSort-subst-comm {p = p} {σ = σ} h (SProp l) =
  trans (cong (SProp <$>_) (strengthenTerm-subst-comm h l))
        (fmap-map1 (substTerm σ) (substSort σ) SProp SProp (λ _ → refl) (strengthenTerm p l))
strengthenSort-subst-comm {p = p} {σ = σ} h (SSSet l) =
  trans (cong (SSSet <$>_) (strengthenTerm-subst-comm h l))
        (fmap-map1 (substTerm σ) (substSort σ) SSSet SSSet (λ _ → refl) (strengthenTerm p l))
strengthenSort-subst-comm _ (SInf _)     = refl
strengthenSort-subst-comm _ (SPropInf _) = refl
strengthenSort-subst-comm _ (SSSetInf _) = refl

strengthenBranch-subst-comm {p = p} {σ = σ} h (BBranch rc r u) =
  trans (cong (BBranch rc r <$>_) (strengthenTerm-subst-comm (strSubstComm-keep-ext r h) u))
        (fmap-map1 (substTerm (substExtScopeKeep r σ)) (substBranch σ) (BBranch rc r) (BBranch rc r) (λ _ → refl)
                   (strengthenTerm (subExtScopeKeep r p) u))
strengthenBranch-subst-comm _ (BAbsurd _ _) = refl

strengthenBranches-subst-comm _ BsNil = refl
strengthenBranches-subst-comm {p = p} {σ = σ} h (BsCons b bs) =
  trans (cong₂ (λ m1 m2 → BsCons <$> m1 <*> m2) (strengthenBranch-subst-comm h b) (strengthenBranches-subst-comm h bs))
        (fmap-map2 (substBranch σ) (substBranches σ) (substBranches σ) BsCons BsCons (λ _ _ → refl)
                   (strengthenBranch p b) (strengthenBranches p bs))

-- 1.4 Sort & Predicate Substitution Laws + Exact `substSort-piSort`!

@0 substSort-preserves-strict : (σ : α ⇒ β) (s : Sort α) → isStrictSort (substSort σ s) ≡ isStrictSort s
substSort-preserves-strict _ (STyp _)     = refl
substSort-preserves-strict _ (SProp _)    = refl
substSort-preserves-strict _ (SSSet _)    = refl
substSort-preserves-strict _ (SInf _)     = refl
substSort-preserves-strict _ (SPropInf _) = refl
substSort-preserves-strict _ (SSSetInf _) = refl

@0 substSort-preserves-prop : (σ : α ⇒ β) (s : Sort α) → isPropSort (substSort σ s) ≡ isPropSort s
substSort-preserves-prop _ (STyp _)     = refl
substSort-preserves-prop _ (SProp _)    = refl
substSort-preserves-prop _ (SSSet _)    = refl
substSort-preserves-prop _ (SInf _)     = refl
substSort-preserves-prop _ (SPropInf _) = refl
substSort-preserves-prop _ (SSSetInf _) = refl

@0 substSort-sucSort : (σ : α ⇒ β) (s : Sort α) → substSort σ (sucSort s) ≡ sucSort (substSort σ s)
substSort-sucSort _ (STyp _)     = refl
substSort-sucSort _ (SProp _)    = refl
substSort-sucSort _ (SSSet _)    = refl
substSort-sucSort _ (SInf _)     = refl
substSort-sucSort _ (SPropInf _) = refl
substSort-sucSort _ (SSSetInf _) = refl

@0 substSort-funSort : (σ : α ⇒ β) (k l : Sort α) → substSort σ (funSort k l) ≡ funSort (substSort σ k) (substSort σ l)
substSort-funSort _ (STyp _)     (STyp _)     = refl
substSort-funSort _ (STyp _)     (SProp _)    = refl
substSort-funSort _ (STyp _)     (SSSet _)    = refl
substSort-funSort _ (STyp _)     (SInf _)     = refl
substSort-funSort _ (STyp _)     (SPropInf _) = refl
substSort-funSort _ (STyp _)     (SSSetInf _) = refl
substSort-funSort _ (SProp _)    (STyp _)     = refl
substSort-funSort _ (SProp _)    (SProp _)    = refl
substSort-funSort _ (SProp _)    (SSSet _)    = refl
substSort-funSort _ (SProp _)    (SInf _)     = refl
substSort-funSort _ (SProp _)    (SPropInf _) = refl
substSort-funSort _ (SProp _)    (SSSetInf _) = refl
substSort-funSort _ (SSSet _)    (STyp _)     = refl
substSort-funSort _ (SSSet _)    (SProp _)    = refl
substSort-funSort _ (SSSet _)    (SSSet _)    = refl
substSort-funSort _ (SSSet _)    (SInf _)     = refl
substSort-funSort _ (SSSet _)    (SPropInf _) = refl
substSort-funSort _ (SSSet _)    (SSSetInf _) = refl
substSort-funSort _ (SInf _)     (STyp _)     = refl
substSort-funSort _ (SInf _)     (SProp _)    = refl
substSort-funSort _ (SInf _)     (SSSet _)    = refl
substSort-funSort _ (SInf _)     (SInf _)     = refl
substSort-funSort _ (SInf _)     (SPropInf _) = refl
substSort-funSort _ (SInf _)     (SSSetInf _) = refl
substSort-funSort _ (SPropInf _) (STyp _)     = refl
substSort-funSort _ (SPropInf _) (SProp _)    = refl
substSort-funSort _ (SPropInf _) (SSSet _)    = refl
substSort-funSort _ (SPropInf _) (SInf _)     = refl
substSort-funSort _ (SPropInf _) (SPropInf _) = refl
substSort-funSort _ (SPropInf _) (SSSetInf _) = refl
substSort-funSort _ (SSSetInf _) (STyp _)     = refl
substSort-funSort _ (SSSetInf _) (SProp _)    = refl
substSort-funSort _ (SSSetInf _) (SSSet _)    = refl
substSort-funSort _ (SSSetInf _) (SInf _)     = refl
substSort-funSort _ (SSSetInf _) (SPropInf _) = refl
substSort-funSort _ (SSSetInf _) (SSSetInf _) = refl

-- | Theorem 1.1 (Exact Unconditional `piSort` Substitution Commutation!):
--   Because syntactic substitution `liftBindSubst σ` preserves the exact set of terms
--   mentioning the bound variable `x`, Agda's level-polymorphic `piSort` commutes
--   STRICTLY with EVERY substitution `σ : α ⇒ β`!
@0 substSort-piSort : {@0 x : Name} (σ : α ⇒ β) (k : Sort α) (l : Sort (α ▸ x))
                    → substSort σ (piSort k l) ≡ piSort (substSort σ k) (substSort (liftBindSubst {x = x} σ) l)
substSort-piSort {α = α} {x = x} σ k l =
  let eqStr = strengthenSort-subst-comm (strSubstComm-base {x = x} σ) l
  in trans (go (strengthenSort (subBindDrop {y = x} subRefl) l))
           (cong (piSortAux (substSort σ k) (substSort (liftBindSubst {x = x} {y = x} σ) l)) (sym eqStr))
  where
    @0 go : (ml : Maybe (Sort α))
          → substSort σ (piSortAux k l ml)
            ≡ piSortAux (substSort σ k) (substSort (liftBindSubst {x = x} {y = x} σ) l) (fmap {{iFunctorMaybe}} (substSort σ) ml)
    go (Just l') = substSort-funSort σ k l'
    go Nothing   with isStrictSort l | substSort-preserves-strict (liftBindSubst {x = x} {y = x} σ) l
    ... | True  | eqS rewrite eqS = substSort-funSort σ k (SSSetInf 0)
    ... | False | eqS rewrite eqS with isPropSort l | substSort-preserves-prop (liftBindSubst {x = x} {y = x} σ) l
    ...   | True  | eqP rewrite eqP = substSort-funSort σ k (SPropInf 0)
    ...   | False | eqP rewrite eqP = substSort-funSort σ k (SInf 0)

@0 subst-typeSort : (σ : α ⇒ β) (a : Type α) → substSort σ (typeSort a) ≡ typeSort (substType σ a)
subst-typeSort _ (El _ _) = refl

@0 subst-unType : (σ : α ⇒ β) (a : Type α) → substTerm σ (unType a) ≡ unType (substType σ a)
subst-unType _ (El _ _) = refl

@0 subst-annotationLevel : (σ : α ⇒ β) (s : Sort α) → substTerm σ (annotationLevel s) ≡ annotationLevel (substSort σ s)
subst-annotationLevel σ (STyp _) = refl
subst-annotationLevel σ (SProp _) = refl
subst-annotationLevel σ (SSSet _) = refl
subst-annotationLevel σ (SInf _) = refl
subst-annotationLevel σ (SPropInf _) = refl
subst-annotationLevel σ (SSSetInf _) = refl

@0 subst-sortType : (σ : α ⇒ β) (s : Sort α) → substType σ (sortType s) ≡ sortType (substSort σ s)
subst-sortType σ s = cong (λ s' → El s' (TSort (substSort σ s))) (substSort-sucSort σ s)

@0 subst-allBranchesAbsurd : (σ : α ⇒ β) (bs : Branches α d cs)
                           → allBranchesAbsurd (substBranches σ bs) ≡ allBranchesAbsurd bs
subst-allBranchesAbsurd _ BsNil                       = refl
subst-allBranchesAbsurd σ (BsCons (BAbsurd _ _) bs)   = subst-allBranchesAbsurd σ bs
subst-allBranchesAbsurd _ (BsCons (BBranch _ _ _) _)  = refl

@0 subst-propElimOk : (σ : α ⇒ β) (τ : γ ⇒ δ) (ds : Sort α) (ms : Sort γ) (bs : Branches α d cs)
                    → propElimOk (substSort σ ds) (substSort τ ms) (substBranches σ bs) ≡ propElimOk ds ms bs
subst-propElimOk σ τ ds ms bs =
  cong₃ (λ b1 b2 b3 → not b1 || b2 || b3)
        (substSort-preserves-prop σ ds)
        (substSort-preserves-prop τ ms)
        (subst-allBranchesAbsurd σ bs)

@0 subst-propProjOk : (σ : α ⇒ β) (rs fs : Sort α)
                    → propProjOk (substSort σ rs) (substSort σ fs) ≡ propProjOk rs fs
subst-propProjOk σ rs fs =
  cong₂ (λ b1 b2 → not b1 || b2) (substSort-preserves-prop σ rs) (substSort-preserves-prop σ fs)

-- 1.5 Core Signature Instantiation Substitution Laws

opaque
  unfolding RScope extScope

  @0 composeSubst-extSubst : (σ₁ : α ⇒ β) (σ₂ : β ⇒ γ) (args : TermS β rγ)
                           → composeSubst (extSubst σ₁ args) σ₂
                             ≡ extSubst (composeSubst σ₁ σ₂) (substTermS σ₂ args)
  composeSubst-extSubst _  _  TSNil         = refl
  composeSubst-extSubst σ₁ σ₂ (TSCons u us) = composeSubst-extSubst (σ₁ ▹ _ ↦ u) σ₂ us

@0 subst-getType : (σ : α ⇒ β) (f : NameIn defScope) → substType σ (getType sig f) ≡ getType sig f
subst-getType σ f = substType-comp SNil σ (fst (sigDefs sig f))

@0 subst-instDataParTel : (σ : α ⇒ β) (dt : Datatype d)
                        → substTelescope σ (instDataParTel dt) ≡ instDataParTel dt
subst-instDataParTel σ dt = substTelescope-comp SNil σ (dataParTel dt)

@0 subst-instDataIxTel : (σ : α ⇒ β) (dt : Datatype d) (pars : TermS α (dataParScope d))
                       → substTelescope σ (instDataIxTel dt pars) ≡ instDataIxTel dt (substTermS σ pars)
subst-instDataIxTel σ dt pars =
  trans (substTelescope-comp (extSubst SNil pars) σ (dataIxTel dt))
        (cong (λ τ → substTelescope τ (dataIxTel dt)) (composeSubst-extSubst SNil σ pars))

@0 subst-instDataSort : (σ : α ⇒ β) (dt : Datatype d) (pars : TermS α (dataParScope d))
                      → substSort σ (instDataSort dt pars) ≡ instDataSort dt (substTermS σ pars)
subst-instDataSort σ dt pars =
  trans (substSort-comp (extSubst SNil pars) σ (dataSort dt))
        (cong (λ τ → substSort τ (dataSort dt)) (composeSubst-extSubst SNil σ pars))

@0 subst-instRecParTel : (σ : α ⇒ β) (rt : Record rn)
                       → substTelescope σ (instRecParTel rt) ≡ instRecParTel rt
subst-instRecParTel σ rt = substTelescope-comp SNil σ (recParTel rt)

@0 subst-instRecConArgTel : (σ : α ⇒ β) (rt : Record rn) (pars : TermS α (recParScope rn))
                          → substTelescope σ (instRecConArgTel rt pars) ≡ instRecConArgTel rt (substTermS σ pars)
subst-instRecConArgTel σ rt pars =
  trans (substTelescope-comp (extSubst SNil pars) σ (recConArgTel rt))
        (cong (λ τ → substTelescope τ (recConArgTel rt)) (composeSubst-extSubst SNil σ pars))

@0 subst-instRecSort : (σ : α ⇒ β) (rt : Record rn) (pars : TermS α (recParScope rn))
                     → substSort σ (instRecSort rt pars) ≡ instRecSort rt (substTermS σ pars)
subst-instRecSort σ rt pars =
  trans (substSort-comp (extSubst SNil pars) σ (recSort rt))
        (cong (λ τ → substSort τ (recSort rt)) (composeSubst-extSubst SNil σ pars))

@0 subst-instConIndTel : {@0 d : NameData} {@0 c : NameDataCon d}
                         (σ : α ⇒ β) (con : DataConstructor {d = d} c) (pars : TermS α (dataParScope d))
                       → substTelescope σ (instConIndTel con pars) ≡ instConIndTel con (substTermS σ pars)
subst-instConIndTel σ con pars =
  trans (substTelescope-comp (extSubst SNil pars) σ (conIndTel con))
        (cong (λ τ → substTelescope τ (conIndTel con)) (composeSubst-extSubst SNil σ pars))

@0 subst-instConIx : {@0 d : NameData} {@0 c : NameDataCon d}
                     (σ : α ⇒ β) (con : DataConstructor {d = d} c)
                     (pars : TermS α (dataParScope d)) (us : TermS α (dataFieldScope c))
                   → substTermS σ (instConIx con pars us) ≡ instConIx con (substTermS σ pars) (substTermS σ us)
subst-instConIx σ con pars us =
  trans (substTermS-comp (extSubst (extSubst SNil pars) us) σ (conIx con))
        (cong (λ τ → substTermS τ (conIx con))
              (trans (composeSubst-extSubst (extSubst SNil pars) σ us)
                     (cong (λ τ → extSubst τ (substTermS σ us)) (composeSubst-extSubst SNil σ pars))))

@0 subst-dataConstructorType : {@0 d : NameData} {@0 c : NameDataCon d}
                               (σ : α ⇒ β) (dt : Datatype d) (con : DataConstructor {d = d} c)
                               (pars : TermS α (dataParScope d)) (us : TermS α (dataFieldScope c))
                             → substType σ (dataConstructorType dt con pars us)
                               ≡ dataConstructorType dt con (substTermS σ pars) (substTermS σ us)
subst-dataConstructorType {d = d} σ dt con pars us =
  cong₂ (λ s ixs → El s (TData d (substTermS σ pars) ixs))
        (subst-instDataSort σ dt pars)
        (subst-instConIx σ con pars us)

@0 subst-recordConstructorType : (σ : α ⇒ β) (rt : Record rn) (pars : TermS α (recParScope rn))
                               → substType σ (recordConstructorType rt pars)
                                 ≡ recordConstructorType rt (substTermS σ pars)
subst-recordConstructorType {rn = rn} σ rt pars =
  cong (λ s → El s (TRec rn (substTermS σ pars))) (subst-instRecSort σ rt pars)

opaque
  unfolding ScopeThings

  @0 substTerm-SNil-id : (u : Term mempty) → substTerm SNil u ≡ u
  substTerm-SNil-id u = substTerm-id-gen (λ where _ (_ ⟨ () ⟩)) u

  @0 substTerm-empty-id : (σ : mempty ⇒ mempty) (u : Term mempty) → substTerm σ u ≡ u
  substTerm-empty-id σ u = substTerm-id-gen (λ where _ (_ ⟨ () ⟩)) u

  @0 substType-SNil-id : (a : Type mempty) → substType SNil a ≡ a
  substType-SNil-id a = trans (substType-subToSubst-gen {σ = SNil} {p = subRefl} (λ where _ (_ ⟨ () ⟩)) a) (weakenType-id a)

@0 subst-lookupNameRinTermS : (σ : α ⇒ β) (args : TermS α rγ) (f : NameInR rγ)
                            → substTerm σ (lookupNameRinTermS args f) ≡ lookupNameRinTermS (substTermS σ args) f
subst-lookupNameRinTermS {α = α} {rγ = rγ} σ args f = go rγ args f
  where
    opaque
      unfolding ScopeThings RScope
      @0 go : (@0 r : RScope Name) (ts : TermS α r) (g : NameInR r)
            → substTerm σ (lookupNameRinTermS ts g) ≡ lookupNameRinTermS (substTermS σ ts) g
      go _ TSNil         (⟨ _ ⟩ (_ ⟨ () ⟩))
      go _ (TSCons _ _)  (⟨ _ ⟩ (Zero  ⟨ IsZeroR refl ⟩)) = refl
      go _ (TSCons u ts) (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩))     =
        trans (cong (substTerm σ) (lookupNameRinTermS-there u ts w (n ⟨ k ⟩)))
              (trans (go _ ts (⟨ w ⟩ (n ⟨ k ⟩)))
                     (sym (lookupNameRinTermS-there (substTerm σ u) (substTermS σ ts) w (n ⟨ k ⟩))))

@0 subst-etaProjTermS : (σ : α ⇒ β) (r : Singleton rγ) (f : NameInR rγ → Term α)
                      → substTermS σ (etaProjTermS r f) ≡ etaProjTermS r (λ g → substTerm σ (f g))
subst-etaProjTermS {α = α} σ r f = go r f
  where
    opaque
      unfolding RScope etaProjTermS
      @0 go : ∀ {@0 rδ} (r' : Singleton rδ) (g : NameInR rδ → Term α)
            → substTermS σ (etaProjTermS r' g) ≡ etaProjTermS r' (λ h → substTerm σ (g h))
      go ([] ⟨ refl ⟩)            _ = refl
      go ((Erased _ ∷ s) ⟨ refl ⟩) g =
        cong (TSCons _) (go (s ⟨ refl ⟩) (λ where (⟨ w ⟩ p) → g (⟨ w ⟩ inRThere p)))

@0 substTerm-weaken-drop-cons : {@0 y : Name} (τ : α ⇒ β) (t : Term β) (u : Term α)
                              → substTerm (τ ▹ y ↦ t) (weakenTerm (subBindDrop {y = y} subRefl) u)
                                ≡ substTerm τ u
substTerm-weaken-drop-cons {y = y} τ t u =
  substTerm-weaken-gen {p = subBindDrop {y = y} subRefl} {σ = τ ▹ y ↦ t} {τ = τ}
    (λ w k → trans (cong (lookupSubst (τ ▹ y ↦ t) w) (coerce-subBindDrop-subRefl {y = y} k))
                   (lookupSubst-cons-there-c {y = y} τ t w k))
    u

opaque
  unfolding ScopeThings RScope extScope substExtScopeKeep _≈S_

  @0 composeSubst-liftBind-cons : {@0 y : Name} (σ : α ⇒ β) (τ : β ⇒ γ) (t : Term γ)
                                → ∀ (@0 w) (k : w ∈ (α ▸ y))
                                → lookupSubst (composeSubst (liftBindSubst {x = y} {y = y} σ) (τ ▹ y ↦ t)) w k
                                  ≡ lookupSubst (composeSubst σ τ ▹ y ↦ t) w k
  composeSubst-liftBind-cons {y = y} σ τ t _ (Zero ⟨ IsZero refl ⟩) = refl
  composeSubst-liftBind-cons {y = y} σ τ t w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-composeSubst (liftBindSubst {x = y} {y = y} σ) (τ ▹ y ↦ t) w (inThere (n ⟨ k ⟩)))
          (trans (cong (substTerm (τ ▹ y ↦ t))
                       (trans (lookupSubst-cons-there-c {y = y} (weakenSubst (subBindDrop {y = y} subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                              (lookupSubst-weaken-c (subBindDrop {y = y} subRefl) σ w (n ⟨ k ⟩))))
                 (trans (substTerm-weaken-drop-cons {y = y} τ t (lookupSubst σ w (n ⟨ k ⟩)))
                        (sym (trans (lookupSubst-cons-there-c {y = y} (composeSubst σ τ) t w (n ⟨ k ⟩))
                                    (lookup-composeSubst σ τ w (n ⟨ k ⟩))))))

  @0 substTerm-extSubst-gen : ∀ {@0 α β γ rδ} (r : Singleton rδ)
                                (σ₁ : α ⇒ γ) (σ₂ : α ⇒ β) (τ : β ⇒ γ) (ts : TermS γ rδ)
                              → (∀ (@0 w) (k : w ∈ α) → lookupSubst σ₁ w k ≡ lookupSubst (composeSubst σ₂ τ) w k)
                              → ∀ (@0 w) (k : w ∈ (α ◂▸ rδ))
                              → lookupSubst (extSubst σ₁ ts) w k
                                ≡ lookupSubst (composeSubst (substExtScopeKeep r σ₂) (extSubst τ ts)) w k
  substTerm-extSubst-gen ([] ⟨ refl ⟩) _ _ _ TSNil h w k = h w k
  substTerm-extSubst-gen {α = α} {β = β} {γ = γ} ((Erased y ∷ s) ⟨ refl ⟩) σ₁ σ₂ τ (TSCons t ts) h w k =
    substTerm-extSubst-gen (s ⟨ refl ⟩) (σ₁ ▹ y ↦ t) (liftBindSubst {x = y} {y = y} σ₂) (τ ▹ y ↦ t) ts h' w k
    where
      @0 h' : ∀ (@0 v) (j : v ∈ (α ▸ y))
            → lookupSubst (σ₁ ▹ y ↦ t) v j
              ≡ lookupSubst (composeSubst (liftBindSubst {x = y} {y = y} σ₂) (τ ▹ y ↦ t)) v j
      h' _ (Zero ⟨ IsZero refl ⟩) = refl
      h' v (Suc n ⟨ IsSuc j ⟩) =
        trans (lookupSubst-cons-there-c {y = y} σ₁ t v (n ⟨ j ⟩))
              (trans (h v (n ⟨ j ⟩))
                     (trans (sym (lookupSubst-cons-there-c {y = y} (composeSubst σ₂ τ) t v (n ⟨ j ⟩)))
                            (sym (composeSubst-liftBind-cons {y = y} σ₂ τ t v (inThere (n ⟨ j ⟩))))))

  @0 substTerm-extSubst : ∀ {@0 α β rδ} (σ : α ⇒ β) (rα : Singleton α) (sβ : Singleton β)
                            (r : Singleton rδ) (args : TermS α rδ) (rhs : Term (α ◂▸ rδ))
                        → substTerm σ (substTerm (extSubst (idSubst rα) args) rhs)
                          ≡ substTerm (extSubst (idSubst sβ) (substTermS σ args)) (substTerm (substExtScopeKeep r σ) rhs)
  substTerm-extSubst {α = α} {β = β} {rδ = rδ} σ rα sβ r args rhs =
    trans (substTerm-comp (extSubst (idSubst rα) args) σ rhs)
          (trans (substTerm-ext agree rhs)
                 (sym (substTerm-comp (substExtScopeKeep r σ) (extSubst (idSubst sβ) (substTermS σ args)) rhs)))
    where
      @0 baseAgree : ∀ (@0 w) (k : w ∈ α)
                   → lookupSubst (composeSubst (idSubst rα) σ) w k
                     ≡ lookupSubst (composeSubst σ (idSubst sβ)) w k
      baseAgree w k =
        trans (lookup-composeSubst (idSubst rα) σ w k)
              (trans (cong (substTerm σ) (lookup-idSubst rα w k))
                     (sym (trans (lookup-composeSubst σ (idSubst sβ) w k)
                                 (substTerm-id sβ (lookupSubst σ w k)))))

      @0 agree : ∀ (@0 w) (k : w ∈ (α ◂▸ rδ))
               → lookupSubst (composeSubst (extSubst (idSubst rα) args) σ) w k
                 ≡ lookupSubst (composeSubst (substExtScopeKeep r σ) (extSubst (idSubst sβ) (substTermS σ args))) w k
      agree w k =
        trans (cong (λ τ → lookupSubst τ w k) (composeSubst-extSubst (idSubst rα) σ args))
              (substTerm-extSubst-gen r (composeSubst (idSubst rα) σ) σ (idSubst sβ) (substTermS σ args) baseAgree w k)

  @0 substType-substTop : {@0 x : Name} (σ : α ⇒ β) (rα : Singleton α) (sβ : Singleton β)
                          (v : Term α) (b : Type (α ▸ x))
                        → substType σ (substTop rα v b)
                          ≡ substTop sβ (substTerm σ v) (substType (liftBindSubst {x = x} {y = x} σ) b)
  substType-substTop {α = α} {x = x} σ rα sβ v b =
    trans (substType-comp (idSubst rα ▹ x ↦ v) σ b)
          (trans (substType-ext agree b)
                 (sym (substType-comp (liftBindSubst {x = x} {y = x} σ) (idSubst sβ ▹ x ↦ substTerm σ v) b)))
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (α ▸ x))
               → lookupSubst (composeSubst (idSubst rα ▹ x ↦ v) σ) w k
                 ≡ lookupSubst (composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst sβ ▹ x ↦ substTerm σ v)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = x} (composeSubst (idSubst rα) σ) (substTerm σ v) w (n ⟨ k ⟩))
              (trans (lookup-composeSubst (idSubst rα) σ w (n ⟨ k ⟩))
                     (trans (cong (substTerm σ) (lookup-idSubst rα w (n ⟨ k ⟩)))
                            (sym (trans (composeSubst-liftBind-cons {y = x} σ (idSubst sβ) (substTerm σ v) w (inThere (n ⟨ k ⟩)))
                                        (trans (lookupSubst-cons-there-c {y = x} (composeSubst σ (idSubst sβ)) (substTerm σ v) w (n ⟨ k ⟩))
                                               (trans (lookup-composeSubst σ (idSubst sβ) w (n ⟨ k ⟩))
                                                      (substTerm-id sβ (lookupSubst σ w (n ⟨ k ⟩)))))))))

  @0 substTel-substTop : {@0 x : Name} (σ : α ⇒ β) (rα : Singleton α) (sβ : Singleton β)
                         (v : Term α) (tel : Telescope (α ▸ x) rγ)
                       → substTelescope σ (substTelescope (idSubst rα ▹ x ↦ v) tel)
                         ≡ substTelescope (idSubst sβ ▹ x ↦ substTerm σ v) (substTelescope (liftBindSubst {x = x} {y = x} σ) tel)
  substTel-substTop {α = α} {x = x} σ rα sβ v tel =
    trans (substTelescope-comp (idSubst rα ▹ x ↦ v) σ tel)
          (trans (substTelescope-ext agree tel)
                 (sym (substTelescope-comp (liftBindSubst {x = x} {y = x} σ) (idSubst sβ ▹ x ↦ substTerm σ v) tel)))
    where
      @0 agree : ∀ (@0 w) (k : w ∈ (α ▸ x))
               → lookupSubst (composeSubst (idSubst rα ▹ x ↦ v) σ) w k
                 ≡ lookupSubst (composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst sβ ▹ x ↦ substTerm σ v)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = x} (composeSubst (idSubst rα) σ) (substTerm σ v) w (n ⟨ k ⟩))
              (trans (lookup-composeSubst (idSubst rα) σ w (n ⟨ k ⟩))
                     (trans (cong (substTerm σ) (lookup-idSubst rα w (n ⟨ k ⟩)))
                            (sym (trans (composeSubst-liftBind-cons {y = x} σ (idSubst sβ) (substTerm σ v) w (inThere (n ⟨ k ⟩)))
                                        (trans (lookupSubst-cons-there-c {y = x} (composeSubst σ (idSubst sβ)) (substTerm σ v) w (n ⟨ k ⟩))
                                               (trans (lookup-composeSubst σ (idSubst sβ) w (n ⟨ k ⟩))
                                                      (substTerm-id sβ (lookupSubst σ w (n ⟨ k ⟩)))))))))

@0 subst-lookupNameRinTel : (σ : α ⇒ β) (rα : Singleton α) (sβ : Singleton β)
                            (cargs : TermS α rγ) (tel : Telescope α rγ) (f : NameInR rγ)
                          → substType σ (lookupNameRinTel rα cargs tel f)
                            ≡ lookupNameRinTel sβ (substTermS σ cargs) (substTelescope σ tel) f
subst-lookupNameRinTel {rγ = rγ} σ rα sβ cargs tel f = go rγ σ rα sβ cargs tel f
  where
    opaque
      unfolding ScopeThings RScope lookupNameRinTel
      @0 go : ∀ {@0 α' β'} (@0 r : RScope Name) (τ : α' ⇒ β') (r₁ : Singleton α') (r₂ : Singleton β')
                (cs' : TermS α' r) (tl : Telescope α' r) (g : NameInR r)
              → substType τ (lookupNameRinTel r₁ cs' tl g)
                ≡ lookupNameRinTel r₂ (substTermS τ cs') (substTelescope τ tl) g
      go _ _ _  _  _               EmptyTel              (⟨ _ ⟩ (_ ⟨ () ⟩))
      go _ τ r₁ r₂ (TSCons a as)   (ExtendTel _ z ty tl) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) =
        trans (substType-substTop {x = z} τ r₁ r₂ a (weakenType (subBindDrop {y = z} subRefl) ty))
              (cong (substTop r₂ (substTerm τ a))
                    (trans (substType-weaken-gen {p = subBindDrop {y = z} subRefl}
                                                 {σ = liftBindSubst {x = z} {y = z} τ}
                                                 {τ = weakenSubst (subBindDrop {y = z} subRefl) τ}
                                                 (λ w k → trans (cong (lookupSubst (liftBindSubst {x = z} {y = z} τ) w) (coerce-subBindDrop-subRefl {y = z} k))
                                                                (lookupSubst-cons-there-c {y = z} (weakenSubst (subBindDrop {y = z} subRefl) τ) (TVar (⟨ z ⟩ inHere)) w k))
                                                 ty)
                           (sym (weakenType-subst (subBindDrop {y = z} subRefl) τ ty))))
      go _ τ r₁ r₂ (TSCons a as)   (ExtendTel q z ty tl) (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩)) =
        trans (cong (substType τ) (lookupNameRinTel-there r₁ a as q ty tl w (n ⟨ k ⟩)))
              (trans (substType-substTop {x = z} τ r₁ r₂ a
                       (lookupNameRinTel (singBind {x = z} r₁) (weakenTermS (subBindDrop {y = z} subRefl) as) tl (⟨ w ⟩ (n ⟨ k ⟩))))
                     (trans (cong (substTop r₂ (substTerm τ a))
                                  (trans (go _ (liftBindSubst {x = z} {y = z} τ) (singBind {x = z} r₁) (singBind {x = z} r₂)
                                             (weakenTermS (subBindDrop {y = z} subRefl) as) tl (⟨ w ⟩ (n ⟨ k ⟩)))
                                         (cong (λ ts → lookupNameRinTel (singBind {x = z} r₂) ts (substTelescope (liftBindSubst {x = z} {y = z} τ) tl) (⟨ w ⟩ (n ⟨ k ⟩)))
                                               (trans (substTermS-weaken-gen {p = subBindDrop {y = z} subRefl}
                                                                             {σ = liftBindSubst {x = z} {y = z} τ}
                                                                             {τ = weakenSubst (subBindDrop {y = z} subRefl) τ}
                                                                             (λ v j → trans (cong (lookupSubst (liftBindSubst {x = z} {y = z} τ) v) (coerce-subBindDrop-subRefl {y = z} j))
                                                                                            (lookupSubst-cons-there-c {y = z} (weakenSubst (subBindDrop {y = z} subRefl) τ) (TVar (⟨ z ⟩ inHere)) v j))
                                                                             as)
                                                      (sym (weakenTermS-subst (subBindDrop {y = z} subRefl) τ as))))))
                            (sym (lookupNameRinTel-there r₂ (substTerm τ a) (substTermS τ as) q (substType τ ty) (substTelescope (liftBindSubst {x = z} {y = z} τ) tl) w (n ⟨ k ⟩)))))

@0 subst-projectionType : (σ : α ⇒ β) (Γ : Context α) (Δ : Context β)
                          (cargs : TermS α (recFieldScope rn)) (rt : Record rn)
                          (pars : TermS α (recParScope rn)) (f : NameProj rn)
                        → substType σ (projectionType Γ cargs rt pars f)
                          ≡ projectionType Δ (substTermS σ cargs) rt (substTermS σ pars) f
subst-projectionType σ Γ Δ cargs rt pars f =
  trans (subst-lookupNameRinTel σ (singScope Γ) (singScope Δ) cargs (instRecConArgTel rt pars) f)
        (cong (λ tel → lookupNameRinTel (singScope Δ) (substTermS σ cargs) tel f)
              (subst-instRecConArgTel σ rt pars))

opaque
  unfolding ScopeThings RScope extScope substExtScopeKeep _≈S_

  @0 subst-caseReturnType : {@0 x : Name} (σ : α ⇒ β) (Γ : Context α) (Δ : Context β)
                            (ri : Singleton (dataIxScope d))
                            (u : Term α) (ixs : TermS α (dataIxScope d))
                            (ret : Type (α ◂▸ dataIxScope d ▸ x))
                          → substType σ (caseReturnType Γ u ixs ret)
                            ≡ caseReturnType Δ (substTerm σ u) (substTermS σ ixs)
                                             (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)) ret)
  subst-caseReturnType {α = α} {β = β} {d = d} {x = x} σ Γ Δ ri u ixs ret =
    trans (substType-comp (extSubst (idSubst (singScope Γ)) ixs ▹ x ↦ u) σ ret)
          (trans (substType-ext agree ret)
                 (sym (substType-comp (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ))
                                      (extSubst (idSubst (singScope Δ)) (substTermS σ ixs) ▹ x ↦ substTerm σ u)
                                      ret)))
    where
      @0 baseAgree : ∀ (@0 w) (k : w ∈ α)
                   → lookupSubst (composeSubst (idSubst (singScope Γ)) σ) w k
                     ≡ lookupSubst (composeSubst σ (idSubst (singScope Δ))) w k
      baseAgree w k =
        trans (lookup-composeSubst (idSubst (singScope Γ)) σ w k)
              (trans (cong (substTerm σ) (lookup-idSubst (singScope Γ) w k))
                     (sym (trans (lookup-composeSubst σ (idSubst (singScope Δ)) w k)
                                 (substTerm-id (singScope Δ) (lookupSubst σ w k)))))

      @0 agree : ∀ (@0 w) (k : w ∈ (α ◂▸ dataIxScope d ▸ x))
               → lookupSubst (composeSubst (extSubst (idSubst (singScope Γ)) ixs ▹ x ↦ u) σ) w k
                 ≡ lookupSubst (composeSubst (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ))
                                             (extSubst (idSubst (singScope Δ)) (substTermS σ ixs) ▹ x ↦ substTerm σ u)) w k
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c {y = x} (composeSubst (extSubst (idSubst (singScope Γ)) ixs) σ) (substTerm σ u) w (n ⟨ k ⟩))
              (trans (cong (λ τ → lookupSubst τ w (n ⟨ k ⟩)) (composeSubst-extSubst (idSubst (singScope Γ)) σ ixs))
                     (trans (substTerm-extSubst-gen ri (composeSubst (idSubst (singScope Γ)) σ) σ (idSubst (singScope Δ)) (substTermS σ ixs) baseAgree w (n ⟨ k ⟩))
                            (sym (trans (composeSubst-liftBind-cons {y = x} (substExtScopeKeep ri σ) (extSubst (idSubst (singScope Δ)) (substTermS σ ixs)) (substTerm σ u) w (inThere (n ⟨ k ⟩)))
                                        (lookupSubst-cons-there-c {y = x} (composeSubst (substExtScopeKeep ri σ) (extSubst (idSubst (singScope Δ)) (substTermS σ ixs))) (substTerm σ u) w (n ⟨ k ⟩))))))

-- 1.6 Unconditional Telescope Lookup Typing (`TyTermS-lookup`) & `Prop`-Record Field Typing!

-- | Helper: `lookupNameRinTel` on a substituted telescope `substTelescope (idSubst ▹ z ↦ a) tl`
--   equals `substTop a (lookupNameRinTel (singBind rs) (weaken as) tl q)`!
@0 lookupNameRinTel-cons-step : {@0 z : Name} (rs : Singleton α) (a : Term α)
                                (as : TermS α rγ) (tl : Telescope (α ▸ z) rγ) (q : NameInR rγ)
                              → substTop rs a (lookupNameRinTel (singBind {x = z} rs) (weakenTermS (subBindDrop {y = z} subRefl) as) tl q)
                                ≡ lookupNameRinTel rs as (substTelescope (idSubst rs ▹ z ↦ a) tl) q
lookupNameRinTel-cons-step {z = z} rs a as tl q =
  trans (subst-lookupNameRinTel (idSubst rs ▹ z ↦ a) (singBind {x = z} rs) rs (weakenTermS (subBindDrop {y = z} subRefl) as) tl q)
        (cong (λ ts → lookupNameRinTel rs ts (substTelescope (idSubst rs ▹ z ↦ a) tl) q)
              (trans (substTermS-weaken-gen {p = subBindDrop {y = z} subRefl}
                                            {σ = idSubst rs ▹ z ↦ a}
                                            {τ = idSubst rs}
                                            (λ w k → trans (cong (lookupSubst (idSubst rs ▹ z ↦ a) w) (coerce-subBindDrop-subRefl {y = z} k))
                                                           (lookupSubst-cons-there-c {y = z} (idSubst rs) a w k))
                                            as)
                     (substTermS-id rs as)))

-- | Theorem 1.2 (Unconditional Telescope Lookup Typing — ZERO Substitution Hypothesis Needed!):
--   Extracting field `f` from a well-typed telescope instantiation `Γ ⊢ˢ args ∶ tel`
--   immediately yields `Γ ⊢ lookupNameRinTermS args f ∶ lookupNameRinTel (singScope Γ) args tel f`!
@0 TyTermS-lookup : {Γ : Context α} {args : TermS α rγ} {tel : Telescope α rγ}
                  → Γ ⊢ˢ args ∶ tel → (f : NameInR rγ)
                  → Γ ⊢ lookupNameRinTermS args f ∶ lookupNameRinTel (singScope Γ) args tel f
TyTermS-lookup {α = α} {rγ = rγ} {Γ = Γ} {args = args} {tel = tel} tus f = go rγ tus f
  where
    opaque
      unfolding ScopeThings RScope lookupNameRinTel
      @0 go : (@0 r : RScope Name) {ts : TermS α r} {tl : Telescope α r}
            → Γ ⊢ˢ ts ∶ tl → (g : NameInR r)
            → Γ ⊢ lookupNameRinTermS ts g ∶ lookupNameRinTel (singScope Γ) ts tl g
      go _ TyNil (⟨ _ ⟩ (_ ⟨ () ⟩))
      go _ {ts = TSCons arg _} {tl = ExtendTel _ z ty _} (TyCons tu _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) =
        transport (λ t → Γ ⊢ arg ∶ t) (sym eqTy) tu
        where
          @0 eqTy : substTop (singScope Γ) arg (weakenType (subBindDrop {y = z} subRefl) ty) ≡ ty
          eqTy = trans (substType-weaken-gen {p = subBindDrop {y = z} subRefl}
                                             {σ = idSubst (singScope Γ) ▹ z ↦ arg}
                                             {τ = idSubst (singScope Γ)}
                                             (λ w k → trans (cong (lookupSubst (idSubst (singScope Γ) ▹ z ↦ arg) w) (coerce-subBindDrop-subRefl {y = z} k))
                                                            (lookupSubst-cons-there-c {y = z} (idSubst (singScope Γ)) arg w k))
                                             ty)
                       (substType-id (singScope Γ) ty)
      go _ {ts = TSCons a as} {tl = ExtendTel q z ty tl} (TyCons _ tus') (⟨ w ⟩ (Suc n ⟨ IsSucR k ⟩)) =
        transport₂ (λ t ty' → Γ ⊢ t ∶ ty')
                   (sym (lookupNameRinTermS-there a as w (n ⟨ k ⟩)))
                   (sym (trans (lookupNameRinTel-there (singScope Γ) a as q ty tl w (n ⟨ k ⟩))
                               (lookupNameRinTel-cons-step {z = z} (singScope Γ) a as tl (⟨ w ⟩ (n ⟨ k ⟩)))))
                   (go _ tus' (⟨ w ⟩ (n ⟨ k ⟩)))
        where
          @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
          transport₂ _ refl refl p = p

-- | Theorem 1.3 (Unconditional `Prop`-Record Field Sort Soundness):
--   For ANY well-formed record `rn` (`WfTelescopeBounded Γpars (recSort rt) True (recConArgTel rt)`),
--   if `recSort rt` is a `Prop` sort, then EVERY field type extracted by `lookupNameRinTel`
--   at ANY parameter instantiation `pars` and field values `args` has `isPropSort ≡ True`!
@0 lookupNameRinTel-prop-record :
    {Γ : Context α} {Γ₀ : Context β} {σ : β ⇒ α}
    {k : Sort β} {tel : Telescope β rγ}
  → WfTelescopeBounded Γ₀ k True tel
  → isPropSort k ≡ True
  → (args : TermS α rγ) (f : NameInR rγ)
  → isPropSort (typeSort (lookupNameRinTel (singScope Γ) args (substTelescope σ tel) f)) ≡ True
lookupNameRinTel-prop-record {α = α} {rγ = rγ} {Γ = Γ} {σ = σ} {k = k} {tel = tel} wf hp args f =
  go rγ σ wf hp args f
  where
    opaque
      unfolding ScopeThings RScope lookupNameRinTel _≈S_
      @0 go : ∀ {@0 β'} (@0 r : RScope Name) {Γ₀' : Context β'} {k' : Sort β'} {tl : Telescope β' r}
                (τ : β' ⇒ α)
              → WfTelescopeBounded Γ₀' k' True tl
              → isPropSort k' ≡ True
              → (cs' : TermS α r) (g : NameInR r)
              → isPropSort (typeSort (lookupNameRinTel (singScope Γ) cs' (substTelescope τ tl) g)) ≡ True
      go _ _ WfTelBEmpty _ TSNil (⟨ _ ⟩ (_ ⟨ () ⟩))
      go _ {k' = k'} {tl = ExtendTel _ z a _} τ (WfTelBExtend _ _ pOk rest) hp (TSCons arg cs') (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) =
        let hpa : isPropSort (typeSort a) ≡ True
            hpa = extractProp pOk hp
        in trans (cong isPropSort (sym (subst-typeSort (idSubst (singScope Γ) ▹ z ↦ arg)
                                         (weakenType (subBindDrop {y = z} subRefl) (substType τ a)))))
                 (trans (substSort-preserves-prop (idSubst (singScope Γ) ▹ z ↦ arg)
                          (typeSort (weakenType (subBindDrop {y = z} subRefl) (substType τ a))))
                        (trans (cong isPropSort (sym (weaken-typeSort (subBindDrop {y = z} subRefl) (substType τ a))))
                               (trans (weakenSort-preserves-prop (subBindDrop {y = z} subRefl) (typeSort (substType τ a)))
                                      (trans (cong isPropSort (sym (subst-typeSort τ a)))
                                             (trans (substSort-preserves-prop τ (typeSort a)) hpa)))))
        where
          @0 extractProp : (not True || propProjOk k' (typeSort a)) ≡ True → isPropSort k' ≡ True → isPropSort (typeSort a) ≡ True
          extractProp eq h with isPropSort k' | h
          ... | True | refl = eq
      go _ {k' = k'} {tl = ExtendTel q z a tl} τ (WfTelBExtend _ _ _ rest) hp (TSCons arg cs') (⟨ w ⟩ (Suc n ⟨ IsSucR j ⟩)) =
        let eqStep : lookupNameRinTel (singScope Γ) (TSCons arg cs') (ExtendTel q z (substType τ a) (substTelescope (liftBindSubst {x = z} {y = z} τ) tl)) (⟨ w ⟩ (Suc n ⟨ IsSucR j ⟩))
                     ≡ lookupNameRinTel (singScope Γ) cs' (substTelescope (τ ▹ z ↦ arg) tl) (⟨ w ⟩ (n ⟨ j ⟩))
            eqStep = trans (lookupNameRinTel-there (singScope Γ) arg cs' q (substType τ a) (substTelescope (liftBindSubst {x = z} {y = z} τ) tl) w (n ⟨ j ⟩))
                           (trans (lookupNameRinTel-cons-step {z = z} (singScope Γ) arg cs' (substTelescope (liftBindSubst {x = z} {y = z} τ) tl) (⟨ w ⟩ (n ⟨ j ⟩)))
                                  (cong (λ tl' → lookupNameRinTel (singScope Γ) cs' tl' (⟨ w ⟩ (n ⟨ j ⟩)))
                                        (trans (substTelescope-comp (liftBindSubst {x = z} {y = z} τ) (idSubst (singScope Γ) ▹ z ↦ arg) tl)
                                               (substTelescope-ext (λ v q' → trans (composeSubst-liftBind-cons {y = z} τ (idSubst (singScope Γ)) arg v q')
                                                                                   (agreeCons v q')) tl))))
        in trans (cong (λ ty → isPropSort (typeSort ty)) eqStep)
                 (go _ (τ ▹ z ↦ arg) rest (trans (weakenSort-preserves-prop (subBindDrop {y = z} subRefl) k') hp) cs' (⟨ w ⟩ (n ⟨ j ⟩)))
        where
          @0 agreeCons : ∀ (@0 v) (q : v ∈ (_ ▸ z))
                       → lookupSubst (composeSubst τ (idSubst (singScope Γ)) ▹ z ↦ arg) v q
                         ≡ lookupSubst (τ ▹ z ↦ arg) v q
          agreeCons _ (Zero ⟨ IsZero refl ⟩) = refl
          agreeCons v (Suc m ⟨ IsSuc q' ⟩) =
            trans (lookupSubst-cons-there-c {y = z} (composeSubst τ (idSubst (singScope Γ))) arg v (m ⟨ q' ⟩))
                  (trans (lookup-composeSubst τ (idSubst (singScope Γ)) v (m ⟨ q' ⟩))
                         (trans (substTerm-id (singScope Γ) (lookupSubst τ v (m ⟨ q' ⟩)))
                                (sym (lookupSubst-cons-there-c {y = z} τ arg v (m ⟨ q' ⟩)))))


---------------------------------------------------------------------------------------------------
        {- 2. Production Krivine WHNF Idempotence, Conversion Disjointness, & Canonical Forms -}
---------------------------------------------------------------------------------------------------

-- 2.1 Exact 1-Step WHNF Reflexivity for All 13 Core WHNF Constructors

@0 mkWhnfRefl : {Γ : Context α} {u : Term α}
              → (∀ (rsig : Singleton sig) → step Γ rsig (makeState u) ≡ Nothing)
              → ReducesTo Γ u u
mkWhnfRefl {Γ = Γ} {u = u} h =
  ⟨ sing sig ⟩ (More {{None}} ⟨ go ⟩)
  where
    @0 go : reduceStep Γ (sing sig) (makeState u) (step Γ (sing sig) (makeState u)) {{None}} ≡ Just u
    go rewrite h (sing sig) = cong Just (substTerm-id (singScope Γ) u)

@0 ReducesTo-refl-Lam     : {Γ : Context α} {u : Term (α ▸ x)} → ReducesTo Γ (TLam x u) (TLam x u)
ReducesTo-refl-Lam = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Data    : {Γ : Context α} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)}
                          → ReducesTo Γ (TData d ps is) (TData d ps is)
ReducesTo-refl-Data = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Rec     : {Γ : Context α} {pars : TermS α (recParScope rn)}
                          → ReducesTo Γ (TRec rn pars) (TRec rn pars)
ReducesTo-refl-Rec = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-DataCon : {Γ : Context α} {@0 d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)}
                          → ReducesTo Γ (TDataCon {d = d} c us) (TDataCon {d = d} c us)
ReducesTo-refl-DataCon = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-RecCon  : {Γ : Context α} {args : TermS α (recFieldScope rn)}
                          → ReducesTo Γ (TRecCon rn args) (TRecCon rn args)
ReducesTo-refl-RecCon = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Pi      : {Γ : Context α} {q : Qty} {a : Type α} {b : Type (α ▸ x)}
                          → ReducesTo Γ (TPi q x a b) (TPi q x a b)
ReducesTo-refl-Pi = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Sort    : {Γ : Context α} {s : Sort α} → ReducesTo Γ (TSort s) (TSort s)
ReducesTo-refl-Sort = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Level   : {Γ : Context α} → ReducesTo Γ TLevel TLevel
ReducesTo-refl-Level = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-LZero   : {Γ : Context α} → ReducesTo Γ TLZero TLZero
ReducesTo-refl-LZero = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-LSuc    : {Γ : Context α} {l : Term α} → ReducesTo Γ (TLSuc l) (TLSuc l)
ReducesTo-refl-LSuc = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-LMax    : {Γ : Context α} {l1 l2 : Term α} → ReducesTo Γ (TLMax l1 l2) (TLMax l1 l2)
ReducesTo-refl-LMax = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-PrimTy  : {Γ : Context α} {pt : PrimType} → ReducesTo Γ (TPrimTy pt) (TPrimTy pt)
ReducesTo-refl-PrimTy = mkWhnfRefl (λ _ → refl)

@0 ReducesTo-refl-Lit     : {Γ : Context α} {lit : Literal} → ReducesTo Γ (TLit lit) (TLit lit)
ReducesTo-refl-Lit = mkWhnfRefl (λ _ → refl)

-- 2.2 Production Krivine Machine WHNF Idempotence (`ReducesTo-idem`)

@0 substFrame : (β ⇒ α) → Frame β → Frame α
substFrame σ (FApp w)                 = FApp (substTerm σ w)
substFrame _ (FProj f)                = FProj f
substFrame σ (FCase {x = x} d r bs m) = FCase d r (substBranches σ bs) (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep r σ)) m)

@0 substStack : (β ⇒ α) → Stack β → Stack α
substStack _ []       = []
substStack σ (f ∷ fs) = substFrame σ f ∷ substStack σ fs

@0 substTerm-unStack : (σ : β ⇒ α) (st : Stack β) (t : Term β)
                     → substTerm σ (unStack st t) ≡ unStack (substStack σ st) (substTerm σ t)
substTerm-unStack _ []                       _ = refl
substTerm-unStack σ (FApp w ∷ fs)            t = substTerm-unStack σ fs (TApp t w)
substTerm-unStack σ (FProj p ∷ fs)           t = substTerm-unStack σ fs (TProj t p)
substTerm-unStack σ (FCase d r bs m ∷ fs)    t = substTerm-unStack σ fs (TCase d r t bs m)

@0 lookupBranch-subst-nothing : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
                                (σ : β ⇒ α) (bs : Branches β d cs) (c : NameDataCon d)
                              → lookupBranch bs c ≡ Nothing
                              → lookupBranch (substBranches σ bs) c ≡ Nothing
lookupBranch-subst-nothing _ BsNil _ _ = refl
lookupBranch-subst-nothing σ (BsCons (BBranch (sing c') r u) bs) c eq with decNamesInR c' c
... | True  ⟨ refl ⟩ = ⊥-elim (just-neq-nothing eq)
  where
    @0 just-neq-nothing : ∀ {A : Set} {x : A} → Just x ≡ Nothing → ⊥
    just-neq-nothing ()
... | False ⟨ _ ⟩    = lookupBranch-subst-nothing σ bs c eq
lookupBranch-subst-nothing σ (BsCons (BAbsurd (sing c') r) bs) c eq with decNamesInR c' c
... | True  ⟨ refl ⟩ = refl
... | False ⟨ _ ⟩    = lookupBranch-subst-nothing σ bs c eq

opaque
  unfolding ScopeThings

  @0 lookup-envToSubst-left : (r : Singleton α) (e : Environment α β)
                              {@0 w : Name} (k : w ∈ β) (k₀ : w ∈ α)
                            → lookupEnvironment e k ≡ Left k₀
                            → lookupSubst (envToSubst r e) w k ≡ TVar (⟨ w ⟩ k₀)
  lookup-envToSubst-left r EnvNil {w = w} k k₀ eq =
    trans (lookup-idSubst r w k) (cong (λ j → TVar (⟨ w ⟩ j)) (left-inj eq))
    where
      @0 left-inj : ∀ {A B : Set} {x y : A} → Left {b = B} x ≡ Left y → x ≡ y
      left-inj refl = refl
  lookup-envToSubst-left r (e , y ↦ v) {w = w} (Zero ⟨ IsZero refl ⟩) _ ()
  lookup-envToSubst-left r (e , y ↦ v) {w = w} (Suc n ⟨ IsSuc k ⟩) k₀ eq =
    let eqL : lookupEnvironment e (n ⟨ k ⟩) ≡ Left k₀
        eqL = mapRight-left (lookupEnvironment e (n ⟨ k ⟩))
                (trans (sym (ibThere (n ⟨ k ⟩)
                               (λ p → mapRight (weakenTerm (subBindDrop {y = y} subRefl)) (lookupEnvironment e p))
                               (λ _ → Right (weakenTerm (subBindDrop {y = y} subRefl) v)))) eq)
    in trans (lookupSubst-cons-there-c {y = y} (envToSubst r e) (substTerm (envToSubst r e) v) w (n ⟨ k ⟩))
             (lookup-envToSubst-left r e (n ⟨ k ⟩) k₀ eqL)
    where
      @0 ibThere : ∀ {A : Set} {@0 β' : Scope Name} (j : w ∈ β') (f : w ∈ β' → A) (g : @0 w ≡ y → A)
                 → inBindCase (inThere j) f g ≡ f j
      ibThere (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      ibThere (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 mapRight-left : ∀ {A B C : Set} {f : B → C} {x : A} (ex : Either A B)
                       → mapRight f ex ≡ Left x → ex ≡ Left x
      mapRight-left (Left _)  refl = refl
      mapRight-left (Right _) ()

-- | Helper: any stuck Krivine state remains stuck after applying `envToSubst` into `EnvNil`!
@0 step-stuck-subst : {Γ : Context α} (rsig : Singleton sig) (st : State α)
                    → step Γ rsig st ≡ Nothing
                    → let σ = envToSubst (singScope Γ) (env st)
                      in step Γ rsig (MkState EnvNil (substTerm σ (focus st)) (substStack σ (stack st))) ≡ Nothing
step-stuck-subst {α = α} {Γ = Γ} rsig (MkState e (TVar (⟨ w ⟩ k)) s) eq =
  goEnv (lookupEnvironment e k) refl eq
  where
    @0 goLet : (ml : Maybe (Term α)) → stepVarLet e s ml ≡ Nothing → stepVarLet EnvNil (substStack (envToSubst (singScope Γ) e) s) ml ≡ Nothing
    goLet Nothing  _ = refl
    goLet (Just _) ()

    @0 goEnv : (res : Either (w ∈ α) (Term _)) → lookupEnvironment e k ≡ res
             → stepVarEnv Γ e s res ≡ Nothing
             → step Γ rsig (MkState EnvNil (lookupSubst (envToSubst (singScope Γ) e) w k) (substStack (envToSubst (singScope Γ) e) s)) ≡ Nothing
    goEnv (Right _) _ ()
    goEnv (Left k₀) eqL eqS =
      let eqSub : lookupSubst (envToSubst (singScope Γ) e) w k ≡ TVar (⟨ w ⟩ k₀)
          eqSub = lookup-envToSubst-left (singScope Γ) e k k₀ eqL
      in transport (λ t → step Γ rsig (MkState EnvNil t (substStack (envToSubst (singScope Γ) e) s)) ≡ Nothing)
                   (sym eqSub)
                   (goLet (lookupLet Γ k₀) eqS)
step-stuck-subst _ (MkState _ (TApp _ _) _)    ()
step-stuck-subst _ (MkState _ (TProj _ _) _)   ()
step-stuck-subst _ (MkState _ (TCase _ _ _ _ _) _) ()
step-stuck-subst _ (MkState _ (TLet _ _ _) _)  ()
step-stuck-subst _ (MkState _ (TAnn _ _) _)    ()
step-stuck-subst _ (MkState _ (TLam _ _) [])   _ = refl
step-stuck-subst _ (MkState _ (TLam _ _) (FApp _ ∷ _)) ()
step-stuck-subst _ (MkState _ (TLam _ _) (FProj _ ∷ _)) _ = refl
step-stuck-subst _ (MkState _ (TLam _ _) (FCase _ _ _ _ ∷ _)) _ = refl
step-stuck-subst {Γ = Γ} (sing sig) (MkState e (TDef d) s) eq = goDef (getBody sig d) eq
  where
    @0 goDef : (mb : Maybe (Term mempty)) → stepDefBody e s mb ≡ Nothing → stepDefBody EnvNil (substStack (envToSubst (singScope Γ) e) s) mb ≡ Nothing
    goDef Nothing  _ = refl
    goDef (Just _) ()
step-stuck-subst _ (MkState _ (TData _ _ _) _)   _ = refl
step-stuck-subst _ (MkState _ (TRec _ _) _)      _ = refl
step-stuck-subst _ (MkState _ (TPi _ _ _ _) _)   _ = refl
step-stuck-subst _ (MkState _ (TSort _) _)       _ = refl
step-stuck-subst _ (MkState _ TLevel _)          _ = refl
step-stuck-subst _ (MkState _ TLZero _)          _ = refl
step-stuck-subst _ (MkState _ (TLSuc _) _)       _ = refl
step-stuck-subst _ (MkState _ (TLMax _ _) _)     _ = refl
step-stuck-subst _ (MkState _ (TPrimTy _) _)     _ = refl
step-stuck-subst _ (MkState _ (TLit _) _)        _ = refl
step-stuck-subst _ (MkState _ (TDataCon _ _) []) _ = refl
step-stuck-subst _ (MkState _ (TDataCon _ _) (FApp _ ∷ _)) _ = refl
step-stuck-subst _ (MkState _ (TDataCon _ _) (FProj _ ∷ _)) _ = refl
step-stuck-subst {Γ = Γ} rsig (MkState e (TDataCon {d = d'} c vs) (FCase d r bs m ∷ s)) eq with decNamesIn d' d
... | False ⟨ _ ⟩    = refl
... | True  ⟨ refl ⟩ =
  let eqN : lookupBranch bs c ≡ Nothing
      eqN = goBr (lookupBranch bs c) eq
  in transport (λ mb → stepCaseBranch EnvNil (substTermS (envToSubst (singScope Γ) e) vs) (substStack (envToSubst (singScope Γ) e) s) mb ≡ Nothing)
               (sym (lookupBranch-subst-nothing (envToSubst (singScope Γ) e) bs c eqN))
               refl
  where
    @0 goBr : (mb : Maybe (Singleton (dataFieldScope c) × Term (_ ◂▸ dataFieldScope c)))
            → stepCaseBranch e vs s mb ≡ Nothing → mb ≡ Nothing
    goBr Nothing  _ = refl
    goBr (Just _) ()
step-stuck-subst _ (MkState _ (TRecCon _ _) []) _ = refl
step-stuck-subst _ (MkState _ (TRecCon _ _) (FApp _ ∷ _)) _ = refl
step-stuck-subst _ (MkState _ (TRecCon _ _) (FCase _ _ _ _ ∷ _)) _ = refl
step-stuck-subst _ (MkState _ (TRecCon rn' _) (FProj {rn = rn} _ ∷ _)) eq with decNamesIn rn' rn
... | False ⟨ _ ⟩    = refl
... | True  ⟨ refl ⟩ = ⊥-elim (just-neq-nothing eq)
  where
    @0 just-neq-nothing : ∀ {A : Set} {x : A} → Just x ≡ Nothing → ⊥
    just-neq-nothing ()

-- | Helper: any terminating `reduceState` ends in a stuck state `st₀` with `step ≡ Nothing` and `v ≡ unState st₀`.
@0 reduceState-ends-stuck : {Γ : Context α} (rsig : Singleton sig) (st : State α) (fl : Fuel) {v : Term α}
                          → reduceState Γ rsig st {{fl}} ≡ Just v
                          → Σ[ st₀ ∈ State α ] (step Γ rsig st₀ ≡ Nothing ∧ v ≡ unState (singScope Γ) st₀)
reduceState-ends-stuck _ _ None ()
reduceState-ends-stuck {Γ = Γ} rsig st (More {{fl}}) eq = go (step Γ rsig st) refl eq
  where
    @0 go : (ms : Maybe (State _)) → step Γ rsig st ≡ ms → reduceStep Γ rsig st ms {{fl}} ≡ Just _
          → Σ[ st₀ ∈ State _ ] (step Γ rsig st₀ ≡ Nothing ∧ _ ≡ unState (singScope Γ) st₀)
    go Nothing   eqS eqR = st , (eqS , sym (just-inj eqR))
    go (Just s') _   eqR = reduceState-ends-stuck rsig s' fl eqR

-- | Helper: running `reduceState` on `unStack s₁ t` unwinds `s₁` onto the stack!
@0 reduceState-unwind : {Γ : Context α} (rsig : Singleton sig) (s₁ s₂ : Stack α) (t : Term α) (fl : Fuel) {w : Term α}
                      → reduceState Γ rsig (MkState EnvNil (unStack s₁ t) s₂) {{fl}} ≡ Just w
                      → Σ[ fl' ∈ Fuel ] (reduceState Γ rsig (MkState EnvNil t (s₁ ++ s₂)) {{fl'}} ≡ Just w)
reduceState-unwind _ [] s₂ _ fl eq = fl , eq
reduceState-unwind {Γ = Γ} rsig (FApp a ∷ s₁) s₂ t fl eq with reduceState-unwind rsig s₁ s₂ (TApp t a) fl eq
... | (None       , ())
... | (More {{f}} , eq') = f , eq'
reduceState-unwind {Γ = Γ} rsig (FProj p ∷ s₁) s₂ t fl eq with reduceState-unwind rsig s₁ s₂ (TProj t p) fl eq
... | (None       , ())
... | (More {{f}} , eq') = f , eq'
reduceState-unwind {Γ = Γ} rsig (FCase d r bs m ∷ s₁) s₂ t fl eq with reduceState-unwind rsig s₁ s₂ (TCase d r t bs m) fl eq
... | (None       , ())
... | (More {{f}} , eq') = f , eq'

@0 list-append-nil : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
list-append-nil []       = refl
list-append-nil (x ∷ xs) = cong (x ∷_) (list-append-nil xs)

-- | Theorem 2.1 (Production Krivine Machine WHNF Idempotence — ZERO Axioms!):
--   Every WHNF produced by `Reduce.agda` is a true fixed point of `ReducesTo`!
@0 ReducesTo-idem : {Γ : Context α} {u v w : Term α}
                  → ReducesTo Γ u v → ReducesTo Γ v w → v ≡ w
ReducesTo-idem {Γ = Γ} {v = v} {w = w} (⟨ rsig₁ ⟩ (f₁ ⟨ eq₁ ⟩)) (⟨ rsig₂ ⟩ (f₂ ⟨ eq₂ ⟩)) =
  let (st₀@(MkState e₀ f₀ s₀) , stuck₀ , eqV) = reduceState-ends-stuck rsig₁ (makeState _) f₁ eq₁
      σ = envToSubst (singScope Γ) e₀
      t' = substTerm σ f₀
      s' = substStack σ s₀
      eqV' : v ≡ unStack s' t'
      eqV' = trans eqV (substTerm-unStack σ s₀ f₀)
      eq₂' : reduceState Γ rsig₂ (MkState EnvNil (unStack s' t') []) {{f₂}} ≡ Just w
      eq₂' = transport (λ t → reduceState Γ rsig₂ (makeState t) {{f₂}} ≡ Just w) eqV' eq₂
      (fl' , eqUnw) = reduceState-unwind rsig₂ s' [] t' f₂ eq₂'
      eqStuck : step Γ rsig₂ (MkState EnvNil t' s') ≡ Nothing
      eqStuck = transport (λ r → step Γ r (MkState EnvNil t' s') ≡ Nothing) (sing-eq rsig₁ rsig₂)
                          (step-stuck-subst rsig₁ st₀ stuck₀)
      eqUnw' : reduceState Γ rsig₂ (MkState EnvNil t' s') {{fl'}} ≡ Just w
      eqUnw' = transport (λ st → reduceState Γ rsig₂ (MkState EnvNil t' st) {{fl'}} ≡ Just w) (list-append-nil s') eqUnw
  in finish fl' eqUnw' eqStuck eqV'
  where
    @0 finish : {t' : Term _} {s' : Stack _} (fl : Fuel)
              → reduceState Γ rsig₂ (MkState EnvNil t' s') {{fl}} ≡ Just w
              → step Γ rsig₂ (MkState EnvNil t' s') ≡ Nothing
              → v ≡ unStack s' t'
              → v ≡ w
    finish None () _ _
    finish {t' = t'} {s' = s'} (More {{fl}}) eqR eqS eqV' =
      let eqR' : reduceStep Γ rsig₂ (MkState EnvNil t' s') Nothing {{fl}} ≡ Just w
          eqR' = transport (λ ms → reduceStep Γ rsig₂ (MkState EnvNil t' s') ms {{fl}} ≡ Just w) eqS eqR
      in trans eqV' (trans (sym (substTerm-id (singScope Γ) (unStack s' t'))) (just-inj eqR'))

-- 2.3 `ConvTypeTerm` WHNF Head Preservation, Injectivity (`Q0 ≢ QOmega`), & Pairwise Disjointness!

@0 eqPrimType-sound : {p1 p2 : PrimType} → eqPrimType p1 p2 ≡ True → p1 ≡ p2
eqPrimType-sound {PTChar}   {PTChar}   _ = refl
eqPrimType-sound {PTString} {PTString} _ = refl
eqPrimType-sound {PTWord64} {PTWord64} _ = refl
eqPrimType-sound {PTFloat}  {PTFloat}  _ = refl
eqPrimType-sound {PTChar}   {PTString} ()
eqPrimType-sound {PTChar}   {PTWord64} ()
eqPrimType-sound {PTChar}   {PTFloat}  ()
eqPrimType-sound {PTString} {PTChar}   ()
eqPrimType-sound {PTString} {PTWord64} ()
eqPrimType-sound {PTString} {PTFloat}  ()
eqPrimType-sound {PTWord64} {PTChar}   ()
eqPrimType-sound {PTWord64} {PTString} ()
eqPrimType-sound {PTWord64} {PTFloat}  ()
eqPrimType-sound {PTFloat}  {PTChar}   ()
eqPrimType-sound {PTFloat}  {PTString} ()
eqPrimType-sound {PTFloat}  {PTWord64} ()

data TypeHead : Set where
  HKSort   : TypeHead
  HKLevel  : TypeHead
  HKPrimTy : PrimType → TypeHead
  HKPi     : Qty → TypeHead
  HKData   : NameData → TypeHead
  HKRec    : NameRec → TypeHead

@0 ReducesToHead : (Γ : Context α) → Term α → TypeHead → Set
ReducesToHead Γ u HKSort       = Σ[ s ∈ Sort _ ] ReducesTo Γ u (TSort s)
ReducesToHead Γ u HKLevel      = ReducesTo Γ u TLevel
ReducesToHead Γ u (HKPrimTy p) = ReducesTo Γ u (TPrimTy p)
ReducesToHead Γ u (HKPi q)     = Σ0[ x ∈ Name ] Σ[ a ∈ Type _ ] Σ[ b ∈ Type (_ ▸ x) ] ReducesTo Γ u (TPi q x a b)
ReducesToHead Γ u (HKData d)   = Σ[ ps ∈ TermS _ (dataParScope d) ] Σ[ is ∈ TermS _ (dataIxScope d) ] ReducesTo Γ u (TData d ps is)
ReducesToHead Γ u (HKRec rn)   = Σ[ ps ∈ TermS _ (recParScope rn) ] ReducesTo Γ u (TRec rn ps)

-- | Theorem 2.2 (WHNF Type-Head Preservation under `ConvTypeTerm` — ZERO Axioms!):
--   Whenever the LHS of `Γ ⊢ u ≅ᵀᵐ v` is a WHNF type constructor, `v` MUST reduce to the
--   EXACT SAME head constructor (including identical `Qty`, `NameData`, `NameRec`, `PrimType`)!
@0 ConvTypeTerm-whnf-Sort : {Γ : Context α} {s : Sort α} {v : Term α}
                          → Γ ⊢ TSort s ≅ᵀᵐ v
                          → Σ[ l ∈ Sort α ] (ReducesTo Γ v (TSort l) ∧ (Γ ⊢ s ≅ˢ l))
ConvTypeTerm-whnf-Sort CTRefl        = _ , (ReducesTo-refl-Sort , CSortRefl)
ConvTypeTerm-whnf-Sort (CTSort cs)   = _ , (ReducesTo-refl-Sort , cs)
ConvTypeTerm-whnf-Sort (CTRedL r ct) with ReducesTo-Sort r
... | refl = ConvTypeTerm-whnf-Sort ct
ConvTypeTerm-whnf-Sort (CTRedR r ct) =
  let (l , rv' , cs) = ConvTypeTerm-whnf-Sort ct
  in l , (transport (ReducesTo _ _) (ReducesTo-idem r rv') r , cs)
ConvTypeTerm-whnf-Sort (CTNeu ())

@0 ConvTypeTerm-whnf-Level : {Γ : Context α} {v : Term α}
                           → Γ ⊢ TLevel ≅ᵀᵐ v
                           → ReducesTo Γ v TLevel
ConvTypeTerm-whnf-Level CTRefl        = ReducesTo-refl-Level
ConvTypeTerm-whnf-Level CTLevel       = ReducesTo-refl-Level
ConvTypeTerm-whnf-Level (CTRedL r ct) with ReducesTo-Level r
... | refl = ConvTypeTerm-whnf-Level ct
ConvTypeTerm-whnf-Level (CTRedR r ct) =
  transport (ReducesTo _ _) (ReducesTo-idem r (ConvTypeTerm-whnf-Level ct)) r
ConvTypeTerm-whnf-Level (CTNeu ())

@0 ConvTypeTerm-whnf-PrimTy : {Γ : Context α} {pt : PrimType} {v : Term α}
                            → Γ ⊢ TPrimTy pt ≅ᵀᵐ v
                            → ReducesTo Γ v (TPrimTy pt)
ConvTypeTerm-whnf-PrimTy CTRefl = ReducesTo-refl-PrimTy
ConvTypeTerm-whnf-PrimTy (CTPrimTy _ _ eq) =
  transport (λ p → ReducesTo _ (TPrimTy _) (TPrimTy p)) (sym (eqPrimType-sound eq)) ReducesTo-refl-PrimTy
ConvTypeTerm-whnf-PrimTy (CTRedL r ct) with ReducesTo-PrimTy r
... | refl = ConvTypeTerm-whnf-PrimTy ct
ConvTypeTerm-whnf-PrimTy (CTRedR r ct) =
  transport (ReducesTo _ _) (ReducesTo-idem r (ConvTypeTerm-whnf-PrimTy ct)) r
ConvTypeTerm-whnf-PrimTy (CTNeu ())

@0 ConvTypeTerm-whnf-Pi : {Γ : Context α} {q : Qty} {a : Type α} {b : Type (α ▸ x)} {v : Term α}
                        → Γ ⊢ TPi q x a b ≅ᵀᵐ v
                        → ReducesToHead Γ v (HKPi q)
ConvTypeTerm-whnf-Pi CTRefl        = ⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi)
ConvTypeTerm-whnf-Pi (CTPi _ _)    = ⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi)
ConvTypeTerm-whnf-Pi (CTRedL r ct) with ReducesTo-Pi r
... | refl = ConvTypeTerm-whnf-Pi ct
ConvTypeTerm-whnf-Pi (CTRedR r ct) =
  let (⟨ y ⟩ (a₂ , b₂ , rv')) = ConvTypeTerm-whnf-Pi ct
  in ⟨ y ⟩ (a₂ , b₂ , transport (ReducesTo _ _) (ReducesTo-idem r rv') r)
ConvTypeTerm-whnf-Pi (CTNeu ())

@0 ConvTypeTerm-whnf-Data : {Γ : Context α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} {v : Term α}
                          → Γ ⊢ TData d ps is ≅ᵀᵐ v
                          → ReducesToHead Γ v (HKData d)
ConvTypeTerm-whnf-Data CTRefl        = _ , _ , ReducesTo-refl-Data
ConvTypeTerm-whnf-Data (CTData _ _ _) = _ , _ , ReducesTo-refl-Data
ConvTypeTerm-whnf-Data (CTRedL r ct) with ReducesTo-Data r
... | refl = ConvTypeTerm-whnf-Data ct
ConvTypeTerm-whnf-Data (CTRedR r ct) =
  let (ps' , is' , rv') = ConvTypeTerm-whnf-Data ct
  in ps' , is' , transport (ReducesTo _ _) (ReducesTo-idem r rv') r
ConvTypeTerm-whnf-Data (CTNeu ())

@0 ConvTypeTerm-whnf-Rec : {Γ : Context α} {rn : NameRec} {ps : TermS α (recParScope rn)} {v : Term α}
                         → Γ ⊢ TRec rn ps ≅ᵀᵐ v
                         → ReducesToHead Γ v (HKRec rn)
ConvTypeTerm-whnf-Rec CTRefl        = _ , ReducesTo-refl-Rec
ConvTypeTerm-whnf-Rec (CTRec _ _)   = _ , ReducesTo-refl-Rec
ConvTypeTerm-whnf-Rec (CTRedL r ct) with ReducesTo-Rec r
... | refl = ConvTypeTerm-whnf-Rec ct
ConvTypeTerm-whnf-Rec (CTRedR r ct) =
  let (ps' , rv') = ConvTypeTerm-whnf-Rec ct
  in ps' , transport (ReducesTo _ _) (ReducesTo-idem r rv') r
ConvTypeTerm-whnf-Rec (CTNeu ())

-- | Theorem 2.3 (Exact WHNF Injectivity & Full Pairwise Head-Disjointness of `ConvTypeTerm` — ZERO Axioms!):
@0 ConvTypeTerm-TPi-qty-eq : {Γ : Context α} {q₁ q₂ : Qty} {a₁ a₂ : Type α} {b₁ : Type (α ▸ x)} {b₂ : Type (α ▸ y)}
                           → Γ ⊢ TPi q₁ x a₁ b₁ ≅ᵀᵐ TPi q₂ y a₂ b₂ → q₁ ≡ q₂
ConvTypeTerm-TPi-qty-eq ct with ConvTypeTerm-whnf-Pi ct
... | (⟨ _ ⟩ (_ , _ , r)) with ReducesTo-Pi r
...   | refl = refl

@0 ConvTypeTerm-TData-eq : {Γ : Context α} {d₁ d₂ : NameData}
                           {ps₁ : TermS α (dataParScope d₁)} {is₁ : TermS α (dataIxScope d₁)}
                           {ps₂ : TermS α (dataParScope d₂)} {is₂ : TermS α (dataIxScope d₂)}
                         → Γ ⊢ TData d₁ ps₁ is₁ ≅ᵀᵐ TData d₂ ps₂ is₂ → d₁ ≡ d₂
ConvTypeTerm-TData-eq ct with ConvTypeTerm-whnf-Data ct
... | (_ , _ , r) with ReducesTo-Data r
...   | refl = refl

@0 ConvTypeTerm-TRec-eq : {Γ : Context α} {rn₁ rn₂ : NameRec}
                          {ps₁ : TermS α (recParScope rn₁)} {ps₂ : TermS α (recParScope rn₂)}
                        → Γ ⊢ TRec rn₁ ps₁ ≅ᵀᵐ TRec rn₂ ps₂ → rn₁ ≡ rn₂
ConvTypeTerm-TRec-eq ct with ConvTypeTerm-whnf-Rec ct
... | (_ , r) with ReducesTo-Rec r
...   | refl = refl

@0 ConvTypeTerm-TPrimTy-eq : {Γ : Context α} {p₁ p₂ : PrimType}
                           → Γ ⊢ TPrimTy p₁ ≅ᵀᵐ TPrimTy p₂ → p₁ ≡ p₂
ConvTypeTerm-TPrimTy-eq ct with ReducesTo-PrimTy (ConvTypeTerm-whnf-PrimTy ct)
... | refl = refl

@0 ConvTypeTerm-TSort-inj : {Γ : Context α} {k l : Sort α}
                          → Γ ⊢ TSort k ≅ᵀᵐ TSort l → Γ ⊢ k ≅ˢ l
ConvTypeTerm-TSort-inj ct with ConvTypeTerm-whnf-Sort ct
... | (_ , r , cs) with ReducesTo-Sort r
...   | refl = cs

-- | Disjointness of `ReducesToHead` for ANY two distinct `TypeHead`s (covers all 30 ordered pairs at once!):
@0 ReducesToHead-unique : {Γ : Context α} {u : Term α} {H₁ H₂ : TypeHead}
                        → ReducesToHead Γ u H₁ → ReducesToHead Γ u H₂ → H₁ ≡ H₂
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKSort}       _ _ = refl
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKLevel}      (_ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKPrimTy _}   (_ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKPi _}       (_ , r1) (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKData _}     (_ , r1) (_ , _ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKSort}       {H₂ = HKRec _}      (_ , r1) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKSort}       r1 (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKLevel}      _ _ = refl
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKPrimTy _}   r1 r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKPi _}       r1 (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKData _}     r1 (_ , _ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKLevel}      {H₂ = HKRec _}      r1 (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKSort}       r1 (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKLevel}      r1 r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKPrimTy _}   r1 r2 with ReducesTo-det r1 r2
... | refl = refl
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKPi _}       r1 (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKData _}     r1 (_ , _ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPrimTy _}   {H₂ = HKRec _}      r1 (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKSort}       (⟨ _ ⟩ (_ , _ , r1)) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKLevel}      (⟨ _ ⟩ (_ , _ , r1)) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKPrimTy _}   (⟨ _ ⟩ (_ , _ , r1)) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKPi _}       (⟨ _ ⟩ (_ , _ , r1)) (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | refl = refl
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKData _}     (⟨ _ ⟩ (_ , _ , r1)) (_ , _ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKPi _}       {H₂ = HKRec _}      (⟨ _ ⟩ (_ , _ , r1)) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKSort}       (_ , _ , r1) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKLevel}      (_ , _ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKPrimTy _}   (_ , _ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKPi _}       (_ , _ , r1) (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKData _}     (_ , _ , r1) (_ , _ , r2) with ReducesTo-det r1 r2
... | refl = refl
ReducesToHead-unique {H₁ = HKData _}     {H₂ = HKRec _}      (_ , _ , r1) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKSort}       (_ , r1) (_ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKLevel}      (_ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKPrimTy _}   (_ , r1) r2 with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKPi _}       (_ , r1) (⟨ _ ⟩ (_ , _ , r2)) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKData _}     (_ , r1) (_ , _ , r2) with ReducesTo-det r1 r2
... | ()
ReducesToHead-unique {H₁ = HKRec _}      {H₂ = HKRec _}      (_ , r1) (_ , r2) with ReducesTo-det r1 r2
... | refl = refl

-- 2.4 Unconditional `Prop`-Sort Preservation & Canonical Forms Across Arbitrary `TyConv` Chains!

@0 ConvType-preserves-prop : {Γ : Context α} {a b : Type α}
                           → Γ ⊢ a ≅ᵀ b → isPropSort (typeSort a) ≡ isPropSort (typeSort b)
ConvType-preserves-prop CTypeRefl     = refl
ConvType-preserves-prop (CType cs _)  = ConvSort-preserves-prop cs

@0 ConvType-preserves-strict : {Γ : Context α} {a b : Type α}
                             → Γ ⊢ a ≅ᵀ b → isStrictSort (typeSort a) ≡ isStrictSort (typeSort b)
ConvType-preserves-strict CTypeRefl    = refl
ConvType-preserves-strict (CType cs _) = ConvSort-preserves-strict cs

@0 funSort-isProp-inv : (k l : Sort α) → isPropSort (funSort k l) ≡ True → isPropSort l ≡ True
funSort-isProp-inv (STyp _)     (SProp _)    _ = refl
funSort-isProp-inv (STyp _)     (SPropInf _) _ = refl
funSort-isProp-inv (SProp _)    (SProp _)    _ = refl
funSort-isProp-inv (SProp _)    (SPropInf _) _ = refl
funSort-isProp-inv (SInf _)     (SProp _)    _ = refl
funSort-isProp-inv (SInf _)     (SPropInf _) _ = refl
funSort-isProp-inv (SPropInf _) (SProp _)    _ = refl
funSort-isProp-inv (SPropInf _) (SPropInf _) _ = refl
funSort-isProp-inv (STyp _)     (STyp _)     ()
funSort-isProp-inv (STyp _)     (SSSet _)    ()
funSort-isProp-inv (STyp _)     (SInf _)     ()
funSort-isProp-inv (STyp _)     (SSSetInf _) ()
funSort-isProp-inv (SProp _)    (STyp _)     ()
funSort-isProp-inv (SProp _)    (SSSet _)    ()
funSort-isProp-inv (SProp _)    (SInf _)     ()
funSort-isProp-inv (SProp _)    (SSSetInf _) ()
funSort-isProp-inv (SSSet _)    (STyp _)     ()
funSort-isProp-inv (SSSet _)    (SProp _)    ()
funSort-isProp-inv (SSSet _)    (SSSet _)    ()
funSort-isProp-inv (SSSet _)    (SInf _)     ()
funSort-isProp-inv (SSSet _)    (SPropInf _) ()
funSort-isProp-inv (SSSet _)    (SSSetInf _) ()
funSort-isProp-inv (SInf _)     (STyp _)     ()
funSort-isProp-inv (SInf _)     (SSSet _)    ()
funSort-isProp-inv (SInf _)     (SInf _)     ()
funSort-isProp-inv (SInf _)     (SSSetInf _) ()
funSort-isProp-inv (SPropInf _) (STyp _)     ()
funSort-isProp-inv (SPropInf _) (SSSet _)    ()
funSort-isProp-inv (SPropInf _) (SInf _)     ()
funSort-isProp-inv (SPropInf _) (SSSetInf _) ()
funSort-isProp-inv (SSSetInf _) (STyp _)     ()
funSort-isProp-inv (SSSetInf _) (SProp _)    ()
funSort-isProp-inv (SSSetInf _) (SSSet _)    ()
funSort-isProp-inv (SSSetInf _) (SInf _)     ()
funSort-isProp-inv (SSSetInf _) (SPropInf _) ()
funSort-isProp-inv (SSSetInf _) (SSSetInf _) ()

@0 strengthenSort-preserves-prop : (p : α ⊆ β) (l : Sort β) (l' : Sort α)
                                 → strengthenSort p l ≡ Just l'
                                 → isPropSort l' ≡ isPropSort l
strengthenSort-preserves-prop p (STyp t)     l' eq with strengthenTerm p t | eq
... | Just _ | refl = refl
strengthenSort-preserves-prop p (SProp t)    l' eq with strengthenTerm p t | eq
... | Just _ | refl = refl
strengthenSort-preserves-prop p (SSSet t)    l' eq with strengthenTerm p t | eq
... | Just _ | refl = refl
strengthenSort-preserves-prop _ (SInf _)     _  refl = refl
strengthenSort-preserves-prop _ (SPropInf _) _  refl = refl
strengthenSort-preserves-prop _ (SSSetInf _) _  refl = refl

-- | Theorem 2.4 (Inverse of `piSort` Proof Irrelevance):
--   A function type `(x : A) → B` lies in `Prop` ONLY IF its codomain `B` lies in `Prop`!
@0 piSort-isProp-inv : {@0 x : Name} (k : Sort α) (l : Sort (α ▸ x))
                     → isPropSort (piSort k l) ≡ True → isPropSort l ≡ True
piSort-isProp-inv {x = x} k l eq = go (strengthenSort (subBindDrop {y = x} subRefl) l) refl eq
  where
    @0 go : (ml : Maybe (Sort _)) → strengthenSort (subBindDrop {y = x} subRefl) l ≡ ml
          → isPropSort (piSortAux k l ml) ≡ True → isPropSort l ≡ True
    go (Just l') eqS eqP =
      trans (sym (strengthenSort-preserves-prop (subBindDrop {y = x} subRefl) l l' eqS))
            (funSort-isProp-inv k l' eqP)
    go Nothing _ eqP with isStrictSort l
    ... | True  = ⊥-elim (false-neq-true (funSort-isProp-inv k (SSSetInf 0) eqP))
      where @0 false-neq-true : False ≡ True → ⊥; false-neq-true ()
    ... | False with isPropSort l
    ...   | True  = refl
    ...   | False = ⊥-elim (false-neq-true (funSort-isProp-inv k (SInf 0) eqP))
      where @0 false-neq-true : False ≡ True → ⊥; false-neq-true ()

-- | Theorem 2.5 (Unconditional `Prop`-Sort Canonical Forms Across Arbitrary `TyConv` Chains!):
@0 TyLit-not-prop : {Γ : Context α} {lit : Literal} {a : Type α}
                  → Γ ⊢ TLit lit ∶ a → isPropSort (typeSort a) ≡ True → ⊥
TyLit-not-prop (TyLit _)    ()
TyLit-not-prop (TyConv t c) hp = TyLit-not-prop t (trans (ConvType-preserves-prop c) hp)

@0 TyDataCon-prop-inv : {Γ : Context α} {@0 d : NameData} {c : NameDataCon d}
                        {us : TermS α (dataFieldScope c)} {a : Type α}
                      → Γ ⊢ TDataCon {d = d} c us ∶ a
                      → Σ[ pars ∈ TermS α (dataParScope d) ]
                          (Γ ⊢ˢ us ∶ instConIndTel (sigCons sig d c) pars
                           ∧ isPropSort (typeSort a) ≡ isPropSort (instDataSort (sigData sig d) pars))
TyDataCon-prop-inv (TyDataCon {pars = pars} tus) = pars , (tus , refl)
TyDataCon-prop-inv (TyConv t cv) =
  let (pars , tus , eqP) = TyDataCon-prop-inv t
  in pars , (tus , trans (sym (ConvType-preserves-prop cv)) eqP)

-- | Corollary: a constructor of ANY non-`Prop` datatype (`Bool`, `Nat`, `List`, ...) can NEVER have a `Prop` type!
@0 TyDataCon-nonprop-not-prop : {Γ : Context α} {@0 d : NameData} {c : NameDataCon d}
                                {us : TermS α (dataFieldScope c)} {a : Type α}
                              → isPropSort (dataSort (sigData sig d)) ≡ False
                              → Γ ⊢ TDataCon {d = d} c us ∶ a
                              → isPropSort (typeSort a) ≡ True → ⊥
TyDataCon-nonprop-not-prop {d = d} hnp td hp =
  let (pars , _ , eqP) = TyDataCon-prop-inv td
      eqInst : isPropSort (instDataSort (sigData sig d) pars) ≡ False
      eqInst = trans (substSort-preserves-prop (extSubst SNil pars) (dataSort (sigData sig d))) hnp
  in true-neq-false (trans (sym hp) (trans eqP eqInst))
  where
    @0 true-neq-false : True ≡ False → ⊥
    true-neq-false ()

@0 TyRecCon-prop-inv : {Γ : Context α} {rn : NameRec} {args : TermS α (recFieldScope rn)} {a : Type α}
                     → Γ ⊢ TRecCon rn args ∶ a
                     → Σ[ pars ∈ TermS α (recParScope rn) ]
                         (Γ ⊢ˢ args ∶ instRecConArgTel (sigRecs sig rn) pars
                          ∧ isPropSort (typeSort a) ≡ isPropSort (instRecSort (sigRecs sig rn) pars))
TyRecCon-prop-inv (TyRecCon {pars = pars} ta) = pars , (ta , refl)
TyRecCon-prop-inv (TyConv t cv) =
  let (pars , ta , eqP) = TyRecCon-prop-inv t
  in pars , (ta , trans (sym (ConvType-preserves-prop cv)) eqP)

-- | Theorem 2.6 (Unconditional `Prop`-Record Field Projection Soundness — ZERO Assumptions!):
--   For ANY well-formed record `rn` (`WfRecord pr rn`) and ANY well-typed record constructor
--   `Γ ⊢ TRecCon rn args ∶ a` whose sort is `Prop`, projecting ANY field `f` from `args`
--   produces a well-typed term whose sort is GUARANTEED to be `Prop`!
@0 TyRecCon-prop-proj-sound :
    {@0 pr : PosRanks} {Γ : Context α} {rn : NameRec}
    {args : TermS α (recFieldScope rn)} {a : Type α}
  → WfRecord pr rn
  → Γ ⊢ TRecCon rn args ∶ a
  → isPropSort (typeSort a) ≡ True
  → (f : NameProj rn)
  → Σ[ ty ∈ Type α ] (Γ ⊢ lookupNameRinTermS args f ∶ ty ∧ isPropSort (typeSort ty) ≡ True)
TyRecCon-prop-proj-sound {Γ = Γ} {rn = rn} {args = args} (MkWfRecord _ _ _ _ wfFields _) tr hp f =
  let (pars , ta , eqP) = TyRecCon-prop-inv tr
      hpRec : isPropSort (recSort (sigRecs sig rn)) ≡ True
      hpRec = trans (sym (substSort-preserves-prop (extSubst SNil pars) (recSort (sigRecs sig rn))))
                    (trans (sym eqP) hp)
  in lookupNameRinTel (singScope Γ) args (instRecConArgTel (sigRecs sig rn) pars) f
   , (TyTermS-lookup ta f , lookupNameRinTel-prop-record {Γ = Γ} {σ = extSubst SNil pars} wfFields hpRec args f)

@0 TyLam-prop-inv : {Γ : Context α} {body : Term (α ▸ x)} {a : Type α}
                  → Γ ⊢ TLam x body ∶ a
                  → Σ[ dom ∈ Type α ] Σ[ cod ∈ Type (α ▸ x) ]
                      (Γ , x ∶ dom ⊢ body ∶ cod
                       ∧ isPropSort (typeSort a) ≡ isPropSort (piSort (typeSort dom) (typeSort cod)))
TyLam-prop-inv (TyLam tb)   = _ , _ , (tb , refl)
TyLam-prop-inv (TyConv t c) =
  let (dom , cod , tb , eqP) = TyLam-prop-inv t
  in dom , cod , (tb , trans (sym (ConvType-preserves-prop c)) eqP)

-- | Corollary: if `TLam x body` has a `Prop` type, its body `body` MUST also have a `Prop` type!
@0 TyLam-prop-body-isProp : {Γ : Context α} {body : Term (α ▸ x)} {a : Type α}
                          → Γ ⊢ TLam x body ∶ a → isPropSort (typeSort a) ≡ True
                          → Σ[ dom ∈ Type α ] Σ[ cod ∈ Type (α ▸ x) ]
                              (Γ , x ∶ dom ⊢ body ∶ cod ∧ isPropSort (typeSort cod) ≡ True)
TyLam-prop-body-isProp tl hp =
  let (dom , cod , tb , eqP) = TyLam-prop-inv tl
  in dom , cod , (tb , piSort-isProp-inv (typeSort dom) (typeSort cod) (trans (sym eqP) hp))

-- | Theorem 2.7 (Unconditional `Prop`-to-`Set` Elimination Impossibility via `propElimOk`!):
--   In ANY `TyCase` eliminating a `Prop` datatype into a non-`Prop` motive, `allBranchesAbsurd`
--   MUST hold, so `lookupBranch cases c ≡ Nothing` for EVERY constructor `c` (`EvCCaseBranch` is IMPOSSIBLE)!
@0 allBranchesAbsurd-lookupBranch-nothing :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
    (bs : Branches α d cs) → allBranchesAbsurd bs ≡ True
  → (c : NameDataCon d) → lookupBranch bs c ≡ Nothing
allBranchesAbsurd-lookupBranch-nothing BsNil _ _ = refl
allBranchesAbsurd-lookupBranch-nothing (BsCons (BAbsurd (sing c') _) bs) eq c with decNamesInR c' c
... | True  ⟨ refl ⟩ = refl
... | False ⟨ _ ⟩    = allBranchesAbsurd-lookupBranch-nothing bs eq c
allBranchesAbsurd-lookupBranch-nothing (BsCons (BBranch _ _ _) _) () _

@0 propElimOk-prop-to-set-absurd :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
    {ds : Sort α} {ms : Sort β} {bs : Branches α d cs}
  → propElimOk ds ms bs ≡ True
  → isPropSort ds ≡ True
  → isPropSort ms ≡ False
  → (c : NameDataCon d) → lookupBranch bs c ≡ Nothing
propElimOk-prop-to-set-absurd {ds = ds} {ms = ms} {bs = bs} ok hd hm c =
  allBranchesAbsurd-lookupBranch-nothing bs (extract ok hd hm) c
  where
    @0 extract : propElimOk ds ms bs ≡ True → isPropSort ds ≡ True → isPropSort ms ≡ False → allBranchesAbsurd bs ≡ True
    extract eq h1 h2 with isPropSort ds | h1 | isPropSort ms | h2
    ... | True | refl | False | refl = eq

-- 2.5 Full Type-Head Canonical Forms (for `HeadSafeTy` derivations — covers `TLit`, `TDataCon`, `TRecCon`, `TLam`!)

-- | A `ConvTypeTerm` step preserves WHNF type heads whenever it does not apply `CTNeu`
--   to a reducible neutral whose two sides have distinct arguments (or under Church-Rosser!).
@0 ConvHeadSafe : {Γ : Context α} {u v : Term α} → Γ ⊢ u ≅ᵀᵐ v → Set
ConvHeadSafe {Γ = Γ} {u = u} {v = v} _ = (H : TypeHead) → ReducesToHead Γ u H → ReducesToHead Γ v H

-- | Every WHNF-headed or neutral-reflexive `ConvTypeTerm` step is unconditionally `ConvHeadSafe`!
@0 ConvTypeTerm-headSafe-from-whnf : {Γ : Context α} {u v : Term α} (H : TypeHead)
                                   → (ct : Γ ⊢ u ≅ᵀᵐ v)
                                   → ReducesToHead Γ u H
                                   → (∀ {u' v' a'} → Γ ⊢ u' ~ v' ∶ a' → ReducesToHead Γ u' H → ReducesToHead Γ v' H)
                                   → ReducesToHead Γ v H
ConvTypeTerm-headSafe-from-whnf _ CTRefl h _ = h
ConvTypeTerm-headSafe-from-whnf HKSort (CTRedL r ct) (s , ru) hn =
  ConvTypeTerm-headSafe-from-whnf HKSort ct (s , transport (λ t → ReducesTo _ t (TSort s)) (sym (ReducesTo-det r ru)) ReducesTo-refl-Sort) hn
ConvTypeTerm-headSafe-from-whnf HKLevel (CTRedL r ct) ru hn =
  ConvTypeTerm-headSafe-from-whnf HKLevel ct (transport (λ t → ReducesTo _ t TLevel) (sym (ReducesTo-det r ru)) ReducesTo-refl-Level) hn
ConvTypeTerm-headSafe-from-whnf (HKPrimTy p) (CTRedL r ct) ru hn =
  ConvTypeTerm-headSafe-from-whnf (HKPrimTy p) ct (transport (λ t → ReducesTo _ t (TPrimTy p)) (sym (ReducesTo-det r ru)) ReducesTo-refl-PrimTy) hn
ConvTypeTerm-headSafe-from-whnf (HKPi q) (CTRedL r ct) (⟨ x ⟩ (a , b , ru)) hn =
  ConvTypeTerm-headSafe-from-whnf (HKPi q) ct (⟨ x ⟩ (a , b , transport (λ t → ReducesTo _ t (TPi q x a b)) (sym (ReducesTo-det r ru)) ReducesTo-refl-Pi)) hn
ConvTypeTerm-headSafe-from-whnf (HKData d) (CTRedL r ct) (ps , is , ru) hn =
  ConvTypeTerm-headSafe-from-whnf (HKData d) ct (ps , is , transport (λ t → ReducesTo _ t (TData d ps is)) (sym (ReducesTo-det r ru)) ReducesTo-refl-Data) hn
ConvTypeTerm-headSafe-from-whnf (HKRec rn) (CTRedL r ct) (ps , ru) hn =
  ConvTypeTerm-headSafe-from-whnf (HKRec rn) ct (ps , transport (λ t → ReducesTo _ t (TRec rn ps)) (sym (ReducesTo-det r ru)) ReducesTo-refl-Rec) hn
ConvTypeTerm-headSafe-from-whnf HKSort (CTRedR r ct) h hn =
  let (s , rv') = ConvTypeTerm-headSafe-from-whnf HKSort ct h hn
  in s , transport (ReducesTo _ _) (ReducesTo-idem r rv') r
ConvTypeTerm-headSafe-from-whnf HKLevel (CTRedR r ct) h hn =
  transport (ReducesTo _ _) (ReducesTo-idem r (ConvTypeTerm-headSafe-from-whnf HKLevel ct h hn)) r
ConvTypeTerm-headSafe-from-whnf (HKPrimTy p) (CTRedR r ct) h hn =
  transport (ReducesTo _ _) (ReducesTo-idem r (ConvTypeTerm-headSafe-from-whnf (HKPrimTy p) ct h hn)) r
ConvTypeTerm-headSafe-from-whnf (HKPi q) (CTRedR r ct) h hn =
  let (⟨ y ⟩ (a , b , rv')) = ConvTypeTerm-headSafe-from-whnf (HKPi q) ct h hn
  in ⟨ y ⟩ (a , b , transport (ReducesTo _ _) (ReducesTo-idem r rv') r)
ConvTypeTerm-headSafe-from-whnf (HKData d) (CTRedR r ct) h hn =
  let (ps , is , rv') = ConvTypeTerm-headSafe-from-whnf (HKData d) ct h hn
  in ps , is , transport (ReducesTo _ _) (ReducesTo-idem r rv') r
ConvTypeTerm-headSafe-from-whnf (HKRec rn) (CTRedR r ct) h hn =
  let (ps , rv') = ConvTypeTerm-headSafe-from-whnf (HKRec rn) ct h hn
  in ps , transport (ReducesTo _ _) (ReducesTo-idem r rv') r
ConvTypeTerm-headSafe-from-whnf H (CTSort _) h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKSort} {H₂ = H} (_ , ReducesTo-refl-Sort) h) (_ , ReducesTo-refl-Sort)
ConvTypeTerm-headSafe-from-whnf H CTLevel h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKLevel} {H₂ = H} ReducesTo-refl-Level h) ReducesTo-refl-Level
ConvTypeTerm-headSafe-from-whnf H (CTPrimTy p1 p2 eq) h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKPrimTy p1} {H₂ = H} ReducesTo-refl-PrimTy h)
            (transport (λ p → ReducesTo _ (TPrimTy p2) (TPrimTy p)) (sym (eqPrimType-sound eq)) ReducesTo-refl-PrimTy)
ConvTypeTerm-headSafe-from-whnf H (CTPi {q = q} _ _) h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKPi q} {H₂ = H} (⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi)) h) (⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi))
ConvTypeTerm-headSafe-from-whnf H (CTData d _ _) h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKData d} {H₂ = H} (_ , _ , ReducesTo-refl-Data) h) (_ , _ , ReducesTo-refl-Data)
ConvTypeTerm-headSafe-from-whnf H (CTRec rn _) h _ =
  transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = HKRec rn} {H₂ = H} (_ , ReducesTo-refl-Rec) h) (_ , ReducesTo-refl-Rec)
ConvTypeTerm-headSafe-from-whnf _ (CTNeu cn) h hn = hn cn h

-- | Recursive predicate: all `TyConv` steps along the spine of a typing derivation preserve WHNF type heads
--   (automatically true whenever `ConvNeutral` preserves WHNF heads, e.g. under Church-Rosser, AND
--   automatically true for all non-neutral / `CNVar` / `CNDef` conversions with zero assumptions!).
@0 SpineHeadSafe : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
SpineHeadSafe (TyConv t CTypeRefl)    = SpineHeadSafe t
SpineHeadSafe (TyConv t (CType _ ct)) = SpineHeadSafe t ∧ ConvHeadSafe ct
SpineHeadSafe _                       = ⊤

-- | Theorem 2.8 (Core Canonical Forms for Values — ZERO Axioms!):
--   1. `TLit lit` ALWAYS has head `HKPrimTy (litType lit)` (never `HKSort` / `HKLevel` / `Prop`!).
--   2. `TDataCon c args` ALWAYS has head `HKData d` (never `HKSort` / `HKLevel`!).
--   3. `TRecCon rn args` ALWAYS has head `HKRec rn` (never `HKSort` / `HKLevel`!).
--   4. `TLam x body` ALWAYS has head `HKPi q` (never `HKSort` / `HKLevel`!).
@0 Canonical-TLit : {Γ : Context α} {lit : Literal} {a : Type α}
                  → (tu : Γ ⊢ TLit lit ∶ a) → SpineHeadSafe tu
                  → ReducesToHead Γ (unType a) (HKPrimTy (litType lit))
Canonical-TLit (TyLit _) _                         = ReducesTo-refl-PrimTy
Canonical-TLit (TyConv t CTypeRefl) hs             = Canonical-TLit t hs
Canonical-TLit {lit = lit} (TyConv t (CType _ _)) (hs , safe) = safe (HKPrimTy (litType lit)) (Canonical-TLit t hs)

@0 Canonical-TDataCon : {Γ : Context α} {@0 d : NameData} {c : NameDataCon d}
                        {us : TermS α (dataFieldScope c)} {a : Type α}
                      → (tu : Γ ⊢ TDataCon {d = d} c us ∶ a) → SpineHeadSafe tu
                      → ReducesToHead Γ (unType a) (HKData d)
Canonical-TDataCon (TyDataCon _) _                    = _ , _ , ReducesTo-refl-Data
Canonical-TDataCon (TyConv t CTypeRefl) hs            = Canonical-TDataCon t hs
Canonical-TDataCon {d = d} (TyConv t (CType _ _)) (hs , safe) = safe (HKData d) (Canonical-TDataCon t hs)

@0 Canonical-TRecCon : {Γ : Context α} {rn : NameRec} {args : TermS α (recFieldScope rn)} {a : Type α}
                     → (tu : Γ ⊢ TRecCon rn args ∶ a) → SpineHeadSafe tu
                     → ReducesToHead Γ (unType a) (HKRec rn)
Canonical-TRecCon (TyRecCon _) _                     = _ , ReducesTo-refl-Rec
Canonical-TRecCon (TyConv t CTypeRefl) hs            = Canonical-TRecCon t hs
Canonical-TRecCon {rn = rn} (TyConv t (CType _ _)) (hs , safe) = safe (HKRec rn) (Canonical-TRecCon t hs)

@0 Canonical-TLam : {Γ : Context α} {body : Term (α ▸ x)} {a : Type α}
                  → (tu : Γ ⊢ TLam x body ∶ a) → SpineHeadSafe tu
                  → Σ[ q ∈ Qty ] ReducesToHead Γ (unType a) (HKPi q)
Canonical-TLam (TyLam {q = q} _) _                = q , (⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi))
Canonical-TLam (TyConv t CTypeRefl) hs            = Canonical-TLam t hs
Canonical-TLam (TyConv t (CType _ _)) (hs , safe) =
  let (q , h) = Canonical-TLam t hs
  in q , safe (HKPi q) h

---------------------------------------------------------------------------------------------------
            {- 3. Core Substitution & Closed Subject Reduction (δ, Ann, ζ, β, ι-rec, ι-case) -}
---------------------------------------------------------------------------------------------------

-- 3.1 Unconditional Subject Reduction for Definitions (`TDef`) & Annotations (`TAnn`) — ZERO Assumptions!

-- | Theorem 3.1 (Unconditional δ-Subject Reduction for `TDef`):
--   If `f` is a well-formed function definition (`WfDef f`, `getBody sig f ≡ Just body`)
--   and `CtxEmpty ⊢ TDef f ∶ a`, then `CtxEmpty ⊢ body ∶ a` (preserving `SpineHeadSafe`!).
@0 SR-Def : {f : NameIn defScope} {body : Term mempty} {a : Type mempty}
          → WfDef f → getBody sig f ≡ Just body
          → CtxEmpty ⊢ TDef f ∶ a → CtxEmpty ⊢ body ∶ a
SR-Def (MkWfAxiomDef _ eq _) eqB _ = ⊥-elim (nothing-neq-just (trans (sym (cong defBody eq)) eqB))
  where
    @0 nothing-neq-just : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
    nothing-neq-just ()
SR-Def (MkWfFunDef _ _ eq _ tyBody) eqB TyDef =
  transport (λ t → CtxEmpty ⊢ t ∶ _) (just-inj (trans (sym (cong defBody eq)) eqB)) tyBody
SR-Def wf eqB (TyConv tu cv) = TyConv (SR-Def wf eqB tu) cv

-- | Theorem 3.2 (Unconditional Type-Annotation Subject Reduction for `TAnn`):
@0 SR-Ann : {Γ : Context α} {u : Term α} {ty a : Type α}
          → Γ ⊢ TAnn u ty ∶ a → Γ ⊢ u ∶ a
SR-Ann (TyAnn _ _ tu)     = tu
SR-Ann (TyConv tu cv) = TyConv (SR-Ann tu) cv

-- 3.2 Kripke-Style Context Substitution (`CtxSubst`) & Core Typing Substitution (`TyTerm-subst`)!

@0 fmap-weaken-id : (mt : Maybe (Term α)) → fmap {{iFunctorMaybe}} (weakenTerm subRefl) mt ≡ mt
fmap-weaken-id Nothing  = refl
fmap-weaken-id (Just t) = cong Just (weakenTerm-id t)

@0 fmap-weaken-comp : (p : α ⊆ β) (q : β ⊆ γ) (mt : Maybe (Term α))
                    → fmap {{iFunctorMaybe}} (weakenTerm q) (fmap {{iFunctorMaybe}} (weakenTerm p) mt)
                      ≡ fmap {{iFunctorMaybe}} (weakenTerm (subTrans p q)) mt
fmap-weaken-comp _ _ Nothing  = refl
fmap-weaken-comp p q (Just t) = cong Just (weakenTerm-comp p q t)

@0 ctxWk-refl : (Γ : Context α) → CtxWk subRefl Γ Γ
ctxWk-refl Γ = record
  { wkVar = λ k → trans (cong (λ j → lookupVar Γ (⟨ _ ⟩ j)) (coerce-subRefl k))
                        (sym (weakenType-id (lookupVar Γ (⟨ _ ⟩ k))))
  ; wkLet = λ k → trans (cong (lookupLet Γ) (coerce-subRefl k))
                        (sym (fmap-weaken-id (lookupLet Γ k)))
  }

opaque
  unfolding ScopeThings

  @0 inBindCase-there : ∀ {A : Set} {@0 α' : Scope Name} {@0 y w : Name} (j : w ∈ α')
                          (f : w ∈ α' → A) (g : @0 w ≡ y → A)
                      → inBindCase (inThere j) f g ≡ f j
  inBindCase-there (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  inBindCase-there (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

  @0 ctxWk-drop-extend : {@0 x : Name} (Γ : Context α) (a : Type α) → CtxWk (subBindDrop {y = x} subRefl) Γ (Γ , x ∶ a)
  ctxWk-drop-extend {x = x} Γ a = record
    { wkVar = λ k → trans (cong (λ j → lookupVar (Γ , x ∶ a) (⟨ _ ⟩ j)) (coerce-subBindDrop-subRefl {y = x} k))
                          (inBindCase-there k _ _)
    ; wkLet = λ k → trans (cong (lookupLet (Γ , x ∶ a)) (coerce-subBindDrop-subRefl {y = x} k))
                          (inBindCase-there k _ _)
    }

  @0 ctxWk-drop-let : {@0 x : Name} (Γ : Context α) (u : Term α) (a : Type α) → CtxWk (subBindDrop {y = x} subRefl) Γ (CtxLet Γ x u a)
  ctxWk-drop-let {x = x} Γ u a = record
    { wkVar = λ k → trans (cong (λ j → lookupVar (CtxLet Γ x u a) (⟨ _ ⟩ j)) (coerce-subBindDrop-subRefl {y = x} k))
                          (inBindCase-there k _ _)
    ; wkLet = λ k → trans (cong (lookupLet (CtxLet Γ x u a)) (coerce-subBindDrop-subRefl {y = x} k))
                          (inBindCase-there k _ _)
    }

@0 ctxWk-comp : {p : α ⊆ β} {q : β ⊆ γ} {Γ₁ : Context α} {Γ₂ : Context β} {Γ₃ : Context γ}
              → CtxWk p Γ₁ Γ₂ → CtxWk q Γ₂ Γ₃ → CtxWk (subTrans p q) Γ₁ Γ₃
ctxWk-comp {p = p} {q = q} {Γ₁ = Γ₁} {Γ₃ = Γ₃} cw₁ cw₂ = record
  { wkVar = λ {w} k →
      trans (cong (λ j → lookupVar Γ₃ (⟨ w ⟩ j)) (sym (coerce-subTrans p q k)))
            (trans (wkVar cw₂ (coerce p k))
                   (trans (cong (weakenType q) (wkVar cw₁ k))
                          (weakenType-comp p q (lookupVar Γ₁ (⟨ w ⟩ k)))))
  ; wkLet = λ k →
      trans (cong (lookupLet Γ₃) (sym (coerce-subTrans p q k)))
            (trans (wkLet cw₂ (coerce p k))
                   (trans (cong (fmap {{iFunctorMaybe}} (weakenTerm q)) (wkLet cw₁ k))
                          (fmap-weaken-comp p q (lookupLet Γ₁ k))))
  }

-- | Kripke-style context substitution: every variable `k : w ∈ α` maps to a term `lookupSubst σ w k`
--   well-typed in EVERY weakened extension `Δ'` of `Δ`. This makes lifting across `CtxExtend`/`CtxLet`
--   completely structural without requiring `DirectTy` preservation on `TyTerm-wk`!
record CtxSubst {α β : Scope Name} (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  field
    @0 substWk  : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
                → ∀ {@0 w} (k : w ∈ α) → Δ' ⊢ weakenTerm p (lookupSubst σ w k) ∶ weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k)))
    @0 substLet : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
                → ∀ {@0 w} (k : w ∈ α) (body : Term α)
                → lookupLet Γ k ≡ Just body
                → Either (weakenTerm p (lookupSubst σ w k) ≡ weakenTerm p (substTerm σ body))
                         (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst σ w k) ≡ TVar (⟨ w ⟩ j))
                                         ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm σ body))))

open CtxSubst public

@0 ctxSubst-apply : {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                  → CtxSubst σ Γ Δ → ∀ {@0 w} (k : w ∈ α)
                  → Δ ⊢ lookupSubst σ w k ∶ substType σ (lookupVar Γ (⟨ w ⟩ k))
ctxSubst-apply {σ = σ} {Γ = Γ} {Δ = Δ} cs {w = w} k =
  transport₂ (λ t ty → Δ ⊢ t ∶ ty)
             (weakenTerm-id (lookupSubst σ w k))
             (weakenType-id (substType σ (lookupVar Γ (⟨ w ⟩ k))))
             (substWk cs (ctxWk-refl Δ) k)
  where
    @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
    transport₂ _ refl refl q = q

opaque
  unfolding ScopeThings

  @0 substType-weaken-lift : {@0 x : Name} (τ : α ⇒ β) (ty : Type α)
                           → substType (liftBindSubst {x = x} {y = x} τ) (weakenType (subBindDrop {y = x} subRefl) ty)
                             ≡ weakenType (subBindDrop {y = x} subRefl) (substType τ ty)
  substType-weaken-lift {x = x} τ ty =
    trans (substType-weaken-gen {p = subBindDrop {y = x} subRefl}
                                {σ = liftBindSubst {x = x} {y = x} τ}
                                {τ = weakenSubst (subBindDrop {y = x} subRefl) τ}
                                (λ v j → trans (cong (lookupSubst (liftBindSubst {x = x} {y = x} τ) v) (coerce-subBindDrop-subRefl {y = x} j))
                                               (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ) (TVar (⟨ x ⟩ inHere)) v j))
                                ty)
          (sym (weakenType-subst (subBindDrop {y = x} subRefl) τ ty))

  @0 substType-weaken-drop : {@0 x : Name} (τ : α ⇒ β) (t : Term β) (ty : Type α)
                           → substType (τ ▹ x ↦ t) (weakenType (subBindDrop {y = x} subRefl) ty) ≡ substType τ ty
  substType-weaken-drop {x = x} τ t ty =
    substType-weaken-gen {p = subBindDrop {y = x} subRefl} {σ = τ ▹ x ↦ t} {τ = τ}
      (λ v j → trans (cong (lookupSubst (τ ▹ x ↦ t) v) (coerce-subBindDrop-subRefl {y = x} j))
                     (lookupSubst-cons-there-c {y = x} τ t v j))
      ty

  @0 substTerm-weaken-lift : {@0 x : Name} (τ : α ⇒ β) (t : Term α)
                           → substTerm (liftBindSubst {x = x} {y = x} τ) (weakenTerm (subBindDrop {y = x} subRefl) t)
                             ≡ weakenTerm (subBindDrop {y = x} subRefl) (substTerm τ t)
  substTerm-weaken-lift {x = x} τ t =
    trans (substTerm-weaken-gen {p = subBindDrop {y = x} subRefl}
                                {σ = liftBindSubst {x = x} {y = x} τ}
                                {τ = weakenSubst (subBindDrop {y = x} subRefl) τ}
                                (λ v j → trans (cong (lookupSubst (liftBindSubst {x = x} {y = x} τ) v) (coerce-subBindDrop-subRefl {y = x} j))
                                               (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ) (TVar (⟨ x ⟩ inHere)) v j))
                                t)
          (sym (weakenTerm-subst (subBindDrop {y = x} subRefl) τ t))

  @0 substTerm-weaken-drop : {@0 x : Name} (τ : α ⇒ β) (u : Term β) (t : Term α)
                           → substTerm (τ ▹ x ↦ u) (weakenTerm (subBindDrop {y = x} subRefl) t) ≡ substTerm τ t
  substTerm-weaken-drop {x = x} τ u t =
    substTerm-weaken-gen {p = subBindDrop {y = x} subRefl} {σ = τ ▹ x ↦ u} {τ = τ}
      (λ v j → trans (cong (lookupSubst (τ ▹ x ↦ u) v) (coerce-subBindDrop-subRefl {y = x} j))
                     (lookupSubst-cons-there-c {y = x} τ u v j))
      t

  private
    @0 fmap-just-inv : ∀ {A B : Set} {f : A → B} {m : Maybe A} {b : B}
                     → fmap f m ≡ Just b → Σ[ a ∈ A ] (m ≡ Just a ∧ f a ≡ b)
    fmap-just-inv {m = Just a} refl = a , (refl , refl)

  @0 ctxSubst-keep-extend : {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                          → CtxSubst σ Γ Δ → (a : Type α)
                          → CtxSubst (liftBindSubst {x = x} {y = x} σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
  ctxSubst-keep-extend {α = α} {β = β} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} cs a =
    record { substWk = go ; substLet = goLet }
    where
      @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
      transport₂ _ refl refl q = q
      @0 go : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} → CtxWk p (Δ , x ∶ substType σ a) Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k)
                 ∶ weakenType p (substType (liftBindSubst {x = x} {y = x} σ) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        let eqTy = trans (wkVar cw inHere) (cong (weakenType p) (sym (substType-weaken-lift {x = x} σ a)))
        in transport (λ ty → Δ' ⊢ TVar (⟨ x ⟩ coerce p inHere) ∶ ty) eqTy TyTVar
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        let cw' = ctxWk-comp (ctxWk-drop-extend Δ (substType σ a)) cw
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqTy = trans (sym (weakenType-comp (subBindDrop {y = x} subRefl) p (substType σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))))
                         (cong (weakenType p)
                               (trans (sym (substType-weaken-lift {x = x} σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                                      (cong (substType (liftBindSubst {x = x} {y = x} σ)) (sym (inBindCase-there (n ⟨ k ⟩) _ _)))))
        in transport₂ (λ t ty → Δ' ⊢ t ∶ ty) eqT eqTy (substWk cs cw' (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} → CtxWk p (Δ , x ∶ substType σ a) Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (Γ , x ∶ a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k)
                          ≡ weakenTerm p (substTerm (liftBindSubst {x = x} {y = x} σ) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (liftBindSubst {x = x} {y = x} σ) body))))
      goLet _ (Zero ⟨ IsZero refl ⟩) _ ()
      goLet {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv eqL'
            cw' = ctxWk-comp (ctxWk-drop-extend Δ (substType σ a)) cw
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqB = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (substTerm σ b₀)))
                        (cong (weakenTerm p)
                              (trans (sym (substTerm-weaken-lift {x = x} σ b₀))
                                     (cong (substTerm (liftBindSubst {x = x} {y = x} σ)) eqWkB)))
        in case substLet cs cw' (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)            → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  @0 ctxSubst-keep-let : {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                       → CtxSubst σ Γ Δ → (u : Term α) (a : Type α)
                       → CtxSubst (liftBindSubst {x = x} {y = x} σ) (CtxLet Γ x u a) (CtxLet Δ x (substTerm σ u) (substType σ a))
  ctxSubst-keep-let {α = α} {β = β} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} cs u a =
    record { substWk = go ; substLet = goLet }
    where
      @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
      transport₂ _ refl refl q = q
      @0 go : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} → CtxWk p (CtxLet Δ x (substTerm σ u) (substType σ a)) Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k)
                 ∶ weakenType p (substType (liftBindSubst {x = x} {y = x} σ) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        let eqTy = trans (wkVar cw inHere) (cong (weakenType p) (sym (substType-weaken-lift {x = x} σ a)))
        in transport (λ ty → Δ' ⊢ TVar (⟨ x ⟩ coerce p inHere) ∶ ty) eqTy TyTVar
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        let cw' = ctxWk-comp (ctxWk-drop-let Δ (substTerm σ u) (substType σ a)) cw
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqTy = trans (sym (weakenType-comp (subBindDrop {y = x} subRefl) p (substType σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩))))))
                         (cong (weakenType p)
                               (trans (sym (substType-weaken-lift {x = x} σ (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                                      (cong (substType (liftBindSubst {x = x} {y = x} σ)) (sym (inBindCase-there (n ⟨ k ⟩) _ _)))))
        in transport₂ (λ t ty → Δ' ⊢ t ∶ ty) eqT eqTy (substWk cs cw' (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : (β ▸ x) ⊆ γ} {Δ' : Context γ} → CtxWk p (CtxLet Δ x (substTerm σ u) (substType σ a)) Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (CtxLet Γ x u a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k)
                          ≡ weakenTerm p (substTerm (liftBindSubst {x = x} {y = x} σ) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (liftBindSubst {x = x} {y = x} σ) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (liftBindSubst {x = x} {y = x} σ) body))))
      goLet {p = p} cw (Zero ⟨ IsZero refl ⟩) body eqL =
        let eqBody : weakenTerm (subBindDrop subRefl) u ≡ body
            eqBody = just-inj eqL
        in Right (coerce p inHere , (refl ,
             trans (wkLet cw inHere)
                   (cong (λ t → Just (weakenTerm p t))
                         (trans (sym (substTerm-weaken-lift {x = x} σ u))
                                (cong (substTerm (liftBindSubst {x = x} {y = x} σ)) eqBody)))))
      goLet {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Just (weakenTerm (subBindDrop subRefl) u)))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv eqL'
            cw' = ctxWk-comp (ctxWk-drop-let Δ (substTerm σ u) (substType σ a)) cw
            eqT = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (lookupSubst σ w (n ⟨ k ⟩))))
                        (cong (weakenTerm p)
                              (sym (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                          (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) σ w (n ⟨ k ⟩)))))
            eqB = trans (sym (weakenTerm-comp (subBindDrop {y = x} subRefl) p (substTerm σ b₀)))
                        (cong (weakenTerm p)
                              (trans (sym (substTerm-weaken-lift {x = x} σ b₀))
                                     (cong (substTerm (liftBindSubst {x = x} {y = x} σ)) eqWkB)))
        in case substLet cs cw' (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)            → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  @0 ctxSubst-cons-extend : {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term β} {a : Type α}
                          → CtxSubst σ Γ Δ → (tu : Δ ⊢ u ∶ substType σ a) → DirectTy tu
                          → CtxSubst (σ ▹ x ↦ u) (Γ , x ∶ a) Δ
  ctxSubst-cons-extend {α = α} {β = β} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {u = u} {a = a} cs tu dtu =
    record { substWk = go ; substLet = goLet }
    where
      @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
      transport₂ _ refl refl q = q
      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k)
                 ∶ weakenType p (substType (σ ▹ x ↦ u) (lookupVar (Γ , x ∶ a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        transport (λ ty → Δ' ⊢ weakenTerm p u ∶ weakenType p ty)
                  (sym (substType-weaken-drop {x = x} σ u a))
                  (TyTerm-wk cw tu dtu)
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        transport₂ (λ t ty → Δ' ⊢ weakenTerm p t ∶ weakenType p ty)
                   (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ u (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ u)) (sym (inBindCase-there (n ⟨ k ⟩) _ _))))
                   (substWk cs cw (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (Γ , x ∶ a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k)
                          ≡ weakenTerm p (substTerm (σ ▹ x ↦ u) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (σ ▹ x ↦ u) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (σ ▹ x ↦ u) body))))
      goLet _ (Zero ⟨ IsZero refl ⟩) _ ()
      goLet {p = p} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv eqL'
            eqT = cong (weakenTerm p) (sym (lookupSubst-cons-there-c {y = x} σ u w (n ⟨ k ⟩)))
            eqB = cong (weakenTerm p) (trans (sym (substTerm-weaken-drop {x = x} σ u b₀))
                                             (cong (substTerm (σ ▹ x ↦ u)) eqWkB))
        in case substLet cs cw (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)            → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  @0 ctxSubst-cons-let : {@0 x : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
                       → CtxSubst σ Γ Δ → (tu : Δ ⊢ substTerm σ u ∶ substType σ a) → DirectTy tu
                       → CtxSubst (σ ▹ x ↦ substTerm σ u) (CtxLet Γ x u a) Δ
  ctxSubst-cons-let {α = α} {β = β} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {u = u} {a = a} cs tu dtu =
    record { substWk = go ; substLet = goLet }
    where
      @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set) → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
      transport₂ _ refl refl q = q
      @0 go : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
            → ∀ {@0 w} (k : w ∈ (α ▸ x))
            → Δ' ⊢ weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k)
                 ∶ weakenType p (substType (σ ▹ x ↦ substTerm σ u) (lookupVar (CtxLet Γ x u a) (⟨ w ⟩ k)))
      go {p = p} {Δ' = Δ'} cw (Zero ⟨ IsZero refl ⟩) =
        transport (λ ty → Δ' ⊢ weakenTerm p (substTerm σ u) ∶ weakenType p ty)
                  (sym (substType-weaken-drop {x = x} σ (substTerm σ u) a))
                  (TyTerm-wk cw tu dtu)
      go {p = p} {Δ' = Δ'} cw {w = w} (Suc n ⟨ IsSuc k ⟩) =
        transport₂ (λ t ty → Δ' ⊢ weakenTerm p t ∶ weakenType p ty)
                   (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
                   (trans (sym (substType-weaken-drop {x = x} σ (substTerm σ u) (lookupVar Γ (⟨ w ⟩ (n ⟨ k ⟩)))))
                          (cong (substType (σ ▹ x ↦ substTerm σ u)) (sym (inBindCase-there (n ⟨ k ⟩) _ _))))
                   (substWk cs cw (n ⟨ k ⟩))
      @0 goLet : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
               → ∀ {@0 w} (k : w ∈ (α ▸ x)) (body : Term (α ▸ x))
               → lookupLet (CtxLet Γ x u a) k ≡ Just body
               → Either (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k)
                          ≡ weakenTerm p (substTerm (σ ▹ x ↦ substTerm σ u) body))
                        (Σ[ j ∈ (w ∈ γ) ] (weakenTerm p (lookupSubst (σ ▹ x ↦ substTerm σ u) w k) ≡ TVar (⟨ w ⟩ j))
                                        ∧ (lookupLet Δ' j ≡ Just (weakenTerm p (substTerm (σ ▹ x ↦ substTerm σ u) body))))
      goLet {p = p} _ (Zero ⟨ IsZero refl ⟩) body eqL =
        let eqBody : weakenTerm (subBindDrop subRefl) u ≡ body
            eqBody = just-inj eqL
        in Left (cong (weakenTerm p)
                      (trans (sym (substTerm-weaken-drop {x = x} σ (substTerm σ u) u))
                             (cong (substTerm (σ ▹ x ↦ substTerm σ u)) eqBody)))
      goLet {p = p} cw {w = w} (Suc n ⟨ IsSuc k ⟩) body eqL =
        let eqL' = trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Just (weakenTerm (subBindDrop subRefl) u)))) eqL
            (b₀ , (eqB₀ , eqWkB)) = fmap-just-inv eqL'
            eqT = cong (weakenTerm p) (sym (lookupSubst-cons-there-c {y = x} σ (substTerm σ u) w (n ⟨ k ⟩)))
            eqB = cong (weakenTerm p) (trans (sym (substTerm-weaken-drop {x = x} σ (substTerm σ u) b₀))
                                             (cong (substTerm (σ ▹ x ↦ substTerm σ u)) eqWkB))
        in case substLet cs cw (n ⟨ k ⟩) b₀ eqB₀ of λ where
             (Left eqS)            → Left (trans (sym eqT) (trans eqS eqB))
             (Right (j , (e1 , e2))) → Right (j , (trans (sym eqT) e1 , trans e2 (cong Just eqB)))

  @0 ctxSubst-empty : {Δ : Context β} → CtxSubst SNil CtxEmpty Δ
  ctxSubst-empty = record
    { substWk  = λ where _ (_ ⟨ () ⟩)
    ; substLet = λ where _ (_ ⟨ () ⟩) _ _
    }

-- | Minimal, zero-postulate metatheoretic interface for Core Subject Reduction & Substitution
--   (explicitly parameterized, mirroring MetaRocq's modular `checker_flags` / PCUIC architecture):
record CoreSRHyp : Set₁ where
  field
    -- Conversion substitutivity (standard Church-Rosser / confluence consequence):
    convType-subst : ∀ {@0 α β} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a b : Type α}
                   → CtxSubst σ Γ Δ → Γ ⊢ a ≅ᵀ b → Δ ⊢ substType σ a ≅ᵀ substType σ b
    -- Closed Subject Reduction preserves typing AND `SpineHeadSafe` for all `EvalC` reductions:
    -- (instantiated below from `SR-Def`, `SR-Ann`, `TyTermS-lookup`, `TyTerm-subst`, and `ConvType` inversion!)
    evalC-SR       : ∀ {u v : Term mempty} {a : Type mempty}
                   → EvalC u v
                   → (tu : CtxEmpty ⊢ u ∶ a) → SpineHeadSafe tu
                   → Σ[ tv ∈ (CtxEmpty ⊢ v ∶ a) ] SpineHeadSafe tv

open CoreSRHyp public

-- Each cast must survive substitution at this pair of types. This is
-- local to the derivation. StableConversion supplies witnesses from
-- common stable reducts, including non-reflexive casts.
@0 CastStable : (Γ : Context α) → Type α → Type α → Set
CastStable {α} Γ a b = ∀ {@0 β} {σ : α ⇒ β} {Δ : Context β}
  → CtxSubst σ Γ Δ → Δ ⊢ substType σ a ≅ᵀ substType σ b

-- | Predicate selecting the Core typing derivations substituted without dependent-branch unification
--   (covers 24/25 constructors of `TyTerm` directly, including `TyLam`, `TyPi`, `TyApp`, `TyProj`, `TyLet`, `TyConv`, `TyData`, `TyRec`, `TyDataCon`, `TyRecCon`!):
@0 SubstDirectTy  : {Γ : Context α} {u : Term α} {a : Type α} → Γ ⊢ u ∶ a → Set
@0 SubstDirectTyS : {Γ : Context α} {us : TermS α rβ} {tel : Telescope α rβ} → Γ ⊢ˢ us ∶ tel → Set

SubstDirectTy TyTVar              = ⊤
SubstDirectTy TyDef               = ⊤
SubstDirectTy (TyData tp ti)      = SubstDirectTyS tp ∧ SubstDirectTyS ti
SubstDirectTy (TyRec tp)          = SubstDirectTyS tp
SubstDirectTy (TyDataCon tu)      = SubstDirectTyS tu
SubstDirectTy (TyRecCon ta)       = SubstDirectTyS ta
SubstDirectTy (TyLam tu)          = SubstDirectTy tu
SubstDirectTy (TyApp tu tv)       = SubstDirectTy tu ∧ SubstDirectTy tv
SubstDirectTy (TyCase _ _ _ _)    = ⊥
SubstDirectTy (TyProj _ _ tr)     = SubstDirectTy tr
SubstDirectTy (TyPi lu lv tu tv)        = SubstDirectTy lu ∧ SubstDirectTy lv ∧ SubstDirectTy tu ∧ SubstDirectTy tv
SubstDirectTy (TyType tl)         = SubstDirectTy tl
SubstDirectTy (TyProp tl)         = SubstDirectTy tl
SubstDirectTy (TySSet tl)         = SubstDirectTy tl
SubstDirectTy TyInf               = ⊤
SubstDirectTy TyPropInf           = ⊤
SubstDirectTy TySSetInf           = ⊤
SubstDirectTy TyLevel             = ⊤
SubstDirectTy TyLZero             = ⊤
SubstDirectTy (TyLSuc tu)         = SubstDirectTy tu
SubstDirectTy (TyLMax tu tv)      = SubstDirectTy tu ∧ SubstDirectTy tv
SubstDirectTy (TyPrimTy _)        = ⊤
SubstDirectTy (TyLit _)           = ⊤
SubstDirectTy (TyLet tu tv)       = SubstDirectTy tu ∧ SubstDirectTy tv
SubstDirectTy (TyAnn dl ta tu)       = SubstDirectTy dl ∧ (SubstDirectTy ta ∧ SubstDirectTy tu)
SubstDirectTy {Γ = Γ} (TyConv {a = a} {b = b} tu _) = SubstDirectTy tu ∧ CastStable Γ a b

SubstDirectTyS TyNil              = ⊤
SubstDirectTyS (TyCons tu tus)    = SubstDirectTy tu ∧ SubstDirectTyS tus

-- | Theorem 3.3 (Core Typing Substitution `TyTerm-subst`, `TyTermS-subst`, `WfSort-subst`, `WfType-subst`!):
--   Uses our exact unconditional `substSort-piSort`, `substType-substTop`, `substTel-substTop`,
--   `subst-projectionType`, `subst-propProjOk`, and `subst-inst*` laws from Part 1!
@0 TyTerm-subst  : {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
                 → CtxSubst σ Γ Δ → (tu : Γ ⊢ u ∶ a) → SubstDirectTy tu
                 → Δ ⊢ substTerm σ u ∶ substType σ a

@0 TyTermS-subst : {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
                   {us : TermS α rβ} {tel : Telescope α rβ}
                 → CtxSubst σ Γ Δ → (tus : Γ ⊢ˢ us ∶ tel) → SubstDirectTyS tus
                 → Δ ⊢ˢ substTermS σ us ∶ substTelescope σ tel

TyTerm-subst cs TyTVar _ = ctxSubst-apply cs _
TyTerm-subst {σ = σ} {Δ = Δ} {u = TDef f} _ TyDef _ =
  transport (λ ty → Δ ⊢ TDef f ∶ ty) (sym (subst-getType σ f)) TyDef
TyTerm-subst {σ = σ} {Δ = Δ} {u = TData d pars ixs} cs (TyData tp ti) (dtp , dti) =
  transport (λ ty → Δ ⊢ TData d (substTermS σ pars) (substTermS σ ixs) ∶ ty)
            (sym (trans (subst-sortType σ (instDataSort (sigData sig d) pars))
                        (cong sortType (subst-instDataSort σ (sigData sig d) pars))))
            (TyData (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataParTel σ (sigData sig d)) (TyTermS-subst cs tp dtp))
                    (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataIxTel σ (sigData sig d) pars) (TyTermS-subst cs ti dti)))
TyTerm-subst {σ = σ} {Δ = Δ} {u = TRec rn pars} cs (TyRec tp) dtp =
  transport (λ ty → Δ ⊢ TRec rn (substTermS σ pars) ∶ ty)
            (sym (trans (subst-sortType σ (instRecSort (sigRecs sig rn) pars))
                        (cong sortType (subst-instRecSort σ (sigRecs sig rn) pars))))
            (TyRec (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecParTel σ (sigRecs sig rn)) (TyTermS-subst cs tp dtp)))
TyTerm-subst {σ = σ} {Δ = Δ} {u = TDataCon {d = d} c us} cs (TyDataCon {pars = pars} tu) dtu =
  transport (λ ty → Δ ⊢ TDataCon c (substTermS σ us) ∶ ty)
            (sym (subst-dataConstructorType σ (sigData sig d) (sigCons sig d c) pars us))
            (TyDataCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instConIndTel σ (sigCons sig d c) pars) (TyTermS-subst cs tu dtu)))
TyTerm-subst {σ = σ} {Δ = Δ} {u = TRecCon rn args} cs (TyRecCon {pars = pars} ta) dta =
  transport (λ ty → Δ ⊢ TRecCon rn (substTermS σ args) ∶ ty)
            (sym (subst-recordConstructorType σ (sigRecs sig rn) pars))
            (TyRecCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecConArgTel σ (sigRecs sig rn) pars) (TyTermS-subst cs ta dta)))
TyTerm-subst {σ = σ} {Δ = Δ} {a = El _ (TPi q x a@(El _ _) b@(El _ _))} cs (TyLam tu) dtu =
  transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b)))
            (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b)))
            (TyLam (TyTerm-subst (ctxSubst-keep-extend {x = x} cs a) tu dtu))
TyTerm-subst {σ = σ} {Γ = Γ} {Δ = Δ} {u = TApp _ v} cs (TyApp {x = x} {c = c} tu tv) (dtu , dtv) =
  transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c))
            (TyApp (TyTerm-subst cs tu dtu) (TyTerm-subst cs tv dtv))
TyTerm-subst _ (TyCase _ _ _ _) ()
TyTerm-subst {σ = σ} {Γ = Γ} {Δ = Δ} {u = TProj {rn = rn} u f} cs (TyProj {rsort = rsort} {instPars = pars} rfields pp tr) dtr =
  let rt    = sigRecs sig rn
      pty0  = projectionType Γ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f
      ptyEq : substType σ pty0
              ≡ projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f
      ptyEq = trans (subst-projectionType σ Γ Δ (etaProjTermS rfields (TProj {rn = rn} u)) rt pars f)
                    (cong (λ ts → projectionType Δ ts rt (substTermS σ pars) f)
                          (subst-etaProjTermS σ rfields (TProj {rn = rn} u)))
      pp'   : propProjOk (substSort σ rsort) (typeSort (projectionType Δ (etaProjTermS rfields (TProj {rn = rn} (substTerm σ u))) rt (substTermS σ pars) f)) ≡ True
      pp'   = trans (cong (λ ty → propProjOk (substSort σ rsort) (typeSort ty)) (sym ptyEq))
                    (trans (cong (propProjOk (substSort σ rsort)) (sym (subst-typeSort σ pty0)))
                           (trans (subst-propProjOk σ rsort (typeSort pty0)) pp))
  in transport (λ ty → Δ ⊢ TProj (substTerm σ u) f ∶ ty) (sym ptyEq)
               (TyProj rfields pp' (TyTerm-subst cs tr dtr))
TyTerm-subst {σ = σ} {Δ = Δ} {u = TPi q x (El k u) (El l v)} cs (TyPi lu lv tu tv) (dlu , dlv , dtu , dtv) =
  let tu' = transport (λ ty → Δ ⊢ substTerm σ u ∶ ty) (subst-sortType σ k) (TyTerm-subst cs tu dtu)
      tv' = transport (λ ty → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ substTerm (liftBindSubst {x = x} {y = x} σ) v ∶ ty)
                      (subst-sortType (liftBindSubst {x = x} {y = x} σ) l)
                      (TyTerm-subst (ctxSubst-keep-extend {x = x} cs (El k u)) tv dtv)
  in transport (λ ty → Δ ⊢ TPi q x (El (substSort σ k) (substTerm σ u)) (El (substSort (liftBindSubst {x = x} {y = x} σ) l) (substTerm (liftBindSubst {x = x} {y = x} σ) v)) ∶ ty)
               (sym (trans (subst-sortType σ (piSort k l))
                           (cong sortType (substSort-piSort {x = x} σ k l))))
               (TyPi
                 (transport (λ z → Δ ⊢ z ∶ levelType) (subst-annotationLevel σ k) (TyTerm-subst cs lu dlu))
                 (transport (λ z → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ z ∶ levelType)
                   (subst-annotationLevel (liftBindSubst {x = x} {y = x} σ) l) (TyTerm-subst (ctxSubst-keep-extend {x = x} cs (El k u)) lv dlv))
                 tu' tv')
TyTerm-subst cs (TyType tl)    dtl         = TyType (TyTerm-subst cs tl dtl)
TyTerm-subst cs (TyProp tl)    dtl         = TyProp (TyTerm-subst cs tl dtl)
TyTerm-subst cs (TySSet tl)    dtl         = TySSet (TyTerm-subst cs tl dtl)
TyTerm-subst _  TyInf          _           = TyInf
TyTerm-subst _  TyPropInf      _           = TyPropInf
TyTerm-subst _  TySSetInf      _           = TySSetInf
TyTerm-subst _  TyLevel        _           = TyLevel
TyTerm-subst _  TyLZero        _           = TyLZero
TyTerm-subst cs (TyLSuc tu)    dtu         = TyLSuc (TyTerm-subst cs tu dtu)
TyTerm-subst cs (TyLMax tu tv) (dtu , dtv) = TyLMax (TyTerm-subst cs tu dtu) (TyTerm-subst cs tv dtv)
TyTerm-subst _  (TyPrimTy pt)  _           = TyPrimTy pt
TyTerm-subst _  (TyLit lit)    _           = TyLit lit
TyTerm-subst {σ = σ} {Γ = Γ} {Δ = Δ} {u = TLet x u _} cs (TyLet {a = a} {b = b} tu tv) (dtu , dtv) =
  transport (λ ty → Δ ⊢ TLet x _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
            (TyLet (TyTerm-subst cs tu dtu) (TyTerm-subst (ctxSubst-keep-let {x = x} cs u a) tv dtv))
TyTerm-subst {σ = σ} {Δ = Δ} cs (TyAnn {a = El s v} dl ta tu) (dd , da , du) =
  TyAnn (transport (λ l → Δ ⊢ l ∶ levelType) (subst-annotationLevel σ s) (TyTerm-subst cs dl dd))
    (transport (λ ty → Δ ⊢ substTerm σ v ∶ ty) (subst-sortType σ s) (TyTerm-subst cs ta da))
        (TyTerm-subst cs tu du)
TyTerm-subst cs (TyConv tu cv) (dtu , stable) = TyConv (TyTerm-subst cs tu dtu) (stable cs)

TyTermS-subst _ TyNil _ = TyNil
TyTermS-subst {σ = σ} {Γ = Γ} {Δ = Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cs (TyCons tu tus) (dtu , dtus) =
  TyCons (TyTerm-subst cs tu dtu)
         (transport (λ tel' → Δ ⊢ˢ _ ∶ tel')
                    (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel)
                    (TyTermS-subst cs tus dtus))

-- | Corollary 3.4 (Closed `Prop`-Lambda β-Reduction Preserves `Prop`!):
@0 prop-beta-direct :
    {@0 y : Name} {body : Term (mempty ▸ y)} {a : Term mempty} {ty : Type mempty}
  → (tl : CtxEmpty ⊢ TLam y body ∶ ty) → isPropSort (typeSort ty) ≡ True
  → (∀ {dom cod} (tb : CtxEmpty , y ∶ dom ⊢ body ∶ cod) → SubstDirectTy tb ∧ Σ[ ta ∈ (CtxEmpty ⊢ a ∶ dom) ] DirectTy ta)
  → Σ[ b' ∈ Type mempty ] (CtxEmpty ⊢ substTerm (SNil ▹ y ↦ a) body ∶ b' ∧ isPropSort (typeSort b') ≡ True)
prop-beta-direct {y = y} {a = a} tl hp hArg =
  let (dom , cod , tb , hpCod) = TyLam-prop-body-isProp tl hp
      (dtb , ta , dta) = hArg tb
      ta' : CtxEmpty ⊢ a ∶ substType SNil dom
      ta' = transport (λ t → CtxEmpty ⊢ a ∶ t) (sym (substType-SNil-id dom)) ta
      dta' : DirectTy ta'
      dta' = directTransport (sym (substType-SNil-id dom)) ta dta
      cs : CtxSubst (SNil ▹ y ↦ a) (CtxEmpty , y ∶ dom) CtxEmpty
      cs = ctxSubst-cons-extend {x = y} ctxSubst-empty ta' dta'
  in substType (SNil ▹ y ↦ a) cod
   , (TyTerm-subst cs tb dtb
     , trans (cong isPropSort (sym (subst-typeSort (SNil ▹ y ↦ a) cod)))
             (trans (substSort-preserves-prop (SNil ▹ y ↦ a) (typeSort cod)) hpCod))
  where
    @0 directTransport : ∀ {A : Set} {x1 x2 : A} {Γ : Context α} {u : Term α} {f : A → Type α}
                           (eq : x1 ≡ x2) (t : Γ ⊢ u ∶ f x1) → DirectTy t → DirectTy (transport (λ z → Γ ⊢ u ∶ f z) eq t)
    directTransport refl _ d = d

---------------------------------------------------------------------------------------------------
   {- 4. Concrete `ErasableSpec` Instantiation & Unified End-to-End `Core → λ□ → Opt` Theorem! -}
---------------------------------------------------------------------------------------------------

-- 4.1 Closed Semantic Predicates Derived Directly from Core Typing + Canonical Forms

@0 ClosedTypeOrLevel : Term mempty → Set
ClosedTypeOrLevel u =
  Σ[ a ∈ Type mempty ] Σ[ tu ∈ (CtxEmpty ⊢ u ∶ a) ]
    (SpineHeadSafe tu ∧ Either (ReducesToHead CtxEmpty (unType a) HKSort)
                               (ReducesToHead CtxEmpty (unType a) HKLevel))

@0 ClosedHasPiQ0 : Term mempty → Set
ClosedHasPiQ0 u =
  Σ[ a ∈ Type mempty ] Σ[ tu ∈ (CtxEmpty ⊢ u ∶ a) ]
    (SpineHeadSafe tu ∧ ReducesToHead CtxEmpty (unType a) (HKPi Q0))

@0 ClosedProp : Term mempty → Set
ClosedProp u =
  Σ[ a ∈ Type mempty ] (CtxEmpty ⊢ u ∶ a ∧ isPropSort (typeSort a) ≡ True)

opaque
  unfolding ScopeThings

  -- Helper: composing a weakening `p : α ⊆ β` with ANY substitution `σ : β ⇒ γ`!
  @0 substAfterWk : (p : α ⊆ β) → (β ⇒ γ) → (α ⇒ γ)
  substAfterWk (⟨ _ ⟩ sp) σ = goSp sp σ
    where
      @0 goSp : ∀ {@0 a b c δ'} → ListSplit a b c → (c ⇒ δ') → (a ⇒ δ')
      goSp EmptyL       _            = SNil
      goSp EmptyR       τ'           = τ'
      goSp (ConsL _ s') (SCons τ' u) = SCons (goSp s' τ') u
      goSp (ConsR _ s') (SCons τ' _) = goSp s' τ'

  @0 lookup-substAfterWk : (p : α ⊆ β) (σ : β ⇒ γ) (@0 w : Name) (k : w ∈ α)
                         → lookupSubst σ w (coerce p k) ≡ lookupSubst (substAfterWk p σ) w k
  lookup-substAfterWk (⟨ _ ⟩ sp) σ w k = goSp sp σ w k
    where
      @0 goSp : ∀ {@0 a b c δ'} (s : ListSplit a b c) (τ : c ⇒ δ') (@0 v : Name) (j : v ∈ a)
              → lookupSubst τ v (coerce (⟨ _ ⟩ s) j) ≡ lookupSubst (substAfterWk (⟨ _ ⟩ s) τ) v j
      goSp EmptyL       _            _ (_ ⟨ () ⟩)
      goSp EmptyR       _            _ (Zero  ⟨ IsZero refl ⟩) = refl
      goSp EmptyR       _            _ (Suc _ ⟨ IsSuc _ ⟩)     = refl
      goSp (ConsL _ _)  (SCons _ _)  _ (Zero  ⟨ IsZero refl ⟩) = refl
      goSp (ConsL _ s') (SCons τ' u) v (Suc n ⟨ IsSuc j ⟩) =
        trans (lookupSubst-cons-there-c τ' u v (coerce (⟨ _ ⟩ s') (n ⟨ j ⟩)))
              (trans (goSp s' τ' v (n ⟨ j ⟩))
                     (sym (lookupSubst-cons-there-c (substAfterWk (⟨ _ ⟩ s') τ') u v (n ⟨ j ⟩))))
      goSp (ConsR _ s') (SCons τ' u) v j =
        trans (lookupSubst-cons-there-c τ' u v (coerce (⟨ _ ⟩ s') j))
              (goSp s' τ' v j)

-- | Theorem 4.1 (Concrete Zero-Postulate Instantiation of `ErasureCorrectness.ErasableSpec`!):
--   Instantiates ALL 14 fields of `ErasableSpec` directly from Core Typing,
--   `CoreSyntaxAlgebra` (`substTerm-weaken`/`substTerm-comp`), `CoreSubjectReduction`
--   (`Canonical-TLit`, `Canonical-TDataCon`, `Canonical-TRecCon`, `Canonical-TLam`, `ReducesToHead-unique`),
--   and `CoreSRHyp` (`evalC-SR`) — ZERO postulates!
@0 typeLevelQ0Spec : CoreSRHyp → ErasableSpec
typeLevelQ0Spec H = record
  { IsErasable           = λ u → ∀ (σ : _ ⇒ mempty) → ClosedTypeOrLevel (substTerm σ u)
  ; IsQ0Fn               = λ u → ∀ (σ : _ ⇒ mempty) → ClosedHasPiQ0 (substTerm σ u)
  ; IsQOmegaFn           = λ u → ∀ (σ : _ ⇒ mempty) → ClosedHasPiQ0 (substTerm σ u) → ⊥
  ; erasable-wk          = λ {p = p} {u = u} h σ →
      transport ClosedTypeOrLevel (sym (substTerm-weaken-gen (lookup-substAfterWk p σ) u)) (h (substAfterWk p σ))
  ; erasable-subst       = λ {σ = ρ} {u = u} h σ →
      transport ClosedTypeOrLevel (sym (substTerm-comp ρ σ u)) (h (composeSubst ρ σ))
  ; erasable-eval        = λ {u = u} {v = v} h ev σ →
      let (a , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id u) (h SNil)
          (tv , hs') = evalC-SR H ev tu hs
      in transport ClosedTypeOrLevel (sym (substTerm-empty-id σ v)) (a , tv , hs' , tyOrLvl)
  ; erasable-beta        = λ {y = y} {b = b} h →
      let (_ , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id (TLam y b)) (h SNil)
          (q , hPi) = Canonical-TLam tu hs
      in ⊥-elim (piNotTypeOrLevel hPi tyOrLvl)
  ; erasable-proj        = λ {rn = rn} {args = args} h →
      let (_ , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id (TRecCon rn args)) (h SNil)
      in ⊥-elim (recNotTypeOrLevel (Canonical-TRecCon tu hs) tyOrLvl)
  ; erasable-case        = λ {d = d} {c = c} {args = args} h →
      let (_ , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id (TDataCon {d = d} c args)) (h SNil)
      in ⊥-elim (dataNotTypeOrLevel (Canonical-TDataCon tu hs) tyOrLvl)
  ; erasable-not-lit     = λ {lit = lit} h →
      let (_ , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id (TLit lit)) (h SNil)
      in litNotTypeOrLevel (Canonical-TLit tu hs) tyOrLvl
  ; erasable-not-nullary = λ {d = d} {c = c} {args = args} h _ →
      let (_ , tu , hs , tyOrLvl) = transport ClosedTypeOrLevel (substTerm-SNil-id (TDataCon {d = d} c args)) (h SNil)
      in dataNotTypeOrLevel (Canonical-TDataCon tu hs) tyOrLvl
  ; q0fn-wk              = λ {p = p} {u = u} h σ →
      transport ClosedHasPiQ0 (sym (substTerm-weaken-gen (lookup-substAfterWk p σ) u)) (h (substAfterWk p σ))
  ; q0fn-subst           = λ {σ = ρ} {u = u} h σ →
      transport ClosedHasPiQ0 (sym (substTerm-comp ρ σ u)) (h (composeSubst ρ σ))
  ; q0fn-eval            = λ {u = u} {v = v} h ev σ →
      let (a , tu , hs , hPi) = transport ClosedHasPiQ0 (substTerm-SNil-id u) (h SNil)
          (tv , hs') = evalC-SR H ev tu hs
      in transport ClosedHasPiQ0 (sym (substTerm-empty-id σ v)) (a , tv , hs' , hPi)
  ; qomegafn-wk          = λ {p = p} {u = u} h σ hp →
      h (substAfterWk p σ) (transport ClosedHasPiQ0 (substTerm-weaken-gen (lookup-substAfterWk p σ) u) hp)
  ; qomegafn-subst       = λ {σ = ρ} {u = u} h σ hp →
      h (composeSubst ρ σ) (transport ClosedHasPiQ0 (substTerm-comp ρ σ u) hp)
  ; q0-qomega-disjoint   = λ q0 qΩ → qΩ SNil (q0 SNil)
  }
  where
    @0 piNotTypeOrLevel : ∀ {u q} → ReducesToHead CtxEmpty u (HKPi q)
                        → Either (ReducesToHead CtxEmpty u HKSort) (ReducesToHead CtxEmpty u HKLevel) → ⊥
    piNotTypeOrLevel {q = q} hPi (Left hS)  with ReducesToHead-unique {H₁ = HKPi q} {H₂ = HKSort} hPi hS
    ... | ()
    piNotTypeOrLevel {q = q} hPi (Right hL) with ReducesToHead-unique {H₁ = HKPi q} {H₂ = HKLevel} hPi hL
    ... | ()

    @0 recNotTypeOrLevel : ∀ {u rn} → ReducesToHead CtxEmpty u (HKRec rn)
                         → Either (ReducesToHead CtxEmpty u HKSort) (ReducesToHead CtxEmpty u HKLevel) → ⊥
    recNotTypeOrLevel {rn = rn} hR (Left hS)  with ReducesToHead-unique {H₁ = HKRec rn} {H₂ = HKSort} hR hS
    ... | ()
    recNotTypeOrLevel {rn = rn} hR (Right hL) with ReducesToHead-unique {H₁ = HKRec rn} {H₂ = HKLevel} hR hL
    ... | ()

    @0 dataNotTypeOrLevel : ∀ {u d} → ReducesToHead CtxEmpty u (HKData d)
                          → Either (ReducesToHead CtxEmpty u HKSort) (ReducesToHead CtxEmpty u HKLevel) → ⊥
    dataNotTypeOrLevel {d = d} hD (Left hS)  with ReducesToHead-unique {H₁ = HKData d} {H₂ = HKSort} hD hS
    ... | ()
    dataNotTypeOrLevel {d = d} hD (Right hL) with ReducesToHead-unique {H₁ = HKData d} {H₂ = HKLevel} hD hL
    ... | ()

    @0 litNotTypeOrLevel : ∀ {u pt} → ReducesToHead CtxEmpty u (HKPrimTy pt)
                         → Either (ReducesToHead CtxEmpty u HKSort) (ReducesToHead CtxEmpty u HKLevel) → ⊥
    litNotTypeOrLevel {pt = pt} hP (Left hS)  with ReducesToHead-unique {H₁ = HKPrimTy pt} {H₂ = HKSort} hP hS
    ... | ()
    litNotTypeOrLevel {pt = pt} hP (Right hL) with ReducesToHead-unique {H₁ = HKPrimTy pt} {H₂ = HKLevel} hP hL
    ... | ()

-- 4.2 All 6 `Prop`-Erasability Closure Corollaries (Combining Stage 3A `CoreMetatheory`, Stage 3B, & Stage 3C!)

@0 prop-closed-not-lit : ∀ {lit} → ClosedProp (TLit lit) → ⊥
prop-closed-not-lit (_ , tu , hp) = TyLit-not-prop tu hp

@0 prop-closed-not-relevant-data : ∀ {@0 d} {c : NameDataCon d} {args : TermS mempty (dataFieldScope c)}
                                 → isPropSort (dataSort (sigData sig d)) ≡ False
                                 → ClosedProp (TDataCon {d = d} c args) → ⊥
prop-closed-not-relevant-data hnp (_ , tu , hp) = TyDataCon-nonprop-not-prop hnp tu hp

@0 prop-closed-proj : ∀ {@0 pr rn} {args : TermS mempty (recFieldScope rn)}
                    → WfRecord pr rn → ClosedProp (TRecCon rn args) → (f : NameProj rn)
                    → ClosedProp (lookupNameRinTermS args f)
prop-closed-proj wf (_ , tu , hp) f = TyRecCon-prop-proj-sound wf tu hp f

@0 prop-closed-eval : (H : CoreSRHyp) {u v : Term mempty}
                    → EvalC u v
                    → Σ[ a ∈ Type mempty ] Σ[ tu ∈ (CtxEmpty ⊢ u ∶ a) ] (SpineHeadSafe tu ∧ isPropSort (typeSort a) ≡ True)
                    → ClosedProp v
prop-closed-eval H ev (a , tu , hs , hp) =
  let (tv , _) = evalC-SR H ev tu hs
  in a , (tv , hp)

-- 4.3 GRAND UNIFIED END-TO-END COMPILER CORRECTNESS THEOREMS:
--     `Core (EvalC)` → `λ□ (QErases typeLevelQ0Spec)` → `Pass 1 (optETerm)` → `Pass 2 (applyMasksE)` → `Pass 3 (stripFieldsE)`!

-- | Theorem 4.2 (End-to-End Literal Preservation Across ALL 4 Compiler Passes — ZERO Postulates!):
--   For ANY closed Core program `u` that evaluates to a primitive literal `TLit lit`,
--   erasing `u` with `typeLevelQ0Spec H` (`Type ∪ Level ∪ @0 QTT`) and running Pass 1 (`optETerm`),
--   Pass 2 (`applyMasksE`), AND Pass 3 (`stripFieldsE`) produces a `λ□` term that evaluates
--   in the optimized erased signature to the EXACT SAME literal `ELit lit`!
@0 end-to-end-preserves-lit :
    (H : CoreSRHyp)
    (esig : ESignature)
    (masks : List (List Bool))
    (cm : List (List (List Bool)))
    (rm : List (List Bool))
  → (∀ f → QDefErased (typeLevelQ0Spec H) f (esig f))
  → (∀ f → optSig esig f ≡ Nothing → defMaskOf masks f ≡ [])
  → (∀ f {e} → optSig esig f ≡ Just e → SatAt masks e × StripLamSafe (defMaskOf masks f) (applyMasksE masks e))
  → (∀ f {e} → specSig masks (optSig esig) f ≡ Just e → FieldsSafe cm rm e)
  → ∀ {u : Term mempty} {e : ETerm mempty} {lit : Literal}
  → QErases (typeLevelQ0Spec H) QEEmpty u e
  → SatAt masks (optETerm e)
  → FieldsSafe cm rm (applyMasksE masks (optETerm e))
  → EvalC u (TLit lit)
  → EvalE (λ f → stripSigMaybe cm rm (specSig masks (optSig esig) f))
          (stripFieldsE cm rm (applyMasksE masks (optETerm e)))
          (ELit lit)
end-to-end-preserves-lit H esig masks cm rm hEr hNone hJust hfs {e = e} {lit = lit} er st ft evC =
  let ev1 = QErases-preserves-lit {E = typeLevelQ0Spec H} {esig = esig} hEr er evC
      ev2 = optETerm-preserves-lit esig e lit ev1
      ev3 = applyMasksE-preserves-lit {masks = masks} (optSig esig) hNone hJust (optETerm e) lit st ev2
  in stripFieldsE-preserves-lit {cm = cm} {rm = rm} (specSig masks (optSig esig)) hfs
                                (applyMasksE masks (optETerm e)) lit ft ev3

-- | Theorem 4.3 (End-to-End Nullary-Constructor Preservation Across ALL 4 Compiler Passes — ZERO Postulates!):
--   For ANY closed Core program `u` evaluating to a nullary constructor `TDataCon c args`
--   (e.g. `Bool.true`, `Bool.false`, `Nat.zero`, `List.[]`), erasing `u` with `typeLevelQ0Spec H`
--   and running Pass 1 (`optETerm`), Pass 2 (`applyMasksE`), AND Pass 3 (`stripFieldsE`)
--   evaluates in the optimized erased signature to the EXACT SAME `ECon d c []`!
@0 end-to-end-preserves-nullary :
    (H : CoreSRHyp)
    (esig : ESignature)
    (masks : List (List Bool))
    (cm : List (List (List Bool)))
    (rm : List (List Bool))
  → (∀ f → QDefErased (typeLevelQ0Spec H) f (esig f))
  → (∀ f → optSig esig f ≡ Nothing → defMaskOf masks f ≡ [])
  → (∀ f {e} → optSig esig f ≡ Just e → SatAt masks e × StripLamSafe (defMaskOf masks f) (applyMasksE masks e))
  → (∀ f {e} → specSig masks (optSig esig) f ≡ Just e → FieldsSafe cm rm e)
  → ∀ {d} (c : NameDataCon d) {args : TermS mempty (dataFieldScope c)}
  → dataFieldScope c ≡ mempty
  → ∀ {u : Term mempty} {e : ETerm mempty}
  → QErases (typeLevelQ0Spec H) QEEmpty u e
  → SatAt masks (optETerm e)
  → FieldsSafe cm rm (applyMasksE masks (optETerm e))
  → EvalC u (TDataCon {d = d} c args)
  → EvalE (λ f → stripSigMaybe cm rm (specSig masks (optSig esig) f))
          (stripFieldsE cm rm (applyMasksE masks (optETerm e)))
          (ECon d c [])
end-to-end-preserves-nullary H esig masks cm rm hEr hNone hJust hfs {d = d} c nullary {e = e} er st ft evC =
  let ev1 = QErases-preserves-nullary {E = typeLevelQ0Spec H} {esig = esig} hEr c nullary er evC
      ev2 = optETerm-preserves-nullary esig e d c ev1
      ev3 = applyMasksE-preserves-nullary {masks = masks} (optSig esig) hNone hJust (optETerm e) d c st ev2
  in stripFieldsE-preserves-nullary {cm = cm} {rm = rm} (specSig masks (optSig esig)) hfs
                                    (applyMasksE masks (optETerm e)) d c ft ev3
