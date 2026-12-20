{-# OPTIONS --erasure #-}

-- Closed subject reduction with local evidence. Direct beta and let
-- contraction derive the type of the substituted body without checking it.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Converter using (synEqTerm)
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.FieldTransport as FT
import Agda.Core.Metatheory.UnificationReplay as UR
import Agda.Core.Metatheory.TraceFactor as TF
import Agda.Core.Metatheory.BodyReplay as BR
open import Agda.Core.Rules.WellFormed using (WfDef; WfType)
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_; definition)
open import Agda.Core.Checkers.TypeCheck using (checkType; checkBranchesF; checkTermSF)
open import Agda.Core.Metatheory.ConversionSubst using (ctxSubst-branchCtx; subst-branchReturnType; ctxSubst-caseMotiveCtx; evalC-reduces; lookupBranch-TyBranches)
open import Agda.Core.Metatheory.ReductionSubst using (ReducesTo-subst-TDataCon)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTy; DirectTyS; ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.StableConversion
open import Agda.Core.Metatheory.ErasureCorrectness
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil; substType-renameTop-closed)

import Agda.Core.Metatheory.PersistentTyping as P
import Agda.Core.Metatheory.GuardedCase as GC
module Agda.Core.Metatheory.CheckedReduction
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 x y : Name
  @0 Γ : Context α
  @0 a b : Type α
  @0 u v : Term α

private
  @0 move : ∀ {u v : Term mempty} {a b : Type mempty}
    → u ≡ v → a ≡ b → CtxEmpty ⊢ u ∶ a → CtxEmpty ⊢ v ∶ b
  move refl refl t = t

  @0 moved : ∀ {u v : Term mempty} {a b : Type mempty}
    (p : u ≡ v) (q : a ≡ b) (t : CtxEmpty ⊢ u ∶ a)
    → DirectTy t → DirectTy (move p q t)
  moved refl refl t h = h

@0 beta : ∀ {a : Type mempty} {b : Type (mempty ▸ x)}
    {u : Term mempty} {body : Term (mempty ▸ x)}
    (arg : CtxEmpty ⊢ u ∶ a) (rhs : CtxEmpty , x ∶ a ⊢ body ∶ b)
  → DirectTy arg → SubstDirectTy rhs
  → CtxEmpty ⊢ substTerm (SNil ▹ x ↦ u) body ∶ substType (SNil ▹ x ↦ u) b
beta {x = x} {a} arg rhs d s =
  let eq = sym (substType-SNil-id a)
      cs = ctxSubst-cons-extend {x = x} {a = a} ctxSubst-empty (move refl eq arg) (moved refl eq arg d)
  in TyTerm-subst cs rhs s

@0 zeta : ∀ {a : Type mempty} {b : Type (mempty ▸ x)}
    {u : Term mempty} {body : Term (mempty ▸ x)}
    (arg : CtxEmpty ⊢ u ∶ a) (rhs : CtxLet CtxEmpty x u a ⊢ body ∶ b)
  → DirectTy arg → SubstDirectTy rhs
  → CtxEmpty ⊢ substTerm (SNil ▹ x ↦ u) body ∶ substTop (singScope CtxEmpty) u b
zeta {x = x} {a} {b} {u} {body} arg rhs d s =
  let p = sym (substTerm-SNil-id u)
      q = sym (substType-SNil-id a)
      cs = ctxSubst-cons-let {x = x} {u = u} {a = a} ctxSubst-empty (move p q arg) (moved p q arg d)
      eq = cong (λ z → SNil ▹ x ↦ z) (sym p)
  in move (cong (λ σ → substTerm σ body) eq)
          (cong (λ σ → substType σ b) (trans eq (sym (subId-nil u))))
          (TyTerm-subst cs rhs s)

-- Synthesize the exact local hypotheses used by the substitution proof.
@0 recover-cast : Γ ⊢ a ≅ᵀ b → TCM (CastStable Γ a b)
recover-cast {Γ = Γ} {a} {b} cv = tryTCM (replay-cast cv)
  (do p ← DT.bridge Γ a b
      return (λ {@0 β} {σ} {Δ} cs → DT.after p cs))

@0 inspect-typing : (t : Γ ⊢ u ∶ a) → TCM (DirectTy t × SubstDirectTy t)
@0 inspect-fields : ∀ {@0 r} {us : TermS α r} {tel} {Γ : Context α} (t : Γ ⊢ˢ us ∶ tel)
  → TCM (DirectTyS t × SubstDirectTyS t)

private
  @0 pair : ∀ {A B C D : Set} → TCM (A × B) → TCM (C × D) → TCM (Σ A (λ _ → C) × Σ B (λ _ → D))
  pair l r = do
    a₁ , b₁ ← l
    c₁ , d₁ ← r
    return ((a₁ , c₁) , (b₁ , d₁))
inspect-typing TyTVar = return (tt , tt)
inspect-typing TyDef = return (tt , tt)
inspect-typing (TyData tp ti) = pair (inspect-fields tp) (inspect-fields ti)
inspect-typing (TyRec tp) = inspect-fields tp
inspect-typing (TyDataCon tu) = inspect-fields tu
inspect-typing (TyRecCon ta) = inspect-fields ta
inspect-typing (TyLam tu) = inspect-typing tu
inspect-typing (TyApp tu tv) = pair (inspect-typing tu) (inspect-typing tv)
inspect-typing (TyCase _ _ _ _) = tcError "Case needs branch substitution evidence"
inspect-typing (TyProj _ _ tr) = inspect-typing tr
inspect-typing (TyPi l k tu tv) = pair (inspect-typing l) (pair (inspect-typing k) (pair (inspect-typing tu) (inspect-typing tv)))
inspect-typing (TyType tl) = inspect-typing tl
inspect-typing (TyProp tl) = inspect-typing tl
inspect-typing (TySSet tl) = inspect-typing tl
inspect-typing TyInf = return (tt , tt)
inspect-typing TyPropInf = return (tt , tt)
inspect-typing TySSetInf = return (tt , tt)
inspect-typing TyLevel = return (tt , tt)
inspect-typing TyLZero = return (tt , tt)
inspect-typing (TyLSuc tu) = inspect-typing tu
inspect-typing (TyLMax tu tv) = pair (inspect-typing tu) (inspect-typing tv)
inspect-typing (TyPrimTy _) = return (tt , tt)
inspect-typing (TyLit _) = return (tt , tt)
inspect-typing (TyLet tu tv) = pair (inspect-typing tu) (inspect-typing tv)
inspect-typing (TyAnn dl ta tu) = pair (inspect-typing dl) (pair (inspect-typing ta) (inspect-typing tu))
inspect-typing (TyConv tu cv) = do
  d , h ← inspect-typing tu
  k ← recover-cast cv
  return (d , (h , k))

inspect-fields TyNil = return (tt , tt)
inspect-fields (TyCons tu tus) = pair (inspect-typing tu) (inspect-fields tus)

-- Each certified branch replays in every target context. In particular
-- a reduced branch carries its constructor reduction across substitution.
@0 BranchesLater : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  (Γ : Context α) (pars : TermS α (dataParScope d)) (ixs : TermS α (dataIxScope d))
  (u : Term α) (rt : Type (α ◂▸ dataIxScope d ▸ x)) (bs : Branches α d cs) → Set
BranchesLater {α = α} {d} {x = x} Γ pars ixs u rt bs =
  ∀ {@0 β} {σ : α ⇒ β} {Δ : Context β} → CtxSubst σ Γ Δ →
    TyBranches Δ (sigData sig d) (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
      (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) rt)
      (substBranches σ bs)

@0 certify-typing : Γ ⊢ u ∶ a → TCM (P.Valid Γ (P.has u a))
@0 certify-branches : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
  {Γ : Context α} {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
  {u : Term α} {rt : Type (α ◂▸ dataIxScope d ▸ x)} {bs : Branches α d cs}
  → TyBranches Γ (sigData sig d) pars ixs u rt bs
  → TCM (BranchesLater Γ pars ixs u rt bs)

certify-typing {Γ = Γ} {u = TCase {x = x} d _ scrut cases ret@(El sret tret)}
  t@(TyCase {pars = pars} {ixs = ixs} pe tm tbs tu) = do
  motive ← certify-typing tm
  branches ← certify-branches tbs
  arg ← certify-typing tu
  return (P.valid t (λ {@0 β} {σ} {Δ} cs →
    let dt = sigData sig d
        ri = sing (dataIxScope d)
        τm = liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)
        pe' = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases))
                          (sym (subst-instDataSort σ dt pars)))
                    (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
        tm' = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) x ⊢ substTerm τm tret ∶ ty)
                        (subst-sortType τm sret)
                        (P.later motive (ctxSubst-caseMotiveCtx {x = x} d dt ri pars cs))
        tu' = transport (λ s → Δ ⊢ substTerm σ scrut ∶ El s (TData d (substTermS σ pars) (substTermS σ ixs)))
                        (subst-instDataSort σ dt pars) (P.later arg cs)
    in transport (λ ty → Δ ⊢ TCase {x = x} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret) ∶ ty)
         (sym (subst-caseReturnType {x = x} σ Γ Δ ri scrut ixs ret))
         (TyCase pe' tm' (branches cs) tu')))
certify-typing {a = El _ (TPi q x a@(El _ _) b@(El _ _))} t@(TyLam tu) = do
  p ← certify-typing tu
  return (P.valid t (λ {@0 β} {σ} {Δ} cs →
    transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (substType σ a) (substType (liftBindSubst σ) b)))
      (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b)))
      (TyLam (P.later p (ctxSubst-keep-extend cs a)))))
certify-typing {Γ = Γ} {u = TApp _ v} t@(TyApp {x = x} {c = c} tu tv) = do
  f ← certify-typing tu
  arg ← certify-typing tv
  return (P.valid t (λ {@0 β} {σ} {Δ} cs →
    transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
      (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c))
      (TyApp (P.later f cs) (P.later arg cs))))
certify-typing {Γ = Γ} {u = TLet x u _} t@(TyLet {a = a} {b = b} tu tv) = do
  arg ← certify-typing tu
  body ← certify-typing tv
  return (P.valid t (λ {@0 β} {σ} {Δ} cs →
    transport (λ ty → Δ ⊢ TLet x _ _ ∶ ty)
      (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
      (TyLet (P.later arg cs) (P.later body (ctxSubst-keep-let cs u a)))))
certify-typing t@(TyConv tu cv) = do
  p ← certify-typing tu
  k ← recover-cast cv
  return (P.valid t (λ cs → TyConv (P.later p cs) (k cs)))
certify-typing t@(TyAnn {a = El s v} dl ta tu) = do
  lev ← certify-typing dl
  kind ← certify-typing ta
  p ← certify-typing tu
  return (P.valid t (λ {@0 β} {σ} {Δ} cs → TyAnn
    (transport (λ l → Δ ⊢ l ∶ levelType) (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ s) (P.later lev cs))
    (transport (λ ty → Δ ⊢ substTerm σ v ∶ ty) (subst-sortType σ s) (P.later kind cs))
    (P.later p cs)))
certify-typing t = do
  _ , h ← inspect-typing t
  return (P.typing t h)

certify-branches TyBsNil = return (λ {@0 β} {σ} {Δ} cs → TyBsNil)
certify-branches {d = d} {x = x} {Γ} {pars} {rt = rt} (TyBsCons (TyBBranch c rhs tr) ts) = do
  p ← certify-typing tr
  rest ← certify-branches ts
  return (λ {@0 β} {σ} {Δ} cs →
    let con = sigCons sig d c
        rf = sing (dataFieldScope c)
        ri = sing (dataIxScope d)
    in TyBsCons (TyBBranch c (substTerm (substExtScopeKeep rf σ) rhs)
      (transport (λ ty → branchCtx Δ con (substTermS σ pars) ⊢ _ ∶ ty)
        (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars rt)
        (P.later p (ctxSubst-branchCtx con rf pars cs)))) (rest cs))
certify-branches {d = d} {x = x} {Γ} {ixs = ixs} {u} {rt}
  (TyBsCons (TyBBranchRed c rhs {args₀ = us} r tr) ts) = do
  p ← certify-typing tr
  rest ← certify-branches ts
  return (λ {@0 β} {σ} {Δ} cs →
    let rf = sing (dataFieldScope c)
        ri = sing (dataIxScope d)
    in TyBsCons (TyBBranchRed c (substTerm (substExtScopeKeep rf σ) rhs) (ReducesTo-subst-TDataCon cs r)
      (transport (λ t → Δ ⊢ t ∶ caseReturnType Δ (substTerm σ u) (substTermS σ ixs)
        (substType (liftBindSubst (substExtScopeKeep ri σ)) rt))
        (substTerm-extSubst σ (singScope Γ) (singScope Δ) rf us rhs)
        (transport (λ ty → Δ ⊢ _ ∶ ty) (subst-caseReturnType {x = x} σ Γ Δ ri u ixs rt)
          (P.later p cs)))) (rest cs))
certify-branches (TyBsCons (TyBAbsurdRed c c₀ r neq) ts) = do
  rest ← certify-branches ts
  return (λ {@0 β} {σ} {Δ} cs → TyBsCons (TyBAbsurdRed c c₀ (ReducesTo-subst-TDataCon cs r) neq) (rest cs))
certify-branches (TyBsCons (TyBBranchUnify _ _ _ _) _) = tcError "Branch needs unification replay"
certify-branches (TyBsCons (TyBAbsurd _ _) _) = tcError "Branch needs a persistent conflict"

-- Reuse one open typing at both endpoints, including cases. Conversion
-- still needs agreement on the computation selected by the two images.
@0 certify-images : ∀ {σ τ : α ⇒ mempty} {Γ : Context α}
  → TS.Pair Γ CtxEmpty σ τ → (a : Type α)
  → Γ ⊢ unType a ∶ sortType (typeSort a)
  → TCM (TS.Formed CtxEmpty (substType σ a) (substType τ a))
certify-images {σ = σ} {τ} p a@(El s u) t = do
  valid ← certify-typing t
  I {{fl}} ← tcmFuel
  case TS.compare-images fl a (TS.agreement p) of λ where
    Nothing → tcError "No comparison for the selected computations"
    (Just cv) → return (TS.formed
      (transport (λ ty → CtxEmpty ⊢ substTerm σ u ∶ ty) (subst-sortType σ s) (P.later valid (TS.first p)))
      (transport (λ ty → CtxEmpty ⊢ substTerm τ u ∶ ty) (subst-sortType τ s) (P.later valid (TS.second p))) cv)

@0 certify-types : (ctx : Context α) (s : Sort α) (u v : Term α)
  → TCM (P.Valid ctx (P.types (El s u) (El s v)))
certify-types ctx s u v = do
  p@(typed tu tv _) ← compare-types ctx s u v
  _ , du ← inspect-typing tu
  _ , dv ← inspect-typing tv
  return (P.type-eq p (du , dv))

@0 certify-terms : (ctx : Context α) (a : Type α) (u v : Term α)
  → TCM (P.Valid ctx (P.equal a u v))
certify-terms ctx a u v = do
  p ← compare-terms ctx a u v
  d ← inspect-eq p
  return (P.term-eq p d)
  where
    @0 inspect-eq : (p : TermEq ctx a u v) → TCM (direct-terms p)
    inspect-eq (terms ta tu tv _) = do
      _ , da ← inspect-typing ta
      _ , du ← inspect-typing tu
      _ , dv ← inspect-typing tv
      return (da , du , dv)
    inspect-eq (proofs ta tu tv _) = do
      _ , da ← inspect-typing ta
      _ , du ← inspect-typing tu
      _ , dv ← inspect-typing tv
      return (da , du , dv)

-- For a concrete instance prefer the checker's directly inspectable
-- proof. Persistent replay can also handle branches that the checker
-- cannot reconstruct at the new indices.
@0 instantiate : ∀ {@0 α β} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β} {u a}
  → CtxSubst σ Γ Δ → Γ ⊢ u ∶ a → TCM (Δ ⊢ substTerm σ u ∶ substType σ a)
instantiate cs (TyConv t cv) = do
  h ← recover-cast cv
  r ← instantiate cs t
  return (TyConv r (h cs))
instantiate {Δ = Δ} {σ = σ} {a = El _ (TPi q x a@(El _ _) b@(El _ _))} cs (TyLam t) = do
  r ← instantiate (ctxSubst-keep-extend {x = x} cs a) t
  return (transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b)))
    (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b))) (TyLam r))
instantiate {Γ = Γ} {Δ = Δ} {σ = σ} {u = TApp _ v} cs (TyApp {x = x} {c = c} tu tv) = do
  r ← instantiate cs tu
  a ← instantiate cs tv
  return (transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
    (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c)) (TyApp r a))
instantiate {Γ = Γ} {Δ = Δ} {σ = σ} {u = TCase {x = x} d _ scrut cases ret@(El sret tret)} cs
  (TyCase {pars = pars} {ixs = ixs} pe tm tbs tu) = do
  I {{fl}} ← tcmFuel
  let dt = sigData sig d
      ri = sing (dataIxScope d)
      τm = liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)
      bs = substBranches σ cases
      ps = substTermS σ pars
      is = substTermS σ ixs
      u = substTerm σ scrut
      rt = substType τm ret
      pe' = trans (cong (λ s → propElimOk s (typeSort rt) bs) (sym (subst-instDataSort σ dt pars)))
                  (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
  m ← instantiate (ctxSubst-caseMotiveCtx {x = x} d dt ri pars cs) tm
  r ← instantiate cs tu
  branches ← tryTCM (checkBranchesF {{fl = fl}} Δ (singBranches bs) bs dt ps is u rt)
    (do replay ← certify-branches tbs
        return (replay cs))
  let tm' = transport (λ ty → caseMotiveCtx Δ d dt ri ps x ⊢ substTerm τm tret ∶ ty) (subst-sortType τm sret) m
      tu' = transport (λ s → Δ ⊢ u ∶ El s (TData d ps is)) (subst-instDataSort σ dt pars) r
  return (transport (λ ty → Δ ⊢ TCase {x = x} d ri u bs rt ∶ ty)
    (sym (subst-caseReturnType {x = x} σ Γ Δ ri scrut ixs ret)) (TyCase pe' tm' branches tu'))
instantiate cs t = do
  p ← certify-typing t
  return (P.later p cs)

-- The argument may use a different binder name than the lambda.
-- Type-check the open body at the declared domain and renamed codomain.
-- The result typing then follows from dependent substitution.
@0 apply-body : ∀ {a : Type mempty} (b : Type (mempty ▸ x))
  {u : Term mempty} (body : Term (mempty ▸ y))
  → CtxEmpty ⊢ u ∶ a
  → TCM (CtxEmpty ⊢ substTerm (SNil ▹ y ↦ u) body ∶ substTop (singScope CtxEmpty) u b)
apply-body {x = x} {y} {a} b {u} body arg = do
  rhs ← checkType (CtxEmpty , y ∶ a) body (renameTopType (singScope CtxEmpty) b)
  d , _ ← inspect-typing arg
  let p = sym (substType-SNil-id a)
      cs = ctxSubst-cons-extend {x = y} {a = a} ctxSubst-empty (move refl p arg) (moved refl p arg d)
  r ← instantiate cs rhs
  let eq = trans (substType-renameTop-closed {x = y} u b)
                 (cong (λ σ → substType σ b) (sym (subId-nil {x = x} u)))
  return (move refl eq r)

-- Validate the surviving fields against the refined context. The
-- substitution is computed by the trace, not supplied by the caller.
opaque
  unfolding ScopeThings
  @0 check-residual : (Γ : Context α) (θ : α ⇒ mempty) → TCM (CtxSubst θ Γ CtxEmpty)
  check-residual CtxEmpty SNil = return ctxSubst-empty
  check-residual (CtxExtend Γ x a) (SCons θ u) = do
    cs ← check-residual Γ θ
    t ← checkType CtxEmpty u (substType θ a)
    d , _ ← inspect-typing t
    return (ctxSubst-cons-extend cs t d)
  check-residual (CtxLet Γ x b a) (SCons θ u) with synEqTerm u (substTerm θ b)
  ... | Nothing = tcError "Residual let binding disagrees with its definition"
  ... | Just (Erased refl) = do
    cs ← check-residual Γ θ
    t ← checkType CtxEmpty (substTerm θ b) (substType θ a)
    d , _ ← inspect-typing t
    return (ctxSubst-cons-let cs t d)

  -- A fully solved branch already has a closed derivation, even for
  -- nested cases outside the direct fragment.
  @0 close-refined : ∀ {Γ : Context α} {u a} (θ : α ⇒ mempty)
    → Γ ⊢ u ∶ a → TCM (CtxEmpty ⊢ substTerm θ u ∶ substType θ a)
  close-refined {Γ = CtxEmpty} {u} {a} SNil t =
    return (move (sym (substTerm-SNil-id u)) (sym (substType-SNil-id a)) t)
  close-refined {Γ = Γ} θ t = do
    cs ← check-residual Γ θ
    p ← certify-typing t
    return (P.later p cs)

@0 lift-closed : BR.Lift
lift-closed t = instantiate ctxSubst-empty t

@0 refined : ∀ {@0 β r} {Γ : Context α} {Δ : Context β} {eq : TelescopicEq α r}
  (steps : UnificationSteps Γ eq Δ (TelEq TSNil TSNil EmptyTel))
  (θ : α ⇒ mempty) (b : Term α) (a : Type α) (expected : Type mempty)
  (let τ = unifStepsSubst (singScope Γ) steps)
  → Δ ⊢ substTerm τ b ∶ substType τ a
  → TCM (CtxEmpty ⊢ substTerm θ b ∶ expected)
refined {Γ = Γ} {eq = eq} steps θ b a expected t = do
  cv ← DT.bridge CtxEmpty (substType θ a) expected
  eqs ← GC.solve θ (UR.guards (singScope Γ) eq)
  p ← close-refined (UR.residual steps θ) t
  body ← tryTCM
    (do witness ← TF.verify-guarded steps θ eqs
        return (UR.Trace.specialize steps θ b a witness p))
    (BR.Replay.rebuild θ (UR.guards (singScope Γ) eq) eqs lift-closed certify-typing (substTerm θ b) (substType θ a) p)
  return (DT.retype cv body)

-- Use the selected source branch before resorting to checking the
-- instantiated body. A unification trace alone cannot discharge guards.
private
  opaque
    unfolding ScopeThings RScope subToSubst
    @0 empty-id : idSubst (singScope CtxEmpty) ≡ SNil
    empty-id = refl

  @0 args-inj : ∀ {d : NameData} {c : NameDataCon d} {us vs : TermS mempty (dataFieldScope c)}
    → TDataCon {d = d} c us ≡ TDataCon {d = d} c vs → us ≡ vs
  args-inj refl = refl

@0 dispatch-with : ∀ {@0 y} {d : NameData} {u : Term mempty}
  {c : NameDataCon d} {us : TermS mempty (dataFieldScope c)}
  {pars ixs} {ret : Type (mempty ◂▸ dataIxScope d ▸ y)}
  {r : Singleton (dataFieldScope c)} {b : Term (mempty ◂▸ dataFieldScope c)}
  → TCM (CtxEmpty ⊢ˢ us ∶ instConIndTel (sigCons sig d c) pars)
  → EvalC u (TDataCon {d = d} c us)
  → TyBranch {x = y} CtxEmpty (sigData sig d) pars ixs u ret (BBranch (sing c) r b)
  → TCM (CtxEmpty ⊢ substTerm (extSubst SNil us) b ∶ caseReturnType CtxEmpty u ixs ret)
dispatch-with {d = d} {u} {c} {us} {pars} {ixs} {ret} field-proof ev (TyBBranch _ body t) = do
  ts ← field-proof
  h , _ ← inspect-fields ts
  p ← certify-typing t
  tryTCM
    (do cv ← GC.Selected.result-conversion c pars us ret body ixs ev
        return (TyConv (GC.Selected.iota c pars us ret body GC.done p ts h tt) cv))
    (GC.Selected.check c pars us ret body GC.done p ts h (caseReturnType CtxEmpty u ixs ret))
dispatch-with {d = d} {u} {c} {us} {pars} {ixs} {ret} _ ev (TyBBranchUnify _ body steps t) =
  refined steps (extSubst SNil us) body
    (branchReturnType CtxEmpty c (sigCons sig d c) (sing (dataFieldScope c)) pars ret)
    (caseReturnType CtxEmpty u ixs ret) t
dispatch-with {us = us} _ ev (TyBBranchRed _ b r t) =
  let eq = args-inj (ReducesTo-det r (evalC-reduces ev))
      sub = cong₂ extSubst empty-id eq
  in return (move (cong (λ θ → substTerm θ b) sub) refl t)

private
  @0 check-args : ∀ {d : NameData} (c : NameDataCon d)
    (pars : TermS mempty (dataParScope d)) (us : TermS mempty (dataFieldScope c))
    → TCM (CtxEmpty ⊢ˢ us ∶ instConIndTel (sigCons sig d c) pars)
  check-args {d} c pars us = do
    I {{fl}} ← tcmFuel
    checkTermSF {{fl = fl}} CtxEmpty (instConIndTel (sigCons sig d c) pars) us

@0 dispatch : ∀ {@0 y} {d : NameData} {u : Term mempty}
  {c : NameDataCon d} {us : TermS mempty (dataFieldScope c)}
  {pars ixs} {ret : Type (mempty ◂▸ dataIxScope d ▸ y)}
  {r : Singleton (dataFieldScope c)} {b : Term (mempty ◂▸ dataFieldScope c)}
  → EvalC u (TDataCon {d = d} c us)
  → TyBranch {x = y} CtxEmpty (sigData sig d) pars ixs u ret (BBranch (sing c) r b)
  → TCM (CtxEmpty ⊢ substTerm (extSubst SNil us) b ∶ caseReturnType CtxEmpty u ixs ret)
dispatch {d = d} {c = c} {us} {pars} = dispatch-with (check-args c pars us)

-- Replay a supplied evaluation derivation. This is a partial validator.
-- Projections and unsupported branches use the original local check.
module Replay (wf : (f : NameIn defScope) → WfDef f) where
  @0 preserve : ∀ {u v : Term mempty} {a} → EvalC u v → CtxEmpty ⊢ u ∶ a
    → TCM (CtxEmpty ⊢ v ∶ a)
  preserve EvCLam t = return t
  preserve EvCDataCon t = return t
  preserve EvCRecCon t = return t
  preserve EvCLit t = return t
  preserve EvCData t = return t
  preserve EvCRec t = return t
  preserve EvCPi t = return t
  preserve EvCSort t = return t
  preserve EvCLevel t = return t
  preserve EvCLZero t = return t
  preserve EvCLSuc t = return t
  preserve EvCLMax t = return t
  preserve EvCPrimTy t = return t
  preserve (EvCDefNone _) t = return t
  preserve (EvCDefSome {f = f} eq ev) t = preserve ev (SR-Def (wf f) eq t)
  preserve (EvCAnn ev) t = preserve ev (SR-Ann t)
  preserve (EvCLet ev) (TyLet arg rhs) = do
    d , _ ← inspect-typing arg
    _ , h ← inspect-typing rhs
    preserve ev (zeta arg rhs d h)
  preserve (EvCAppBeta {y = y} {a = a} {b = body} ef ev) (TyApp {c = b} tf arg) = do
    _ ← preserve ef tf
    tr ← apply-body b body arg
    preserve ev tr
  preserve {a = a} (EvCProjRec {args = us} {f = f} ef ev) (TyProj _ _ tr) = do
    record-typed ← preserve ef tr
    t ← tryTCM (DT.project f a record-typed)
      (checkType CtxEmpty (lookupNameRinTermS us f) a)
    preserve ev t
  preserve {a = a} (EvCCaseBranch {c = c} {args = us} {body = b} ef lb ev) (TyCase {pars = pars} _ _ bs tu) = do
    con ← preserve ef tu
    let selected = lookupBranch-TyBranches c bs lb
    let fields = tryTCM (FT.fields pars con) (check-args c pars us)
    t ← tryTCM (dispatch-with fields ef selected)
      (checkType CtxEmpty (substTerm (extSubst SNil us) b) a)
    preserve ev t
  preserve ev (TyConv t cv) = (λ h → TyConv h cv) <$> preserve ev t

-- Package the lookup with its equation so proofs can rewrite both at once.
@0 lookup-result : ∀ {A : Set} (m : Maybe A) → Σ[ n ∈ Maybe A ] m ≡ n
lookup-result m = m , refl

-- Derive the source trace independently of typing. Fuel bounds the
-- search only, not the preservation theorem below.
@0 evaluate : Fuel → (u : Term mempty) → Maybe (Σ[ v ∈ Term mempty ] EvalC u v)
evaluate None _ = Nothing
evaluate (More {{fl}}) (TVar z) = nameInEmptyCase z
evaluate (More {{fl}}) (TLam _ _) = Just (_ , EvCLam)
evaluate (More {{fl}}) (TDataCon _ _) = Just (_ , EvCDataCon)
evaluate (More {{fl}}) (TRecCon _ _) = Just (_ , EvCRecCon)
evaluate (More {{fl}}) (TLit _) = Just (_ , EvCLit)
evaluate (More {{fl}}) (TData _ _ _) = Just (_ , EvCData)
evaluate (More {{fl}}) (TRec _ _) = Just (_ , EvCRec)
evaluate (More {{fl}}) (TPi _ _ _ _) = Just (_ , EvCPi)
evaluate (More {{fl}}) (TSort _) = Just (_ , EvCSort)
evaluate (More {{fl}}) TLevel = Just (_ , EvCLevel)
evaluate (More {{fl}}) TLZero = Just (_ , EvCLZero)
evaluate (More {{fl}}) (TLSuc _) = Just (_ , EvCLSuc)
evaluate (More {{fl}}) (TLMax _ _) = Just (_ , EvCLMax)
evaluate (More {{fl}}) (TPrimTy _) = Just (_ , EvCPrimTy)
evaluate (More {{fl}}) (TDef f) with lookup-result (getBody sig f)
... | Nothing , eq = Just (_ , EvCDefNone eq)
... | Just b , eq = do
  v , ev ← evaluate fl b
  Just (v , EvCDefSome eq ev)
evaluate (More {{fl}}) (TAnn u _) = do
  v , ev ← evaluate fl u
  Just (v , EvCAnn ev)
evaluate (More {{fl}}) (TLet y a b) = do
  v , ev ← evaluate fl (substTerm (SNil ▹ y ↦ a) b)
  Just (v , EvCLet ev)
evaluate (More {{fl}}) (TApp u a) with evaluate fl u
... | Just (TLam y b , h) = do
  v , ev ← evaluate fl (substTerm (SNil ▹ y ↦ a) b)
  Just (v , EvCAppBeta h ev)
... | _ = Nothing
evaluate (More {{fl}}) (TProj {rn = rn} u f) with evaluate fl u
... | Just (TRecCon sn us , h) = ifDec (decNamesIn rn sn)
  (λ where {{refl}} → do
    v , ev ← evaluate fl (lookupNameRinTermS us f)
    Just (v , EvCProjRec h ev))
  Nothing
... | _ = Nothing
evaluate (More {{fl}}) (TCase d _ u bs _) with evaluate fl u
... | Just (TDataCon {d = e} c us , h) with decNamesIn d e
...   | False ⟨ _ ⟩ = Nothing
...   | True ⟨ refl ⟩ with lookup-result (lookupBranch bs c)
...     | Nothing , eq = Nothing
...     | Just (rf , b) , eq = do
  v , ev ← evaluate fl (substTerm (extSubst SNil us) b)
  Just (v , EvCCaseBranch h eq ev)
evaluate (More {{fl}}) (TCase _ _ _ _ _) | _ = Nothing

record Preserved (u : Term mempty) (a : Type mempty) : Set where
  constructor certified
  field
    formation : WfType CtxEmpty a
    original : CtxEmpty ⊢ u ∶ a
    valueC : Term mempty
    runs : EvalC u valueC
    typed-value : CtxEmpty ⊢ valueC ∶ a

  @0 subject-reduction : ∀ {v} → EvalC u v → CtxEmpty ⊢ v ∶ a
  subject-reduction ev = transport (λ z → CtxEmpty ⊢ z ∶ _) (EvalC-det runs ev) typed-value

  @0 regular-reduction : ∀ {v} → EvalC u v → CtxEmpty ⊢ʳ v ∶ a
  regular-reduction ev = subject-reduction ev , formation

@0 validate : (wf : (f : NameIn defScope) → WfDef f)
  → Fuel → ∀ {u a} → CtxEmpty ⊢ʳ u ∶ a → TCM (Preserved u a)
validate wf fl {u} (t , wa) with evaluate fl u
... | Nothing = tcError "No evaluation trace within fuel"
... | Just (v , ev) = certified wa t v ev <$> Replay.preserve wf ev t

@0 validate-def : (wf : (f : NameIn defScope) → WfDef f)
  → Fuel → (f : NameIn defScope) → TCM (Preserved (TDef f) (getType sig f))
validate-def wf fl f = validate wf fl (definition (wf f))
