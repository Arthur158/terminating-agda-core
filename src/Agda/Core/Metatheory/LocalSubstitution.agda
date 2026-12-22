{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-comp; substType-comp)
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreSubjectReduction hiding (subst-propElimOk)
open import Agda.Core.Metatheory.ConversionSubst using
  (ctxSubst-branchCtx; ctxSubst-caseMotiveCtx; subst-branchReturnType; subst-propElimOk)
open import Agda.Core.Metatheory.ReductionSubst using (Equations; from-context; equations; ReducesTo-subst-TDataCon)
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.ResumedConversion as R

module Agda.Core.Metatheory.LocalSubstitution
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 rβ : RScope Name

-- Only this instance must work. A stuck source head may become
-- reducible, or two distinct types may become literally identical.
data Cast {α β : Scope Name} (σ : α ⇒ β) (Δ : Context β) {Γ : Context α} :
    ∀ {a b} → Γ ⊢ a ≅ᵀ b → Set where
  structural : ∀ {a b} {cv : Γ ⊢ a ≅ᵀ b} → C.TypesOK cv → Cast σ Δ cv
  same : ∀ {a b} {cv : Γ ⊢ a ≅ᵀ b} → substType σ a ≡ substType σ b → Cast σ Δ cv
  -- A local check can recover a conversion after substitution changes a head.
  rechecked : ∀ {a b} {cv : Γ ⊢ a ≅ᵀ b} (env : TCEnv)
    {p : Δ ⊢ substType σ a ≅ᵀ substType σ b} →
    runTCM (convertType Δ (substType σ a) (substType σ b)) env ≡ Right p → Cast σ Δ cv
  resume : ∀ {s t u v w} {cv : Γ ⊢ El s u ≅ᵀ El t v} →
    (p : Γ ⊢ s ≅ˢ t) → C.SortsOK p → R.Chain u v →
    ReducesTo Δ (substTerm σ u) w → Cast σ Δ cv
  -- Search runs before the substitution law is available. Defer only
  -- replay of the two prefixes, keeping the completed run in the closure.
  replayed : ∀ {s t u v} {cv : Γ ⊢ El s u ≅ᵀ El t v} →
    (p : Γ ⊢ s ≅ˢ t) → C.SortsOK p →
    (Equations σ Γ Δ → R.Join Δ (substTerm σ u) (substTerm σ v)) → Cast σ Δ cv
  meet : ∀ {s t u v} {cv : Γ ⊢ El s u ≅ᵀ El t v} →
    (p : Γ ⊢ s ≅ˢ t) → C.SortsOK p →
    R.Join Δ (substTerm σ u) (substTerm σ v) → Cast σ Δ cv

@0 convert : ∀ {σ : α ⇒ β} {Γ Δ a b} → CtxSubst σ Γ Δ →
  (cv : Γ ⊢ a ≅ᵀ b) → Cast σ Δ cv → Δ ⊢ substType σ a ≅ᵀ substType σ b
convert cs cv (structural ok) = C.types (equations (from-context cs)) cv ok
convert cs cv (rechecked _ {p} _) = p
convert {σ = σ} {Δ = Δ} {a} cs cv (same e) =
  transport (λ b → Δ ⊢ substType σ a ≅ᵀ b) e CTypeRefl
convert {σ = σ} cs cv (resume p ok ch r) =
  CType (C.sorts (equations (from-context cs)) p ok) (R.heads (R.close σ ch r))
convert cs cv (replayed p ok join) =
  let e = equations (from-context cs)
  in CType (C.sorts e p ok) (R.heads (join e))
convert cs cv (meet p ok j) = CType (C.sorts (equations (from-context cs)) p ok) (R.heads j)

private
  @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set)
                → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
  transport₂ _ refl refl q = q


-- Compare two paths out of the original branch context. First
-- solve and then substitute, or substitute and solve again. Agreement
-- of the substitutions transports both the body and its dependent type.
record Square {α β γ : Scope Name} {r : RScope Name}
  (δ : α ⇒ β) (τ : α ⇒ γ) (Ξ : Context γ)
  (Θ : Context β) (eqs : TelescopicEq β r) : Set where
  constructor square
  field
    @0 scope : Scope Name
    @0 target : Context scope
    @0 steps : UnificationSteps Θ eqs target (TelEq TSNil TSNil EmptyTel)
    @0 factor : γ ⇒ scope
    @0 typed : CtxSubst factor Ξ target
    @0 commutes : composeSubst τ factor ≡ composeSubst δ (unifStepsSubst (singScope Θ) steps)

-- A solver may fail at any leaf. It can only succeed by producing
-- the same proof a caller would supply by hand.
record Solver : Set₁ where
  field
    @0 cast : ∀ {α β} {Γ : Context α} {a b} (σ : α ⇒ β) (Δ : Context β)
      (cv : Γ ⊢ a ≅ᵀ b) → TCM (Cast σ Δ cv)
    @0 conflict : ∀ {α r} (Θ : Context α) (eqs : TelescopicEq α r) →
      TCM (UnificationStops Θ eqs)
    @0 refine : ∀ {α β γ r s} {Γ : Context α} {Ξ : Context γ} {e : TelescopicEq α r}
      (source : UnificationSteps Γ e Ξ (TelEq TSNil TSNil EmptyTel))
      (δ : α ⇒ β) (Θ : Context β) (eqs : TelescopicEq β s) →
      TCM (Square δ (unifStepsSubst (singScope Γ) source) Ξ Θ eqs)

record Goal : Set₁ where
  constructor goal
  field
    @0 Evidence : Set
    @0 attempt : Solver → TCM Evidence
open Goal public

private
  @0 done : Goal
  done = goal ⊤ (λ _ → return tt)

  infixr 4 _and-goal_
  @0 _and-goal_ : Goal → Goal → Goal
  p and-goal q = goal (Evidence p × Evidence q) λ solver → do
    l ← attempt p solver
    r ← attempt q solver
    return (l , r)

  -- The body goal depends on the selected target scope and factor.
  @0 after : ∀ {A : Set} → (Solver → TCM A) → (A → Goal) → Goal
  after first next = goal (Σ[ x ∈ _ ] Evidence (next x)) λ solver → do
    x ← first solver
    h ← attempt (next x) solver
    return (x , h)

-- Compute obligations from the derivation, lifting the substitution
-- under each binder. Casts and open unification require local
-- evidence. The target trace need not repeat the source steps.
@0 planTerm :
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α} {u : Term α} {a : Type α}
  → Γ ⊢ u ∶ a → Goal
@0 planTermS :
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {us : TermS α rβ} {tel : Telescope α rβ}
  → Γ ⊢ˢ us ∶ tel → Goal
@0 planBranch :
    {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c}
  → TyBranch Γ (sigData sig d) pars ixs u rt b → Goal
@0 planBranches :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs}
  → TyBranches Γ (sigData sig d) pars ixs u rt bs → Goal

planTerm σ Δ TyTVar = done
planTerm σ Δ TyDef = done
planTerm σ Δ (TyData tp ti) = planTermS σ Δ tp and-goal planTermS σ Δ ti
planTerm σ Δ (TyRec tp) = planTermS σ Δ tp
planTerm σ Δ (TyDataCon tu) = planTermS σ Δ tu
planTerm σ Δ (TyRecCon ta) = planTermS σ Δ ta
planTerm σ Δ (TyLam {x = x} {a = a} tu) =
  planTerm (liftBindSubst σ) (Δ , x ∶ substType σ a) tu
planTerm σ Δ (TyApp tu tv) = planTerm σ Δ tu and-goal planTerm σ Δ tv
planTerm σ Δ (TyCase {x = x} {d = d} {pars = pars} _ tm tbs tu) =
  planTerm (liftBindSubst (substExtScopeKeep (sing (dataIxScope d)) σ))
    (caseMotiveCtx Δ d (sigData sig d) (sing (dataIxScope d)) (substTermS σ pars) x) tm and-goal
  (planBranches σ Δ tbs and-goal planTerm σ Δ tu)
planTerm σ Δ (TyProj _ _ tr) = planTerm σ Δ tr
planTerm σ Δ {u = TPi q x a b} (TyPi lu lv tu tv) =
  let τ = liftBindSubst {x = x} {y = x} σ
      Θ = Δ , x ∶ substType σ a
  in planTerm σ Δ lu and-goal (planTerm τ Θ lv and-goal (planTerm σ Δ tu and-goal planTerm τ Θ tv))
planTerm σ Δ (TyType tl) = planTerm σ Δ tl
planTerm σ Δ (TyProp tl) = planTerm σ Δ tl
planTerm σ Δ (TySSet tl) = planTerm σ Δ tl
planTerm σ Δ TyInf = done
planTerm σ Δ TyPropInf = done
planTerm σ Δ TySSetInf = done
planTerm σ Δ TyLevel = done
planTerm σ Δ TyLZero = done
planTerm σ Δ (TyLSuc tu) = planTerm σ Δ tu
planTerm σ Δ (TyLMax tu tv) = planTerm σ Δ tu and-goal planTerm σ Δ tv
planTerm σ Δ (TyPrimTy _) = done
planTerm σ Δ (TyLit _) = done
planTerm σ Δ {u = TLet x u _} (TyLet {a = a} tu tv) =
  planTerm σ Δ tu and-goal planTerm (liftBindSubst σ) (CtxLet Δ x (substTerm σ u) (substType σ a)) tv
planTerm σ Δ (TyAnn dl ta tu) = planTerm σ Δ dl and-goal (planTerm σ Δ ta and-goal planTerm σ Δ tu)
planTerm σ Δ (TyConv tu cv) = planTerm σ Δ tu and-goal goal (Cast σ Δ cv) (λ solver → Solver.cast solver σ Δ cv)

planTermS σ Δ TyNil = done
planTermS σ Δ (TyCons tu tus) = planTerm σ Δ tu and-goal planTermS σ Δ tus

planBranch {d = d} σ Δ {pars = pars} (TyBBranch c _ tr) =
  planTerm (substExtScopeKeep (sing (dataFieldScope c)) σ)
    (branchCtx Δ (sigCons sig d c) (substTermS σ pars)) tr
planBranch σ Δ (TyBBranchRed _ _ _ tr) = planTerm σ Δ tr
planBranch σ Δ (TyBAbsurdRed _ _ _ _) = done
planBranch {d = d} σ Δ {Γ} {pars} {ixs} (TyBBranchUnify c _ {Γ' = Ξ} steps h) =
  let con = sigCons sig d c
      rf = sing (dataFieldScope c)
      Θ = branchCtx Δ con (substTermS σ pars)
      eqs = branchIndexEq Δ (sigData sig d) con rf (substTermS σ pars) (substTermS σ ixs)
  in after (λ solver → Solver.refine solver steps (substExtScopeKeep rf σ) Θ eqs)
       (λ sq → planTerm (Square.factor sq) (Square.target sq) h)
planBranch {d = d} σ Δ {pars = pars} {ixs} (TyBAbsurd c _) =
  let con = sigCons sig d c
      ps = substTermS σ pars
      Θ = branchCtx Δ con ps
      eqs = branchIndexEq Δ (sigData sig d) con (sing (dataFieldScope c)) ps (substTermS σ ixs)
  in goal (UnificationStops Θ eqs) (λ solver → Solver.conflict solver Θ eqs)

planBranches σ Δ TyBsNil = done
planBranches σ Δ (TyBsCons tb tbs) = planBranch σ Δ tb and-goal planBranches σ Δ tbs

@0 NeedsTerm :
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α} {u : Term α} {a : Type α}
  → Γ ⊢ u ∶ a → Set
NeedsTerm σ Δ h = Evidence (planTerm σ Δ h)

@0 NeedsTermS :
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {us : TermS α rβ} {tel : Telescope α rβ}
  → Γ ⊢ˢ us ∶ tel → Set
NeedsTermS σ Δ h = Evidence (planTermS σ Δ h)

@0 NeedsBranch :
    {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c}
  → TyBranch Γ (sigData sig d) pars ixs u rt b → Set
NeedsBranch σ Δ h = Evidence (planBranch σ Δ h)

@0 NeedsBranches :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    (σ : α ⇒ β) (Δ : Context β) {Γ : Context α}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs}
  → TyBranches Γ (sigData sig d) pars ixs u rt bs → Set
NeedsBranches σ Δ h = Evidence (planBranches σ Δ h)


-- The algebra for motives, projections and branch results follows
-- ConversionSubst. No global conversion or unification record is used.
@0 TyTerm-local :
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u : Term α} {a : Type α}
  → CtxSubst σ Γ Δ → (h : Γ ⊢ u ∶ a) → NeedsTerm σ Δ h
  → Δ ⊢ substTerm σ u ∶ substType σ a

@0 TyTermS-local :
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    {us : TermS α rβ} {tel : Telescope α rβ}
  → CtxSubst σ Γ Δ → (h : Γ ⊢ˢ us ∶ tel) → NeedsTermS σ Δ h
  → Δ ⊢ˢ substTermS σ us ∶ substTelescope σ tel

@0 TyBranch-local :
    {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c}
  → CtxSubst σ Γ Δ → (h : TyBranch Γ (sigData sig d) pars ixs u rt b) → NeedsBranch σ Δ h
  → TyBranch Δ (sigData sig d) (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
             (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) rt)
             (substBranch σ b)

@0 TyBranches-local :
    {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
    {pars : TermS α (dataParScope d)}
    {ixs : TermS α (dataIxScope d)} {u : Term α}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs}
  → CtxSubst σ Γ Δ → (h : TyBranches Γ (sigData sig d) pars ixs u rt bs) → NeedsBranches σ Δ h
  → TyBranches Δ (sigData sig d) (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
               (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep (sing (dataIxScope d)) σ)) rt)
               (substBranches σ bs)

TyTerm-local cs TyTVar _ = ctxSubst-apply cs _
TyTerm-local {σ = σ} {Δ = Δ} {u = TDef f} _ TyDef _ =
  transport (λ ty → Δ ⊢ TDef f ∶ ty) (sym (subst-getType σ f)) TyDef
TyTerm-local {σ = σ} {Δ = Δ} {u = TData d pars ixs} cs (TyData tp ti) (htp , hti) =
  transport (λ ty → Δ ⊢ TData d (substTermS σ pars) (substTermS σ ixs) ∶ ty)
            (sym (trans (subst-sortType σ (instDataSort (sigData sig d) pars))
                        (cong sortType (subst-instDataSort σ (sigData sig d) pars))))
            (TyData (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataParTel σ (sigData sig d)) (TyTermS-local cs tp htp))
                    (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instDataIxTel σ (sigData sig d) pars) (TyTermS-local cs ti hti)))
TyTerm-local {σ = σ} {Δ = Δ} {u = TRec rn pars} cs (TyRec tp) htp =
  transport (λ ty → Δ ⊢ TRec rn (substTermS σ pars) ∶ ty)
            (sym (trans (subst-sortType σ (instRecSort (sigRecs sig rn) pars))
                        (cong sortType (subst-instRecSort σ (sigRecs sig rn) pars))))
            (TyRec (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecParTel σ (sigRecs sig rn)) (TyTermS-local cs tp htp)))
TyTerm-local {σ = σ} {Δ = Δ} {u = TDataCon {d = d} c us} cs (TyDataCon {pars = pars} tu) htu =
  transport (λ ty → Δ ⊢ TDataCon c (substTermS σ us) ∶ ty)
            (sym (subst-dataConstructorType σ (sigData sig d) (sigCons sig d c) pars us))
            (TyDataCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instConIndTel σ (sigCons sig d c) pars) (TyTermS-local cs tu htu)))
TyTerm-local {σ = σ} {Δ = Δ} {u = TRecCon rn args} cs (TyRecCon {pars = pars} ta) hta =
  transport (λ ty → Δ ⊢ TRecCon rn (substTermS σ args) ∶ ty)
            (sym (subst-recordConstructorType σ (sigRecs sig rn) pars))
            (TyRecCon (transport (λ tel → Δ ⊢ˢ _ ∶ tel) (subst-instRecConArgTel σ (sigRecs sig rn) pars) (TyTermS-local cs ta hta)))
TyTerm-local {σ = σ} {Δ = Δ} {a = El _ (TPi q x a@(El _ _) b@(El _ _))} cs (TyLam tu) htu =
  transport (λ s → Δ ⊢ TLam x _ ∶ El s (TPi q x (substType σ a) (substType (liftBindSubst {x = x} {y = x} σ) b)))
            (sym (substSort-piSort {x = x} σ (typeSort a) (typeSort b)))
            (TyLam (TyTerm-local (ctxSubst-keep-extend {x = x} cs a) tu htu))
TyTerm-local {σ = σ} {Γ = Γ} {Δ = Δ} {u = TApp _ v} cs (TyApp {x = x} {c = c} tu tv) (htu , htv) =
  transport (λ ty → Δ ⊢ TApp _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) v c))
            (TyApp (TyTerm-local cs tu htu) (TyTerm-local cs tv htv))
TyTerm-local {σ = σ} {Γ = Γ} {Δ = Δ} {u = TCase {x = x} d _ scrut cases ret@(El sret tret)} cs (TyCase {pars = pars} {ixs = ixs} pe tm tbs tu) (htm , htbs , htu) =
  let dt   = sigData sig d
      ri   = sing (dataIxScope d)
      τm   = liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)
      pe'  : propElimOk (instDataSort dt (substTermS σ pars))
                        (typeSort (substType τm ret))
                        (substBranches σ cases) ≡ True
      pe'  = trans (cong (λ s → propElimOk s (typeSort (substType τm ret)) (substBranches σ cases))
                         (sym (subst-instDataSort σ dt pars)))
                   (trans (subst-propElimOk σ τm (instDataSort dt pars) sret cases) pe)
      tm'  = transport (λ ty → caseMotiveCtx Δ d dt ri (substTermS σ pars) x ⊢ substTerm τm tret ∶ ty)
                       (subst-sortType τm sret)
                       (TyTerm-local (ctxSubst-caseMotiveCtx {x = x} d dt ri pars cs) tm htm)
      tu'  = transport (λ s → Δ ⊢ substTerm σ scrut ∶ El s (TData d (substTermS σ pars) (substTermS σ ixs)))
                       (subst-instDataSort σ dt pars)
                       (TyTerm-local cs tu htu)
  in transport (λ ty → Δ ⊢ TCase {x = x} d ri (substTerm σ scrut) (substBranches σ cases) (substType τm ret) ∶ ty)
               (sym (subst-caseReturnType {x = x} σ Γ Δ ri scrut ixs ret))
               (TyCase pe' tm' (TyBranches-local cs tbs htbs) tu')
TyTerm-local {σ = σ} {Γ = Γ} {Δ = Δ} {u = TProj {rn = rn} u f} cs (TyProj {rsort = rsort} {instPars = pars} rfields pp tr) htr =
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
               (TyProj rfields pp' (TyTerm-local cs tr htr))
TyTerm-local {σ = σ} {Δ = Δ} {u = TPi q x (El k u) (El l v)} cs (TyPi lu lv tu tv) (hlu , hlv , htu , htv) =
  let tu' = transport (λ ty → Δ ⊢ substTerm σ u ∶ ty) (subst-sortType σ k) (TyTerm-local cs tu htu)
      tv' = transport (λ ty → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ substTerm (liftBindSubst {x = x} {y = x} σ) v ∶ ty)
                      (subst-sortType (liftBindSubst {x = x} {y = x} σ) l)
                      (TyTerm-local (ctxSubst-keep-extend {x = x} cs (El k u)) tv htv)
  in transport (λ ty → Δ ⊢ TPi q x (El (substSort σ k) (substTerm σ u)) (El (substSort (liftBindSubst {x = x} {y = x} σ) l) (substTerm (liftBindSubst {x = x} {y = x} σ) v)) ∶ ty)
               (sym (trans (subst-sortType σ (piSort k l))
                           (cong sortType (substSort-piSort {x = x} σ k l))))
               (TyPi
                 (transport (λ z → Δ ⊢ z ∶ levelType) (subst-annotationLevel σ k) (TyTerm-local cs lu hlu))
                 (transport (λ z → Δ , x ∶ El (substSort σ k) (substTerm σ u) ⊢ z ∶ levelType)
                   (subst-annotationLevel (liftBindSubst {x = x} {y = x} σ) l) (TyTerm-local (ctxSubst-keep-extend {x = x} cs (El k u)) lv hlv))
                 tu' tv')
TyTerm-local cs (TyType tl) htl = TyType (TyTerm-local cs tl htl)
TyTerm-local cs (TyProp tl) htl = TyProp (TyTerm-local cs tl htl)
TyTerm-local cs (TySSet tl) htl = TySSet (TyTerm-local cs tl htl)
TyTerm-local _ TyInf _ = TyInf
TyTerm-local _ TyPropInf _ = TyPropInf
TyTerm-local _ TySSetInf _ = TySSetInf
TyTerm-local _ TyLevel _ = TyLevel
TyTerm-local _ TyLZero _ = TyLZero
TyTerm-local cs (TyLSuc tu) htu = TyLSuc (TyTerm-local cs tu htu)
TyTerm-local cs (TyLMax tu tv) (htu , htv) = TyLMax (TyTerm-local cs tu htu) (TyTerm-local cs tv htv)
TyTerm-local _ (TyPrimTy pt) _ = TyPrimTy pt
TyTerm-local _ (TyLit lit) _ = TyLit lit
TyTerm-local {σ = σ} {Γ = Γ} {Δ = Δ} {u = TLet x u _} cs (TyLet {a = a} {b = b} tu tv) (htu , htv) =
  transport (λ ty → Δ ⊢ TLet x _ _ ∶ ty)
            (sym (substType-substTop {x = x} σ (singScope Γ) (singScope Δ) u b))
            (TyLet (TyTerm-local cs tu htu) (TyTerm-local (ctxSubst-keep-let {x = x} cs u a) tv htv))
TyTerm-local {σ = σ} {Δ = Δ} cs (TyAnn {a = El s v} dl ta tu) (hdl , hta , htu) =
  TyAnn (transport (λ l → Δ ⊢ l ∶ levelType) (subst-annotationLevel σ s) (TyTerm-local cs dl hdl))
        (transport (λ ty → Δ ⊢ substTerm σ v ∶ ty) (subst-sortType σ s) (TyTerm-local cs ta hta))
        (TyTerm-local cs tu htu)
TyTerm-local cs (TyConv tu cv) (htu , hcv) = TyConv (TyTerm-local cs tu htu) (convert cs cv hcv)

TyTermS-local _ TyNil _ = TyNil
TyTermS-local {σ = σ} {Γ = Γ} {Δ = Δ} {us = TSCons u _} {tel = ExtendTel _ x _ tel} cs (TyCons tu tus) (htu , htus) =
  TyCons (TyTerm-local cs tu htu)
         (transport (λ tel' → Δ ⊢ˢ _ ∶ tel')
                    (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel)
                    (TyTermS-local cs tus htus))

TyBranch-local {d = d} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {pars = pars} {rt = rt} cs (TyBBranch c rhs tr) htr =
  let con = sigCons sig d c
      rf  = sing (dataFieldScope c)
      ri  = sing (dataIxScope d)
  in TyBBranch c (substTerm (substExtScopeKeep rf σ) rhs)
       (transport (λ ty → branchCtx Δ con (substTermS σ pars) ⊢ _ ∶ ty)
                  (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars rt)
                  (TyTerm-local (ctxSubst-branchCtx con rf pars cs) tr htr))
TyBranch-local {d = d} {x = x} {σ = σ} {Γ = Γ} {Δ = Δ} {ixs = ixs} {u = u} {rt = rt} cs (TyBBranchRed c rhs {args₀ = args₀} r tr) htr =
  let rf = sing (dataFieldScope c)
      ri = sing (dataIxScope d)
  in TyBBranchRed c (substTerm (substExtScopeKeep rf σ) rhs) (ReducesTo-subst-TDataCon cs r)
       (transport₂ (λ t' ty' → Δ ⊢ t' ∶ ty')
                   (substTerm-extSubst σ (singScope Γ) (singScope Δ) rf args₀ rhs)
                   (subst-caseReturnType {x = x} σ Γ Δ ri u ixs rt)
                   (TyTerm-local cs tr htr))
TyBranch-local cs (TyBAbsurdRed c c₀ r neq) _ =
  TyBAbsurdRed c c₀ (ReducesTo-subst-TDataCon cs r) neq
TyBranch-local {d = d} {x = x} {σ = σ} {Γ} {Δ} {pars} {rt = rt} cs
  (TyBBranchUnify c rhs steps tr) (sq , h) =
  let con = sigCons sig d c
      rf = sing (dataFieldScope c)
      ri = sing (dataIxScope d)
      δ = substExtScopeKeep rf σ
      τ = unifStepsSubst (singScope (branchCtx Γ con pars)) steps
      υ = unifStepsSubst (singScope (branchCtx Δ con (substTermS σ pars))) (Square.steps sq)
      ρ = Square.factor sq
      a = branchReturnType Γ c con rf pars rt
      e = Square.commutes sq
      term = trans (substTerm-comp τ ρ rhs)
        (trans (cong (λ ψ → substTerm ψ rhs) e) (sym (substTerm-comp δ υ rhs)))
      ty = trans (substType-comp τ ρ a)
        (trans (cong (λ ψ → substType ψ a) e)
          (trans (sym (substType-comp δ υ a))
            (cong (substType υ) (subst-branchReturnType {x = x} σ Γ Δ c con rf ri pars rt))))
  in TyBBranchUnify c (substTerm δ rhs) (Square.steps sq)
       (transport₂ (λ t b → Square.target sq ⊢ t ∶ b) term ty (TyTerm-local (Square.typed sq) tr h))
TyBranch-local _ (TyBAbsurd c _) stops = TyBAbsurd c stops

TyBranches-local _ TyBsNil _ = TyBsNil
TyBranches-local cs (TyBsCons tb tbs) (htb , htbs) =
  TyBsCons (TyBranch-local cs tb htb) (TyBranches-local cs tbs htbs)
