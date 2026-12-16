{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SpineReplay
open import Agda.Core.Metatheory.SizeDomain using (Domain)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
import Agda.Core.Metatheory.MeasuredArguments as MA

module Agda.Core.Metatheory.SpineFrames
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain)
  (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set)
  (v : Measures.VecVal D) (g : List CallEdge) (caller : Nat) (ar : Index) where

private open module @0 G = Globals globals
module O = MA.Observe D Rank
private variable
  @0 α : Scope Name
  gd : Order
  env : SizeEnv α
  ps : List (PatEq α)
  θ : Subst α mempty
  t : Term α
  rows : List SizeRow
  xs : List (Term mempty)
  src : Term mempty

-- Bind each pending row to the actual closed argument. The rows stay
-- fixed even when a branch adds fields to the local environment.
data Argument : Term mempty → Set where
  supplied : ∀ {α} {env : SizeEnv α} {ps e} →
    TermCallsCovered g caller ar OUn env ps e →
    (θ : Subst α mempty) → O.Env v env θ → Argument (substTerm θ e)

data Aligned : List SizeRow → List (Term mempty) → Set where
  nil : Aligned [] []
  push : ∀ {r a} → Argument a → O.Sound v r a → Aligned rows xs → Aligned (r ∷ rows) (a ∷ xs)

record Frame (src : Term mempty) {α gd} {env : SizeEnv α} {ps rows t}
    (p : SpineCallsCovered g caller ar gd env ps rows t)
    (θ : Subst α mempty) (xs : List (Term mempty)) : Set where
  constructor frame
  field
    @0 bindings : O.Env v env θ
    @0 pending : Aligned rows xs
    @0 replay : Same src (apps (substTerm θ t) xs)
open Frame public

module Start {α} (env : SizeEnv α) (ps : List (PatEq α)) (θ : Subst α mempty) where
  module S = O.InScope ar env ps θ v

  @0 Supported : List (Term α) → Set
  Supported [] = ⊤
  Supported (a ∷ args) = S.Supported a × Supported args

  @0 align : ∀ args → ListCallsCovered g caller ar env ps args → O.Env v env θ → Supported args →
    Aligned (map (termSizeRow ar env ps) args) (map (substTerm θ) args)
  align [] TCLNil _ _ = nil
  align (a ∷ args) (TCLCons q qs) ρ (p , rest) =
    push (supplied q θ ρ) (S.sound a ρ p) (align args qs ρ rest)

  @0 begin : ∀ (t h : Term α) args → unAppSpine t ≡ (h , args) →
    ListCallsCovered g caller ar env ps args →
    (p : SpineCallsCovered g caller ar gd env ps (map (termSizeRow ar env ps) args) h) →
    O.Env v env θ → Supported args → Frame (substTerm θ t) p θ (map (substTerm θ) args)
  begin t h args eq qs p ρ ok = frame ρ (align args qs ρ ok) (equal (sym (original θ t eq)))

@0 consume : ∀ {x r} {body : Term (α ▸ x)} {a}
  {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
  {p : SpineCallsCovered g caller ar gd (SEExtend r env)
    (weakenPatEqs (subBindDrop subRefl) ps) rows body} →
  Frame src (SCSLam {env = env} {eqs = ps} p) θ (a ∷ xs) →
  Frame src p (θ ▹ x ↦ a) xs
consume {xs = xs} {body = b} {a} {θ = θ} (frame ρ (push _ sound rest) ev) =
  frame (O.extend ρ sound) rest (compose ev (under xs (beta θ b a)))

@0 strip : ∀ {a : Type α} {env : SizeEnv α} {ps : List (PatEq α)}
  {t : Term α} {θ : Subst α mempty}
  {p : SpineCallsCovered g caller ar gd env ps rows t}
  {q : TypeCallsCovered g caller ar env ps a} →
  Frame src (SCSAnn p q) θ xs → Frame src p θ xs
strip {xs = xs} (frame ρ rest ev) = frame ρ rest (compose ev (under xs annotation))

@0 bind-let : ∀ {x} {b : Term (α ▸ x)} {e : Term α}
  {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
  {q : TermCallsCovered g caller ar OUn env ps e}
  {p : SpineCallsCovered g caller ar gd (SEExtend (termSizeRow ar env ps e) env)
    (weakenPatEqs (subBindDrop subRefl) ps) rows b} →
  Frame src (SCSLet q p) θ xs → O.InScope.Supported ar env ps θ v e →
  Frame src p (θ ▹ x ↦ substTerm θ e) xs
bind-let {xs = xs} {b = b} {e} {env} {ps} {θ} (frame ρ rest ev) ok =
  frame (O.InScope.let-body ar env ps θ v e ρ ok) rest (compose ev (under xs (local-let θ e b)))

-- Both case rules retain the caller's pending rows, including their
-- original closed terms. Field descent concerns only the new bindings.
module Case {α} {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
    {x : Name} {d : NameData} {r : Singleton (dataIxScope d)}
    {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)}
    {gd : Order} {rows : List SizeRow} where
  module S = O.InScope ar env ps θ v

  @0 enter : ∀ {e : Term α} {msc}
    {tab : BranchesSpineCallsCovered g caller ar gd env ps (termSizeRow ar env ps e) msc rows bs}
    (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)} {a : Domain.Carrier D} {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    (hit : lookupBranch bs c ≡ Just (rf , b)) →
    EvalC (substTerm θ e) (TDataCon {d = d} c fields) →
    O.Env v env θ → Aligned rows xs →
    Same src (apps (substTerm θ (TCase {x = x} d r e bs m)) xs) →
    S.Supported e → Rank (substTerm θ e) [] a → O.Smaller a fields →
    Frame src (select tab c hit) (extSubst θ fields) xs
  enter {xs = xs} {e = e} c {fields} {rf = rf} hit scr ρ pending ev ok ranked smaller =
    frame (S.branch e rf fields ρ ok ranked smaller) pending
      (compose ev (under xs (open-case θ e c scr hit)))

  private
    @0 Motive : Set
    Motive = TypeCallsCovered g caller ar
      (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
      (weakenPatEqs (subBindDrop (subExtScope r subRefl)) ps) m

  @0 variable-case : ∀ {i} {q : Motive}
    {tab : BranchesSpineCallsCovered g caller ar gd env ps (lookupSizeEnv env i) (Just i) rows bs}
    (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)} {a : Domain.Carrier D} {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    (hit : lookupBranch bs c ≡ Just (rf , b)) →
    Frame src (SCSCaseVar d r i q tab) θ xs →
    EvalC (substTerm θ (TVar i)) (TDataCon {d = d} c fields) →
    Rank (substTerm θ (TVar i)) [] a → O.Smaller a fields →
    Frame src (select tab c hit) (extSubst θ fields) xs
  variable-case {i = i} {tab = tab} c hit (frame ρ pending ev) scr =
    enter {e = TVar i} {tab = tab} c hit scr ρ pending ev tt

  @0 computed-case : ∀ {e} {p : TermCallsCovered g caller ar OUn env ps e} {q : Motive}
    {tab : BranchesSpineCallsCovered g caller ar gd env ps (termSizeRow ar env ps e) Nothing rows bs}
    (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)} {a : Domain.Carrier D} {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    (hit : lookupBranch bs c ≡ Just (rf , b)) →
    Frame src (SCSCaseTerm d r p q tab) θ xs →
    EvalC (substTerm θ e) (TDataCon {d = d} c fields) →
    S.Supported e → Rank (substTerm θ e) [] a → O.Smaller a fields →
    Frame src (select tab c hit) (extSubst θ fields) xs
  computed-case {e = e} {tab = tab} c hit (frame ρ pending ev) scr =
    enter {e = e} {tab = tab} c hit scr ρ pending ev

-- A route supplies local observations, never a proof that the residual
-- term evaluates. Its indices force it to follow the original certificate.
data Route : ∀ {α gd} {env : SizeEnv α} {ps rows t} →
  SpineCallsCovered g caller ar gd env ps rows t → Subst α mempty → List (Term mempty) → Set where
  done : ∀ {p : TermCallsCovered g caller ar gd env ps t} →
    Route (SCSDone p) θ []
  fallback : ∀ {p : TermCallsCovered g caller ar OUn env ps t} →
    Route (SCSDrop {gd = gd} {rs = rows} p) θ xs
  lam : ∀ {x r a} {b : Term (α ▸ x)} {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
    {p : SpineCallsCovered g caller ar gd (SEExtend r env)
      (weakenPatEqs (subBindDrop subRefl) ps) rows b} →
    Route p (θ ▹ x ↦ a) xs → Route (SCSLam {env = env} {eqs = ps} p) θ (a ∷ xs)
  ann : ∀ {a : Type α} {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty} {t : Term α}
    {p : SpineCallsCovered g caller ar gd env ps rows t} {q : TypeCallsCovered g caller ar env ps a} →
    Route p θ xs → Route (SCSAnn p q) θ xs
  local : ∀ {x} {b : Term (α ▸ x)} {e : Term α}
    {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
    {q : TermCallsCovered g caller ar OUn env ps e}
    {p : SpineCallsCovered g caller ar gd (SEExtend (termSizeRow ar env ps e) env)
      (weakenPatEqs (subBindDrop subRefl) ps) rows b} →
    O.InScope.Supported ar env ps θ v e → Route p (θ ▹ x ↦ substTerm θ e) xs →
    Route (SCSLet q p) θ xs
  by-var : ∀ {α x d r i a} {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
    {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)}
    {q : TypeCallsCovered g caller ar
      (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
      (weakenPatEqs (subBindDrop (subExtScope r subRefl)) ps) m}
    {tab : BranchesSpineCallsCovered g caller ar gd env ps (lookupSizeEnv env i) (Just i) rows bs}
    (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)}
    {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    (hit : lookupBranch bs c ≡ Just (rf , b)) →
    EvalC (substTerm θ (TVar i)) (TDataCon {d = d} c fields) →
    Rank (substTerm θ (TVar i)) [] a → O.Smaller a fields →
    Route (select tab c hit) (extSubst θ fields) xs →
    Route (SCSCaseVar d r i q tab) θ xs
  by-term : ∀ {α x d r e a} {env : SizeEnv α} {ps : List (PatEq α)} {θ : Subst α mempty}
    {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ x)}
    {p : TermCallsCovered g caller ar OUn env ps e}
    {q : TypeCallsCovered g caller ar
      (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
      (weakenPatEqs (subBindDrop (subExtScope r subRefl)) ps) m}
    {tab : BranchesSpineCallsCovered g caller ar gd env ps (termSizeRow ar env ps e) Nothing rows bs}
    (c : NameDataCon d) {fields : TermS mempty (dataFieldScope c)}
    {rf : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    (hit : lookupBranch bs c ≡ Just (rf , b)) →
    EvalC (substTerm θ e) (TDataCon {d = d} c fields) →
    O.InScope.Supported ar env ps θ v e → Rank (substTerm θ e) [] a → O.Smaller a fields →
    Route (select tab c hit) (extSubst θ fields) xs →
    Route (SCSCaseTerm d r p q tab) θ xs

-- At SCSDrop the checker resets the guard and checks just the head.
-- Keep the remaining applications in the evaluation statement.
record Exit (src : Term mempty) (initial : Order) : Set where
  constructor exit
  field
    {out-α} : Scope Name
    {out-env} : SizeEnv out-α
    {out-ps} : List (PatEq out-α)
    {out-t} : Term out-α
    {out-rows} : List SizeRow
    guard : Order
    args : List (Term mempty)
    substitution : Subst out-α mempty
    coverage : TermCallsCovered g caller ar guard out-env out-ps out-t
    policy : Either ((guard ≡ initial) × (args ≡ [])) (guard ≡ OUn)
    valid : O.Env v out-env substitution
    retained : Aligned out-rows args
    equivalent : Same src (apps (substTerm substitution out-t) args)

@0 follow : ∀ {p : SpineCallsCovered g caller ar gd env ps rows t} →
  Frame src p θ xs → Route p θ xs → Exit src gd
follow {gd = gd} {θ = θ} {p = SCSDone p} (frame ρ nil ev) done =
  exit gd [] θ p (Left (refl , refl)) ρ nil ev
follow {θ = θ} {xs = xs} {p = SCSDrop p} (frame ρ pending ev) fallback =
  exit OUn xs θ p (Right refl) ρ pending ev
follow f (lam rest) = follow (consume f) rest
follow f (ann rest) = follow (strip f) rest
follow f (local ok rest) = follow (bind-let f ok) rest
follow f (by-var c hit scr ranked small rest) =
  follow (Case.variable-case c hit f scr ranked small) rest
follow f (by-term c hit scr ok ranked small rest) =
  follow (Case.computed-case c hit f scr ok ranked small) rest


-- Require the route and argument support for the exact TCSpine proof.
data Plan {α gd} {env : SizeEnv α} {ps t} (θ : Subst α mempty) :
    TermCallsCovered g caller ar gd env ps t → Set where
  spine : ∀ {h args eq qs p} → Start.Supported env ps θ args →
    Route p θ (map (substTerm θ) args) → Plan θ (TCSpine h args eq qs p)

@0 execute : ∀ {p : TermCallsCovered g caller ar gd env ps t} →
  O.Env v env θ → Plan θ p → Exit (substTerm θ t) gd
execute {env = env} {ps} {t} {θ} {p = TCSpine h args eq qs p} ρ (spine ok route) =
  follow (Start.begin env ps θ t h args eq qs p ρ ok) route
