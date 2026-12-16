{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck using (buildGlobals)
open import Agda.Core.Metatheory.ConversionSubst using
  (lookupBranch-subst-just; substTerm-extKeep-extSubst-closed; substTerm-liftBind-cons-closed)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCCaseBranch; EvCAppBeta; EvCLam; EvCLSuc)
import Agda.Core.Metatheory.StoredCalls as Stored

module Agda.Core.Metatheory.SelectedCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Select {{@0 sig : Signature}} {g : List CallEdge} {caller : Nat} {ar : Index} where
  module C = Stored.Read rs {{sig}}
  module N = C.Navigate {g} {caller} {ar}

  -- A successful lookup determines a path to the exact open subderivation.
  -- Keep the branch equations indexed by the original scrutinee variable.
  record Hit {α gd} {env : SizeEnv α} {ps row v d cs} {bs : Branches α d cs}
      (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
      (c : NameDataCon d) (r : Singleton (dataFieldScope c))
      (body : Term (α ◂▸ dataFieldScope c)) : Set where
    constructor hit
    field
      position : Nat
      coverage : TermCallsCovered g caller ar gd
        (extendSizeEnvR r (descRow row) env) (branchPatEqs d c r v ps) body
      at-position : N.branch position tab ≡ Just (C.found coverage)

  @0 select : ∀ {α gd} {env : SizeEnv α} {ps row v d cs} {bs : Branches α d cs}
    (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
    (c : NameDataCon d) {r body} → lookupBranch bs c ≡ Just (r , body) → Hit tab c r body
  select TCBsNil c ()
  select (TCBsCons (TCBBranch h r {rhs = rhs} p) rest) c eq with decNamesInR h c
  ... | True ⟨ refl ⟩ = finish eq
    where
      finish : ∀ {r' b'} → Just (r , rhs) ≡ Just (r' , b') →
        Hit (TCBsCons (TCBBranch h r p) rest) h r' b'
      finish refl = hit zero p refl
  ... | False ⟨ _ ⟩ with select rest c eq
  ...   | hit n q at = hit (suc n) q at
  select (TCBsCons (TCBAbsurd h r) rest) c eq with decNamesInR h c
  ... | True ⟨ refl ⟩ = impossible eq
    where
      impossible : ∀ {A B : Set} {x : A} → Nothing ≡ Just x → B
      impossible ()
  ... | False ⟨ _ ⟩ with select rest c eq
  ...   | hit n q at = hit (suc n) q at

  -- Recover the open branch from evaluation of the closed case. The RHS
  -- runs with the actual fields appended to the original substitution.
  record Entry {α gd} {env : SizeEnv α} {ps row v d} {bs : Branches α d (AllNameCon d)}
      (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
      (θ : Subst α mempty) (scrut target : Term mempty) : Set where
    constructor entered
    field
      con : NameDataCon d
      fields : TermS mempty (dataFieldScope con)
      scope : Singleton (dataFieldScope con)
      rhs : Term (α ◂▸ dataFieldScope con)
      evaluated : EvalC scrut (TDataCon {d = d} con fields)
      open-lookup : lookupBranch bs con ≡ Just (scope , rhs)
      selected : Hit tab con scope rhs
      same-target : substTerm (extSubst θ fields) rhs ≡ target

  -- This can be used before evaluating the chosen body, including when
  -- the body itself contains the recursive call whose termination is at issue.
  @0 enter : ∀ {α gd} {env : SizeEnv α} {ps row v d} {bs : Branches α d (AllNameCon d)}
    (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
    (θ : Subst α mempty) {scrut} (c : NameDataCon d) {args r body} →
    EvalC scrut (TDataCon {d = d} c args) →
    lookupBranch (substBranches θ bs) c ≡ Just (r , body) →
    Entry tab θ scrut (substTerm (extSubst SNil args) body)
  enter {bs = bs} tab θ c {args} {r} scr lookup-eq
    with lookupBranch-subst-just θ bs c lookup-eq
  ... | body , (here , eq) =
    entered c args r body scr here (select tab c here)
      (trans (substTerm-extKeep-extSubst-closed r θ args body)
             (cong (substTerm (extSubst SNil args)) eq))

  record Visit {α gd} {env : SizeEnv α} {ps row v d} {bs : Branches α d (AllNameCon d)}
      (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
      (θ : Subst α mempty) (scrut result : Term mempty) : Set where
    constructor visit
    field
      {target} : Term mempty
      entry : Entry tab θ scrut target
      runs : EvalC (substTerm (extSubst θ (Entry.fields entry)) (Entry.rhs entry)) result
    open Entry entry public

  @0 from-eval : ∀ {α gd} {env : SizeEnv α} {ps row v d} {bs : Branches α d (AllNameCon d)}
    (tab : BranchesCallsCovered g caller ar gd env ps row v bs)
    (θ : Subst α mempty) {scrut result y r m} →
    EvalC (TCase {x = y} d r scrut (substBranches θ bs) m) result →
    Visit tab θ scrut result
  from-eval tab θ {result = result}
    (EvCCaseBranch {c = c} scr lookup-eq run) =
    let e = enter tab θ c scr lookup-eq
    in visit e (transport (λ t → EvalC t result) (sym (Entry.same-target e)) run)

  -- Both direct case rules expose the same interface. Keep the link
  -- between lookup in the table and navigation from the enclosing node.
  record Case (node : C.Focus g caller ar) : Set where
    constructor at-case
    field
      {α} : Scope Name
      {d} : NameData
      {gd} : Order
      {env} : SizeEnv α
      {ps} : List (PatEq α)
      {row} : SizeRow
      {v} : Maybe (NameIn α)
      {bs} : Branches α d (AllNameCon d)
      {y} : Name
      {r} : Singleton (dataIxScope d)
      {u} : Term α
      {m} : Type (α ◂▸ dataIxScope d ▸ y)
      source : TermCallsCovered g caller ar gd env ps (TCase {x = y} d r u bs m)
      origin : node ≡ C.found source
      table : BranchesCallsCovered g caller ar gd env ps row v bs
      navigate : ∀ i → N.next (Stored.arm i) node ≡ N.branch i table

    term : Term α
    term = TCase {x = y} d r u bs m

    @0 follow : (θ : Subst α mempty) {result : Term mempty} →
      EvalC (substTerm θ term) result → Visit table θ (substTerm θ u) result
    follow θ ev = from-eval table θ ev

    @0 reaches : ∀ {θ scrut target} (w : Entry table θ scrut target) →
      N.next (Stored.arm (Hit.position (Entry.selected w))) node ≡
        Just (C.found (Hit.coverage (Entry.selected w)))
    reaches w = trans (navigate _) (Hit.at-position (Entry.selected w))

  @0 inspect : (p : C.Focus g caller ar) → Maybe (Case p)
  inspect (C.found p@(TCCaseVar {x = y} _ r v {m = m} _ tab)) =
    Just (at-case {y = y} {r = r} {u = TVar v} {m = m} p refl tab (λ _ → refl))
  inspect (C.found p@(TCCaseTerm {x = y} _ r {u} {m = m} _ _ tab)) =
    Just (at-case {y = y} {r = r} {u = u} {m = m} p refl tab (λ _ → refl))
  inspect _ = Nothing

  -- Pair an open coverage derivation with its closing substitution. This
  -- retains enough information to follow a lambda without evaluating its body.
  data Closed (target : Term mempty) : Set where
    close : ∀ {α gd} {env : SizeEnv α} {ps t} →
      TermCallsCovered g caller ar gd env ps t →
      (θ : Subst α mempty) → substTerm θ t ≡ target → Closed target

  @0 focus : ∀ {t} → Closed t → C.Focus g caller ar
  focus (close p _ _) = C.found p

  @0 branch-body : ∀ {α gd} {env : SizeEnv α} {ps row v d} {bs : Branches α d (AllNameCon d)}
    {tab : BranchesCallsCovered g caller ar gd env ps row v bs}
    {θ scrut target} → Entry tab θ scrut target → Closed target
  branch-body {θ = θ} e =
    close (Hit.coverage (Entry.selected e)) (extSubst θ (Entry.fields e)) (Entry.same-target e)

  record Applied {u} (before : Closed u) (arg : Term mempty) : Set where
    constructor applied
    field
      target : Term mempty
      after : Closed target
      path : N.next Stored.under-lambda (focus before) ≡ Just (focus after)
      resume : ∀ {z} → EvalC target z → EvalC (TApp u arg) z
      body-eval : ∀ {z} → EvalC (TApp u arg) z → EvalC target z

  @0 apply-body : ∀ {u} (before : Closed u) (arg : Term mempty) → Maybe (Applied before arg)
  apply-body {u} (close (TCLam {x = x} {body = b} p) θ same) a =
    Just (applied (substTerm (θ ▹ x ↦ a) b) (close p (θ ▹ x ↦ a) refl) refl
      (λ {z} ev → transport (λ t → EvalC (TApp t a) z) same
        (EvCAppBeta EvCLam (transport (λ t → EvalC t z) eq ev)))
      (λ {z} ev → body (transport (λ t → EvalC (TApp t a) z) (sym same) ev)))
    where
      eq = substTerm-liftBind-cons-closed θ a b

      body : ∀ {z} → EvalC (TApp (substTerm θ (TLam x b)) a) z →
        EvalC (substTerm (θ ▹ x ↦ a) b) z
      body {z} (EvCAppBeta EvCLam ev) = transport (λ t → EvalC t z) (sym eq) ev
  apply-body _ _ = Nothing

  -- A successor is already a weak-head value. Observing its predecessor
  -- is an additional operation used by numeric level interpretation.
  record Successor {u} (before : Closed u) : Set where
    constructor successor
    field
      argument : Term mempty
      observed : EvalC u (TLSuc argument)
      inside : Closed argument
      path : N.next Stored.under-suc (focus before) ≡ Just (focus inside)

  @0 observe-suc : ∀ {u} (before : Closed u) → Maybe (Successor before)
  observe-suc (close (TCLSuc {u = b} p) θ same) =
    Just (successor (substTerm θ b)
      (transport (λ t → EvalC t (TLSuc (substTerm θ b))) same EvCLSuc)
      (close p θ refl) refl)
  observe-suc _ = Nothing
