{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.CheckerCompleteness using
  (_≤F_; maxFuel; fLe-maxL; fLe-maxR; fLe-trans; fLe-refl)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
import Agda.Core.Metatheory.EvaluationFuel as EF
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SpineReplay using (select)
open import Agda.Core.Metatheory.SizeDomain using (Domain)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
open import Agda.Core.Metatheory.CheckedReduction using (evaluate)
import Agda.Core.Metatheory.SpineFrames as Frames

module Agda.Core.Metatheory.SpineRoutes
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain)
  (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set)
  (v : Measures.VecVal D) (g : List CallEdge) (caller : Nat) (ar : Index) where

private open module @0 G = Globals globals
module F = Frames D Rank v g caller ar

-- Compute the local facts still needed and a proof from those facts.
-- A blocked path has no solutions. In particular an absurd branch
-- cannot produce a route by discharging a trivial premise.
record Build (A : Set) : Set₁ where
  constructor build
  field
    Need : Set
    @0 solve : Need → A
open Build public

private
  @0 pure-proof : ∀ {A} → A → Build A
  pure-proof a = build ⊤ (λ _ → a)

  @0 blocked : ∀ {A} → Build A
  blocked = build ⊥ (λ ())

  @0 lift-proof : ∀ {A B} → (A → B) → Build A → Build B
  lift-proof f (build P k) = build P (λ p → f (k p))

  @0 request : ∀ {A : Set} (P : Set) → (P → Build A) → Build A
  request P k = build (Σ[ p ∈ P ] Need (k p)) (λ where (p , rest) → solve (k p) rest)

record Observation (d : NameData) (u : Term mempty) : Set where
  constructor seen
  field
    con : NameDataCon d
    fields : TermS mempty (dataFieldScope con)
    size : Domain.Carrier D
    evaluated : EvalC u (TDataCon {d = d} con fields)
    ranked : Rank u [] size
    smaller : F.O.Smaller size fields

private
  @0 lookup-proof : ∀ {A : Set} {α d} (bs : Branches α d (AllNameCon d))
    (c : NameDataCon d) →
    (∀ {rf b} → lookupBranch bs c ≡ Just (rf , b) → Build A) → Build A
  lookup-proof bs c k with lookupBranch bs c
  ... | Nothing = blocked
  ... | Just _ = k refl

-- Only reduce the scrutinee. A fuel limit bounds each lookup separately.
-- On failure we still have no observation, and hence no usable plan.
@0 search : Fuel → (d : NameData) (u : Term mempty) → Build (Observation d u)
search fl d u with evaluate fl u
... | Just (TDataCon {d = e} c fields , scr) with decNamesIn d e
...   | False ⟨ _ ⟩ = blocked
...   | True ⟨ refl ⟩ =
  build (Σ[ a ∈ Domain.Carrier D ] Rank u [] a × F.O.Smaller a fields)
    (λ where (a , ranked , small) → seen c fields a scr ranked small)
search fl d u | _ = blocked

module Using (@0 observe : (d : NameData) (u : Term mempty) → Build (Observation d u)) where
  private
    @0 ask : ∀ {A : Set} (d : NameData) (u : Term mempty) →
      (Observation d u → Build A) → Build A
    ask d u k = request (Need (observe d u)) (λ facts → k (solve (observe d u) facts))

  -- Traverse the subtree stored in the coverage proof. Recursive descent
  -- through a case is structural on the branch list, including skipped arms.
  mutual
    @0 derive : ∀ {α gd} {env : SizeEnv α} {ps rows t}
      (p : SpineCallsCovered g caller ar gd env ps rows t)
      (θ : Subst α mempty) (xs : List (Term mempty)) → Build (F.Route p θ xs)
    derive (SCSDone _) θ [] = pure-proof F.done
    derive (SCSDone _) θ (_ ∷ _) = blocked
    derive (SCSDrop _) θ xs = pure-proof F.fallback
    derive (SCSLam _) θ [] = blocked
    derive (SCSLam {x = x} p) θ (a ∷ xs) =
      lift-proof F.lam (derive p (θ ▹ x ↦ a) xs)
    derive (SCSAnn p _) θ xs = lift-proof F.ann (derive p θ xs)
    derive (SCSLet {x = x} {env = env} {eqs = ps} {u = e} _ p) θ xs =
      request (F.O.InScope.Supported ar env ps θ v e) λ ok →
        lift-proof (F.local ok) (derive p (θ ▹ x ↦ substTerm θ e) xs)
    derive (SCSCaseVar d _ i {bs = bs} _ tab) θ xs =
      ask d (substTerm θ (TVar i)) λ where
        (seen c fields a scr ranked small) → lookup-proof bs c λ hit →
          lift-proof (F.by-var c hit scr ranked small) (branch tab θ xs c fields hit)
    derive (SCSCaseTerm {env = env} {eqs = ps} d _ {u = e} {bs} _ _ tab) θ xs =
      request (F.O.InScope.Supported ar env ps θ v e) λ ok →
      ask d (substTerm θ e) λ where
        (seen c fields a scr ranked small) → lookup-proof bs c λ hit →
          lift-proof (F.by-term c hit scr ok ranked small) (branch tab θ xs c fields hit)

    @0 branch : ∀ {α gd} {env : SizeEnv α} {ps row i rows d cs} {bs : Branches α d cs}
      (tab : BranchesSpineCallsCovered g caller ar gd env ps row i rows bs)
      (θ : Subst α mempty) (xs : List (Term mempty)) (c : NameDataCon d)
      (fields : TermS mempty (dataFieldScope c)) {rf : Singleton (dataFieldScope c)}
      {b : Term (α ◂▸ dataFieldScope c)} (hit : lookupBranch bs c ≡ Just (rf , b)) →
      Build (F.Route (select tab c hit) (extSubst θ fields) xs)
    branch SCSBsNil θ xs c fields ()
    branch (SCSBsCons (SCSBBranch h r p) rest) θ xs c fields eq with decNamesInR h c
    ... | True ⟨ refl ⟩ with just-inj eq
    ...   | refl = derive p (extSubst θ fields) xs
    branch (SCSBsCons (SCSBBranch h r p) rest) θ xs c fields eq | False ⟨ _ ⟩ =
      branch rest θ xs c fields eq
    branch (SCSBsCons (SCSBAbsurd h r) rest) θ xs c fields eq with decNamesInR h c
    ... | True ⟨ refl ⟩ = blocked
    ... | False ⟨ _ ⟩ = branch rest θ xs c fields eq

  @0 plan : ∀ {α gd} {env : SizeEnv α} {ps t}
    (p : TermCallsCovered g caller ar gd env ps t) (θ : Subst α mempty) → Build (F.Plan θ p)
  plan {env = env} {ps} (TCSpine _ args _ _ p) θ =
    request (F.Start.Supported env ps θ args) λ ok →
      lift-proof (F.spine ok) (derive p θ (map (substTerm θ) args))
  plan _ _ = blocked

  @0 replay : ∀ {α gd} {env : SizeEnv α} {ps t}
    (p : TermCallsCovered g caller ar gd env ps t) (θ : Subst α mempty) →
    F.O.Env v env θ → Need (plan p θ) → F.Exit (substTerm θ t) gd
  replay p θ ρ facts = F.execute ρ (solve (plan p θ) facts)

  @0 branch-same : ∀ {α gd} {env : SizeEnv α} {ps row i rows d cs} {bs : Branches α d cs}
    (tab : BranchesSpineCallsCovered g caller ar gd env ps row i rows bs)
    (θ : Subst α mempty) (xs : List (Term mempty)) (c : NameDataCon d)
    (fields : TermS mempty (dataFieldScope c)) {rf : Singleton (dataFieldScope c)}
    {b : Term (α ◂▸ dataFieldScope c)} (hit : lookupBranch bs c ≡ Just (rf , b)) →
    derive (select tab c hit) (extSubst θ fields) xs ≡ branch tab θ xs c fields hit
  branch-same SCSBsNil θ xs c fields ()
  branch-same (SCSBsCons (SCSBBranch h r p) rest) θ xs c fields eq with decNamesInR h c
  ... | True ⟨ refl ⟩ with just-inj eq
  ...   | refl = refl
  branch-same (SCSBsCons (SCSBBranch h r p) rest) θ xs c fields eq | False ⟨ _ ⟩ =
    branch-same rest θ xs c fields eq
  branch-same (SCSBsCons (SCSBAbsurd h r) rest) θ xs c fields eq with decNamesInR h c
  branch-same (SCSBsCons (SCSBAbsurd h r) rest) θ xs c fields () | True ⟨ refl ⟩
  ... | False ⟨ _ ⟩ = branch-same rest θ xs c fields eq

module @0 Given = Using (λ d u → build (Observation d u) id)
module @0 Automatic (fl : Fuel) = Using (search fl)

-- Every manual plan can be recovered exactly, including its local
-- witnesses. No proof irrelevance or equality of functions is needed.
@0 Recovers : ∀ {A} → Build A → A → Set
Recovers b a = Σ[ facts ∈ Need b ] solve b facts ≡ a

private
  @0 move : ∀ {A} {b b′ : Build A} {x} → b ≡ b′ → Recovers b x → Recovers b′ x
  move refl p = p

  @0 lifted : ∀ {A B} (f : A → B) (b : Build A) {x} →
    Recovers b x → Recovers (lift-proof f b) (f x)
  lifted f (build _ _) (p , eq) = p , cong f eq

  @0 asked : ∀ {A P : Set} (k : P → Build A) (p : P) {x} →
    Recovers (k p) x → Recovers (request P k) x
  asked k p (q , eq) = (p , q) , eq

  @0 looked-up : ∀ {A : Set} {α d} (bs : Branches α d (AllNameCon d))
    (c : NameDataCon d) (k : ∀ {rf b} → lookupBranch bs c ≡ Just (rf , b) → Build A)
    {rf b x} (hit : lookupBranch bs c ≡ Just (rf , b)) →
    Recovers (k hit) x → Recovers (lookup-proof bs c k) x
  looked-up bs c k hit with lookupBranch bs c
  looked-up bs c k refl | Just _ = id


-- Each case has a fresh budget. The maximum over visited scrutinees
-- suffices, even if a branch has other, unreachable cases.
@0 route-cost : ∀ {α gd} {env : SizeEnv α} {ps rows t}
  {p : SpineCallsCovered g caller ar gd env ps rows t}
  {θ : Subst α mempty} {xs} → F.Route p θ xs → Fuel
route-cost F.done = None
route-cost F.fallback = None
route-cost (F.lam r) = route-cost r
route-cost (F.ann r) = route-cost r
route-cost (F.local _ r) = route-cost r
route-cost (F.by-var _ _ scr _ _ r) = maxFuel (EF.cost scr) (route-cost r)
route-cost (F.by-term _ _ scr _ _ _ r) = maxFuel (EF.cost scr) (route-cost r)

@0 budget : ∀ {α gd} {env : SizeEnv α} {ps t}
  {p : TermCallsCovered g caller ar gd env ps t} {θ : Subst α mempty} →
  F.Plan θ p → Fuel
budget (F.spine _ r) = route-cost r

@0 sufficient : ∀ {fl d u} (o : Observation d u) →
  EF.cost (Observation.evaluated o) ≤F fl → Recovers (search fl d u) o
sufficient {d = d} (seen c fields a scr ranked small) le
  rewrite EF.complete scr le with decNamesIn d d
... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
... | True ⟨ refl ⟩ = (a , ranked , small) , refl

module Recovery (fl : Fuel) (@0 observe : (d : NameData) (u : Term mempty) → Build (Observation d u))
  (@0 enough : ∀ {d u} (o : Observation d u) →
    EF.cost (Observation.evaluated o) ≤F fl → Recovers (observe d u) o) where
  open Using observe

  private
    @0 observed : ∀ {A : Set} {d u} (k : Observation d u → Build A)
      (o : Observation d u) {x} → Recovers (observe d u) o → Recovers (k o) x →
      Recovers (request (Need (observe d u)) (λ facts → k (solve (observe d u) facts))) x
    observed k ._ (facts , refl) (rest , eq) = (facts , rest) , eq

  @0 recover-route : ∀ {α gd} {env : SizeEnv α} {ps rows t}
    {p : SpineCallsCovered g caller ar gd env ps rows t}
    {θ : Subst α mempty} {xs} (r : F.Route p θ xs) → route-cost r ≤F fl → Recovers (derive p θ xs) r
  recover-route F.done _ = tt , refl
  recover-route F.fallback _ = tt , refl
  recover-route {θ = θ} {xs = a ∷ xs} (F.lam {x = x} {p = p} r) le =
    lifted F.lam (derive p (θ ▹ x ↦ a) xs) (recover-route r le)
  recover-route {θ = θ} {xs} (F.ann {p = p} r) le =
    lifted F.ann (derive p θ xs) (recover-route r le)
  recover-route {θ = θ} {xs} (F.local {x = x} {e = e} {p = p} ok r) le =
    let b = derive p (θ ▹ x ↦ substTerm θ e) xs
    in asked (λ h → lift-proof (F.local h) b) ok (lifted (F.local ok) b (recover-route r le))
  recover-route {θ = θ} {xs}
    (F.by-var {a = a} {bs = bs} {tab = tab} c {fields} hit scr rank small r) le =
    let sub = move (branch-same tab θ xs c fields hit)
              (recover-route r (fLe-trans (fLe-maxR (EF.cost scr) (route-cost r)) le))
        found = looked-up bs c (λ eq → lift-proof (F.by-var c eq scr rank small) (branch tab θ xs c fields eq))
            hit (lifted (F.by-var c hit scr rank small) (branch tab θ xs c fields hit) sub)
        obs = seen c fields a scr rank small
        witness = enough obs (fLe-trans (fLe-maxL (EF.cost scr) (route-cost r)) le)
        result = observed (λ where
          (seen h us _ ev rk sm) → lookup-proof bs h λ eq →
            lift-proof (F.by-var h eq ev rk sm) (branch tab θ xs h us eq)) obs witness found
    in result

  recover-route {θ = θ} {xs}
    (F.by-term {a = a} {bs = bs} {tab = tab} c {fields} hit scr ok rank small r) le =
    let sub = move (branch-same tab θ xs c fields hit)
              (recover-route r (fLe-trans (fLe-maxR (EF.cost scr) (route-cost r)) le))
        found = looked-up bs c (λ eq → lift-proof (F.by-term c eq scr ok rank small) (branch tab θ xs c fields eq))
            hit (lifted (F.by-term c hit scr ok rank small) (branch tab θ xs c fields hit) sub)
        obs = seen c fields a scr rank small
        witness = enough obs (fLe-trans (fLe-maxL (EF.cost scr) (route-cost r)) le)
        result = observed (λ where
          (seen h us _ ev rk sm) → lookup-proof bs h λ eq →
            lift-proof (F.by-term h eq ev ok rk sm) (branch tab θ xs h us eq)) obs witness found
    in let facts , same = result in (ok , facts) , same

  @0 complete : ∀ {α gd} {env : SizeEnv α} {ps t}
    {p : TermCallsCovered g caller ar gd env ps t} {θ : Subst α mempty}
    (q : F.Plan θ p) → budget q ≤F fl → Recovers (plan p θ) q
  complete {θ = θ} (F.spine {args = args} {p = p} ok route) le =
    let b = derive p θ (map (substTerm θ) args)
    in asked (λ h → lift-proof (F.spine h) b) ok (lifted (F.spine ok) b (recover-route route le))

  @0 complete-exit : ∀ {α gd} {env : SizeEnv α} {ps t}
    {p : TermCallsCovered g caller ar gd env ps t} {θ : Subst α mempty}
    (ρ : F.O.Env v env θ) (q : F.Plan θ p) → budget q ≤F fl →
    Σ[ facts ∈ Need (plan p θ) ] replay p θ ρ facts ≡ F.execute ρ q
  complete-exit ρ q le with complete q le
  ... | facts , eq = facts , cong (F.execute ρ) eq

module @0 AutomaticRecovery (fl : Fuel) = Recovery fl (search fl) (sufficient {fl})

open Given public
@0 complete : ∀ {α gd} {env : SizeEnv α} {ps t}
  {p : TermCallsCovered g caller ar gd env ps t} {θ : Subst α mempty}
  (q : F.Plan θ p) → Recovers (plan p θ) q
complete q = Recovery.complete (budget q) (λ d u → build (Observation d u) id)
  (λ o _ → o , refl) q (fLe-refl (budget q))
