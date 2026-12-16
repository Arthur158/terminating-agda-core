{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.SpineReplay
open import Agda.Core.Metatheory.SizeDomain using (natural)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat; ≤ℕ-max-l; ≤ℕ-max-r; module Measures)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (_≤ℕ_; z≤n; ≤ℕ-refl; ≤ℕ-trans)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCDataCon; EvCAppBeta)
open import Agda.Core.Metatheory.CheckedReduction using (evaluate)
open import Agda.Core.Metatheory.CheckerCompleteness using
  (_≤F_; FLeMore; maxFuel; fLe-maxL; fLe-maxR; fLe-trans; fLe-step)
open import Agda.Core.Metatheory.PatternReplay using (flatten)
open import Agda.Core.Metatheory.NormalPatterns using (no-fields)
import Agda.Core.Metatheory.SpineRoutes as Routes
import Agda.Core.Metatheory.EvaluationFuel as EF
import Agda.Core.Metatheory.MeasuredPatterns as MP

module Agda.Core.Metatheory.ConstructorRanks
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  open module @0 G = Globals globals
  variable
    t u : Term mempty
    m n : Nat
    @0 β : RScope Name
    ts : TermS mempty β

-- Finite data only. No ranking premise or supplied inequalities.
mutual
  data Finite (t : Term mempty) : Nat → Set where
    node : ∀ {d} {c : NameDataCon d} {us n} →
      EvalC t (TDataCon {d = d} c us) → Forest us n → Finite t n

  data Forest : ∀ {@0 β} → TermS mempty β → Nat → Set where
    nil : Forest TSNil zero
    cons : ∀ {@0 β x} {t m n} {ts : TermS mempty β} →
      Finite t m → Forest ts n → Forest (TSCons {x = x} t ts) (maxNat (suc m) n)

mutual
  @0 unique : Finite t m → Finite t n → m ≡ n
  unique (node p ps) (node q qs) with EvalC-det p q
  ... | refl = unique-fields ps qs

  @0 unique-fields : Forest ts m → Forest ts n → m ≡ n
  unique-fields nil nil = refl
  unique-fields (cons p ps) (cons q qs) rewrite unique p q | unique-fields ps qs = refl

@0 Rank : Term mempty → List (Term mempty) → Nat → Set
Rank t xs n = Finite (apps t xs) n

@0 Preserves : Term mempty → Term mempty → Set
Preserves t u = ∀ xs n → Rank t xs n → Rank u xs n

module @0 P = MP natural Rank Preserves
module @0 O = P.O

@0 transfer : Same t u → ∀ xs n → Rank t xs n → Rank u xs n
transfer e xs n (node p ps) = node (forward (under xs e) p) ps

@0 laws : P.Laws
laws = record
  { identity = λ _ _ _ p → p
  ; annotation = λ _ _ _ e xs b p → e xs b (transfer annotation xs b p)
  ; respect = λ _ _ e → e
  ; push = λ _ _ _ _ p → p
  }

-- An already exposed constructor cannot be applied to another argument.
@0 head-eval : ∀ xs {v} → EvalC (apps t xs) v → Σ[ w ∈ Term mempty ] EvalC t w
head-eval [] e = _ , e
head-eval (a ∷ xs) e with head-eval xs e
... | _ , EvCAppBeta p _ = _ , p

@0 bare : Finite t m → ∀ xs n → Rank t xs n → n ≡ m
bare p [] n q = unique q p
bare (node p ps) (a ∷ xs) n (node q qs) with head-eval xs q
... | _ , EvCAppBeta f _ with EvalC-det p f
...   | ()

@0 below : Forest ts m → m ≤ℕ n → O.Smaller n ts
below nil _ = tt
below (cons {m = i} {n = j} p ps) le =
  (λ xs b q → transport (λ k → suc k ≤ℕ _) (sym (bare p xs b q)) (≤ℕ-trans (≤ℕ-max-l (suc i) j) le)) ,
  below ps (≤ℕ-trans (≤ℕ-max-r (suc i) j) le)

@0 smaller : ∀ {d} {c : NameDataCon d} {us} →
  EvalC t (TDataCon {d = d} c us) → Finite t n → O.Smaller n us
smaller e (node p ps) with EvalC-det e p
... | refl = below ps ≤ℕ-refl

-- Spend a layer on each constructor. Siblings use the same remaining
-- budget. Evaluation and field traversal also share their budget.
mutual
  @0 scan : Fuel → (t : Term mempty) → Maybe (Σ[ n ∈ Nat ] Finite t n)
  scan None _ = Nothing
  scan (More {{fl}}) t with evaluate (More {{fl}}) t
  ... | Just (TDataCon c us , p) = do
    n , ps ← scan-fields fl us
    Just (n , node p ps)
  ... | _ = Nothing

  @0 scan-fields : Fuel → (us : TermS mempty β) → Maybe (Σ[ n ∈ Nat ] Forest us n)
  scan-fields fl TSNil = Just (zero , nil)
  scan-fields fl (TSCons t ts) = do
    m , p ← scan fl t
    n , ps ← scan-fields fl ts
    Just (maxNat (suc m) n , cons p ps)

mutual
  @0 cost : Finite t n → Fuel
  cost (node p ps) = More {{maxFuel (EF.cost p) (field-cost ps)}}

  @0 field-cost : Forest ts n → Fuel
  field-cost nil = None
  field-cost (cons p ps) = maxFuel (cost p) (field-cost ps)

mutual
  @0 complete : (p : Finite t n) {fl : Fuel} → cost p ≤F fl → scan fl t ≡ Just (n , p)
  complete (node p ps) (FLeMore le)
    rewrite EF.complete p (fLe-trans (fLe-maxL (EF.cost p) (field-cost ps)) (fLe-trans le (fLe-step _)))
          | complete-fields ps (fLe-trans (fLe-maxR (EF.cost p) (field-cost ps)) le) = refl

  @0 complete-fields : (ps : Forest ts n) {fl : Fuel} →
    field-cost ps ≤F fl → scan-fields fl ts ≡ Just (n , ps)
  complete-fields nil le = refl
  complete-fields (cons p ps) le
    rewrite complete p (fLe-trans (fLe-maxL (cost p) (field-cost ps)) le)
          | complete-fields ps (fLe-trans (fLe-maxR (cost p) (field-cost ps)) le) = refl

open Measures natural
module @0 Pat = P.P

-- Reconstructed fields can be syntactically different. Transport the
-- height of each one, without equating their evaluation traces.
opaque
  unfolding RScope
  @0 copy-fields : ∀ {us : TermS mempty β} (vs : TermS mempty β) →
    Pat.Fields us (flatten vs) → Forest us n → Forest vs n
  copy-fields TSNil Pat.nil nil = nil
  copy-fields (TSCons v vs) (Pat.cons h hs) (cons p ps) =
    cons (h [] _ p) (copy-fields vs hs ps)

@0 reconstruct : ∀ {d} {c : NameDataCon d} {us vs} →
  EvalC t (TDataCon {d = d} c vs) → Pat.Fields us (flatten vs) →
  Preserves (TDataCon {d = d} c us) t
reconstruct {vs = vs} e h [] _ (node EvCDataCon ps) = node e (copy-fields vs h ps)
reconstruct e h (a ∷ xs) _ (node p ps) with head-eval xs p
... | _ , EvCAppBeta () _

@0 empty-forest : flatten ts ≡ [] → Forest ts zero
empty-forest {ts = TSNil} _ = nil
empty-forest {ts = TSCons _ _} ()

record Frame {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α))
  (θ : Subst α mempty) (v : VecVal) : Set where
  field
    @0 valid : Pat.Valid θ ps
    @0 sizes : O.Env v env θ
    @0 least : O.Bounds v zero env

@0 empty : ∀ v → Frame SEEmpty [] SNil v
empty v = record { valid = Pat.empty _ ; sizes = O.empty ; least = O.nil }

opaque
  unfolding ScopeThings RScope extScope extendSizeEnvR
  @0 lower : ∀ {@0 α β} {env : SizeEnv α} {v a n}
    (scope : Singleton β) (ts : TermS mempty β) r →
    SatRowFrom (Suc Zero) r a v → Forest ts n → n ≤ℕ a → O.Bounds v zero env →
    O.Bounds v zero (extendSizeEnvR scope (descRow r) env)
  lower (sing []) TSNil r sat nil _ bounds = bounds
  lower (sing (Erased x ∷ xs)) (TSCons t ts) r sat (cons {m = m} {n = n} p ps) le bounds =
    lower (sing xs) ts r sat ps (≤ℕ-trans (≤ℕ-max-r (suc m) n) le)
      (O.add {a = m} z≤n (P.A.field-row (Suc Zero) r (≤ℕ-trans (≤ℕ-max-l (suc m) n) le) sat) bounds)

module At {@0 α : Scope Name} (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
  (θ : Subst α mempty) (v : VecVal) (frame : Frame env ps θ v) where
  open Frame frame
  module @0 S = P.ScopeProof laws ar env ps θ v valid

  @0 bases : S.Bases
  bases d c es h xs b p =
    transport (λ k → O.Bounds v k env)
      (sym (bare (node EvCDataCon (empty-forest (no-fields ps es θ h))) xs b p)) least

  @0 support : ∀ e → S.S.Supported e
  support = S.support bases

  @0 parameter : ∀ {@0 x} i t → Finite t (P.A.atColumn v (Suc Zero) i) →
    Frame (SEExtend (unitRow i ar) env) (weakenPatEqs (subBindDrop subRefl) ps) (θ ▹ x ↦ t) v
  parameter i t p = record
    { valid = Pat.binder θ t ps valid
    ; sizes = O.extend sizes (O.input i ar (bare p []))
    ; least = O.add z≤n (P.A.parameter-row (Suc Zero) i ar v) least
    }

  -- An extra argument past the tracked arity needs no observation.
  @0 untracked : ∀ {@0 x} t →
    Frame (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) ps) (θ ▹ x ↦ t) v
  untracked t = record
    { valid = Pat.binder θ t ps valid
    ; sizes = O.extend sizes (O.untracked ar)
    ; least = O.add {a = zero} z≤n (unknownRow-sound (Suc Zero) ar zero v) least
    }

  @0 let-body : ∀ {@0 x} e {a} → Finite (substTerm θ e) a →
    Frame (SEExtend (termSizeRow ar env ps e) env) (weakenPatEqs (subBindDrop subRefl) ps)
      (θ ▹ x ↦ substTerm θ e) v
  let-body e p = record
    { valid = Pat.binder θ _ ps valid
    ; sizes = S.S.let-body e sizes (support e)
    ; least = O.add z≤n (S.S.sound e sizes (support e) [] _ p) least
    }

  @0 split : ∀ d (c : NameDataCon d) r ts i {a} →
    EvalC (substTerm θ (TVar i)) (TDataCon {d = d} c ts) → Forest ts a →
    Frame (extendSizeEnvR r (descRow (lookupSizeEnv env i)) env)
      (branchPatEqs d c r (Just i) ps) (extSubst θ ts) v
  split d c r ts i ev ps′ = record
    { valid = Pat.branch d c r ts θ (Just i) ps valid (λ _ h → reconstruct ev h)
    ; sizes = S.S.branch (TVar i) r ts sizes tt (node ev ps′) (below ps′ ≤ℕ-refl)
    ; least = lower r ts (lookupSizeEnv env i) (O.binding sizes i [] _ (node ev ps′)) ps′ ≤ℕ-refl least
    }

  @0 split-term : ∀ d (c : NameDataCon d) r ts e {a} →
    EvalC (substTerm θ e) (TDataCon {d = d} c ts) → Forest ts a →
    Frame (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
      (branchPatEqs d c r Nothing ps) (extSubst θ ts) v
  split-term d c r ts e ev ps′ = record
    { valid = Pat.branch d c r ts θ Nothing ps valid tt
    ; sizes = S.S.branch e r ts sizes (support e) (node ev ps′) (below ps′ ≤ℕ-refl)
    ; least = lower r ts (termSizeRow ar env ps e)
        (S.S.sound e sizes (support e) [] _ (node ev ps′)) ps′ ≤ℕ-refl least
    }

  @0 matrix : ∀ w gd n args → SatOrd gd (w Zero) (v Zero) →
    S.Observations w (Suc Zero) n args → SatMat (buildCallMat gd ar n env ps args) w v
  matrix = S.matrix bases sizes

  -- Compute only as many argument heights as the callee tracks.
  data Samples : Index → List (Term α) → List Nat → Set where
    stop : ∀ {es} → Samples Zero es []
    missing : ∀ {k} → Samples (Suc k) [] []
    next : ∀ {k a e es ns} → Finite (substTerm θ e) a →
      Samples k es ns → Samples (Suc k) (e ∷ es) (a ∷ ns)

  @0 sample : Fuel → ∀ k es → Maybe (Σ[ ns ∈ List Nat ] Samples k es ns)
  sample fl Zero _ = Just ([] , stop)
  sample fl (Suc k) [] = Just ([] , missing)
  sample fl (Suc k) (e ∷ es) = do
    a , p ← scan fl (substTerm θ e)
    ns , qs ← sample fl k es
    Just ((a ∷ ns) , next p qs)

  @0 sample-cost : ∀ {k es ns} → Samples k es ns → Fuel
  sample-cost stop = None
  sample-cost missing = None
  sample-cost (next p ps) = maxFuel (cost p) (sample-cost ps)

  @0 sample-complete : ∀ {k es ns} (ps : Samples k es ns) {fl} →
    sample-cost ps ≤F fl → sample fl k es ≡ Just (ns , ps)
  sample-complete stop _ = refl
  sample-complete missing _ = refl
  sample-complete (next p ps) le
    rewrite complete p (fLe-trans (fLe-maxL (cost p) (sample-cost ps)) le)
          | sample-complete ps (fLe-trans (fLe-maxR (cost p) (sample-cost ps)) le) = refl

  @0 read : List Nat → Index → Nat
  read [] _ = zero
  read (a ∷ _) Zero = a
  read (_ ∷ ns) (Suc j) = read ns j

  @0 observations : ∀ {k es ns} → Samples k es ns → ∀ w i →
    (∀ j → P.A.atColumn w i j ≡ read ns j) → S.Observations w i k es
  observations stop w i eq = tt
  observations missing w i eq = tt
  observations (next {e = e} p qs) w i eq =
    transport (Finite (substTerm θ e)) (sym (eq Zero)) p ,
    observations qs w (Suc i) (λ j → eq (Suc j))

  @0 certify : Fuel → ∀ gd guard → SatOrd gd guard (v Zero) → ∀ k es →
    Maybe (Σ[ w ∈ VecVal ] SatMat (buildCallMat gd ar k env ps es) w v)
  certify fl gd guard g k es = do
    ns , qs ← sample fl k es
    let w = read (guard ∷ ns)
    Just (w , matrix w gd k es g (observations qs w (Suc Zero) (aligned ns)))
    where
      @0 aligned : ∀ ns j → P.A.atColumn (read (guard ∷ ns)) (Suc Zero) j ≡ read ns j
      aligned ns j = go (read (guard ∷ ns)) j
        where
          shift : ∀ w i j → P.A.atColumn w (Suc i) j ≡ P.A.atColumn (λ k → w (Suc k)) i j
          shift w i Zero = refl
          shift w i (Suc j) = shift w (Suc i) j

          go : ∀ w j → P.A.atColumn w (Suc Zero) j ≡ w (Suc j)
          go w Zero = refl
          go w (Suc j) = trans (shift w (Suc Zero) j) (go (λ k → w (Suc k)) j)


  @0 certified : ∀ {k es ns} (ps′ : Samples k es ns) {fl} →
    sample-cost ps′ ≤F fl → ∀ gd guard (g : SatOrd gd guard (v Zero)) →
    Σ[ proof ∈ SatMat (buildCallMat gd ar k env ps es) (read (guard ∷ ns)) v ]
      certify fl gd guard g k es ≡ Just (read (guard ∷ ns) , proof)
  certified qs le gd guard g rewrite sample-complete qs le = _ , refl

-- Plug finite data search into the existing structural route builder.
-- No rank, field inequality or user-supplied branch selector is requested.
module Replay (v : VecVal) (g : List CallEdge) (caller : Nat) (ar : Index) where
  module @0 R = Routes natural Rank v g caller ar

  @0 observe : Fuel → (d : NameData) (t : Term mempty) → R.Build (R.Observation d t)
  observe fl d t with scan fl t
  ... | Nothing = R.build ⊥ (λ ())
  ... | Just (a , node {d = e} {c = c} {us} p ps) with decNamesIn d e
  ...   | False ⟨ _ ⟩ = R.build ⊥ (λ ())
  ...   | True ⟨ refl ⟩ = R.build ⊤
    (λ _ → R.seen c us a p (node p ps) (below ps ≤ℕ-refl))

  module @0 Auto (fl : Fuel) = R.Using (observe fl)
