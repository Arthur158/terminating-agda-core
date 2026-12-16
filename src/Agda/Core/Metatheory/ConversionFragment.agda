{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Solver; module Solve)

open import Agda.Core.Metatheory.LevelComparison using (first-ok; SortPath; sorts; equal-sort)
open import Agda.Core.Metatheory.ConversionReduction
open import Agda.Core.Metatheory.ConversionArguments

module Agda.Core.Metatheory.ConversionFragment
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

@0 ConvertsGen : Singleton sig → Relation
ConvertsGen rs Γ a b = EventuallyOkGen rs (λ fl → convertTypeCheck {{fl = fl}} Γ a b)

@0 fast : (rs : Singleton sig) (Γ : Context α) (a b : Type α)
  → (e : a ≡ b) → synEqType a b ≡ Just (Erased e) → ConvertsGen rs Γ a b
fast rs Γ a b e eq = None , go a b e eq
  where
    @0 go : ∀ a b (e : a ≡ b) → synEqType a b ≡ Just (Erased e)
      → ∀ f g → None ≤F f → None ≤F g → TCMOk (MkTCEnv rs f) (convertTypeCheck {{fl = g}} Γ a b)
    go a@(El s u) b@(El t v) e eq f g _ _ with synEqType a b | eq
    ... | Just (Erased refl) | _ = CTypeRefl , refl
    ... | Nothing | ()

@0 sort-ok : (Γ : Context α) (s t : Sort α) (e : s ≡ t)
  → synEqSort s t ≡ Just (Erased e) → ∀ env fl → TCMOk env (convSortsF {{fl = fl}} Γ s t)
sort-ok Γ s t e eq env fl with synEqSort s t | eq
... | Just (Erased refl) | _ = CSortRefl , refl
... | Nothing | ()

@0 type-ok : (Γ : Context α) (u v : Term α) (s t : Sort α) (env : TCEnv) (fl : Fuel)
  → TCMOk env (convSortsF {{fl = fl}} Γ s t)
  → TCMOk env (convertTypeTermCheck {{fl = fl}} Γ u v)
  → TCMOk env (convertTypeCheck {{fl = fl}} Γ (El s u) (El t v))
type-ok Γ u v s t env fl (cs , es) (cv , e) with synEqType (El s u) (El t v)
... | Just (Erased refl) = CTypeRefl , refl
... | Nothing rewrite es | e = CType cs cv , refl

@0 second-app : ∀ {A B C : Set} (env : TCEnv) (f : A → B → C) (m : TCM A) (n : TCM B)
  → TCMOk env (f <$> m <*> n) → TCMOk env n
second-app env f m n h with runTCM m env | runTCM n env
... | _ | Right v = v , refl
... | Left _ | Left _ = case snd h of λ ()
... | Right _ | Left _ = case snd h of λ ()

@0 fast-term : (Γ : Context α) (u v : Term α) (s : Sort α) (env : TCEnv) (fl : Fuel)
  → ∀ {e} → synEqType (El s u) (El s v) ≡ Just e
  → TCMOk env (convertTypeTermCheck {{fl = More {{fl}}}} Γ u v)
fast-term Γ u v s env fl h with synEqSort s s
... | Nothing = case h of λ ()
... | Just (Erased refl) with synEqTerm u v
...   | Just (Erased refl) = CTRefl , refl
...   | Nothing = case h of λ ()

-- Recover term comparison from type comparison, accounting for the
-- shortcut that can return before the recursive worker consumes fuel.
@0 term-from-type : (Γ : Context α) (u v : Term α) (s : Sort α) (env : TCEnv) (fl : Fuel)
  → TCMOk env (convertTypeCheck {{fl = More {{fl}}}} Γ (El s u) (El s v))
  → TCMOk env (convertTypeTermCheck {{fl = More {{fl}}}} Γ u v)
term-from-type Γ u v s env fl h with synEqType (El s u) (El s v) in e
... | Just (Erased refl) = fast-term Γ u u s env fl e
... | Nothing = second-app env CType (convSortsF {{fl = More {{fl}}}} Γ s s)
  (convertTypeTermCheck {{fl = More {{fl}}}} Γ u v) h

@0 fallback : (Γ : Context α) (u v : Term α) (fl : Fuel) → TCM (Γ ⊢ u ≅ᵀᵐ v)
fallback Γ u v fl = do
  u' ⟨ ru ⟩ ← reduceTo Γ u
  v' ⟨ rv ⟩ ← reduceTo Γ v
  (CTRedL ru ∘ CTRedR rv) <$> convertTypeTermWhnf {{fl = fl}} Γ u' v'

@0 term-ok : (Γ : Context α) (u v : Term α) (env : TCEnv) (fl : Fuel)
  → TCMOk env (fallback Γ u v fl)
  → TCMOk env (convertTypeTermCheck {{fl = More {{fl}}}} Γ u v)
term-ok Γ u v env fl h with synEqTerm u v
... | Just (Erased refl) = CTRefl , refl
... | Nothing = prefer-ok env (isNeutralHead u && isNeutralHead v)
  (do _ , c ← convertNeutral {{fl = fl}} Γ u v; return (CTNeu c))
  (fallback Γ u v fl) h

-- Both reductions and the comparison of the reduced heads must fit.
-- The head comparison receives one less unit of recursive fuel.
@0 reduced-terms : (rs : Singleton sig) (Γ : Context α) (u v l r : Term α)
  → ReducesTo Γ u l → ReducesTo Γ v r
  → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ l r)
  → EventuallyOkGen rs (λ fl → convertTypeTermCheck {{fl = fl}} Γ u v)
reduced-terms (sing sig) Γ u v l r (⟨ sing sig ⟩ (f ⟨ p ⟩)) (⟨ sing sig ⟩ (g ⟨ q ⟩)) (n , h) =
  More {{maxFuel (maxFuel f g) n}} , go
  where
    @0 go : ∀ fe fr → More {{maxFuel (maxFuel f g) n}} ≤F fe → More {{maxFuel (maxFuel f g) n}} ≤F fr →
      TCMOk (MkTCEnv (sing sig) fe) (convertTypeTermCheck {{fl = fr}} Γ u v)
    go fe (More {{fl}}) le (FLeMore lr) =
      let k = fLe-trans (fLe-step (maxFuel (maxFuel f g) n)) le
          m = fLe-trans (fLe-maxL (maxFuel f g) n) k
          z = fLe-maxR (maxFuel f g) n
          pu = more-state Γ (sing sig) (makeState u) (fLe-trans (fLe-maxL f g) m) p
          pv = more-state Γ (sing sig) (makeState v) (fLe-trans (fLe-maxR f g) m) q
          cv , ec = h fe fl (fLe-trans z k) (fLe-trans z lr)
          eu = succeeds Γ (sing sig) fe u l pu
          ev = succeeds Γ (sing sig) fe v r pv
      in term-ok Γ u v _ fl
        (_ , either-right eu (either-right ev (map-right _ ec)))

@0 heads : (rs : Singleton sig) (Γ : Context α) (s t : Sort α) (u v l r : Term α)
  → SortPath Γ s t → ReducesTo Γ u l → ReducesTo Γ v r
  → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ l r)
  → ConvertsGen rs Γ (El s u) (El t v)
heads rs Γ s t u v l r eq p q w =
  let n , h = sorts rs Γ eq
      m , g = reduced-terms rs Γ u v l r p q w
      i = fLe-maxL n m
      j = fLe-maxR n m
  in maxFuel n m , λ fe fr le lr → type-ok Γ u v s t _ fr
      (h fe fr (fLe-trans i le) (fLe-trans i lr)) (g fe fr (fLe-trans j le) (fLe-trans j lr))

@0 pi-head : (rs : Singleton sig) (Γ : Context α) (q : Qty) (x y : Name)
  (a a′ : Type α) (b : Type (α ▸ x)) (b′ : Type (α ▸ y))
  → ConvertsGen rs Γ a a′
  → ConvertsGen rs (CtxExtend Γ x a) b (renameTopType (singScope Γ) b′)
  → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ (TPi q x a b) (TPi q y a′ b′))
pi-head rs Γ q x y a a′ b b′ (n , h) (m , k) = maxFuel n m , go q
  where
    @0 go : ∀ q fe fr → maxFuel n m ≤F fe → maxFuel n m ≤F fr →
      TCMOk (MkTCEnv rs fe) (convertTypeTermWhnf {{fl = fr}} Γ (TPi q x a b) (TPi q y a′ b′))
    go q fe fr le lr with h fe fr (fLe-trans (fLe-maxL n m) le) (fLe-trans (fLe-maxL n m) lr)
                      | k fe fr (fLe-trans (fLe-maxR n m) le) (fLe-trans (fLe-maxR n m) lr)
                      | q
    ... | ca , ea | cb , eb | Q0 = CTPi ca cb , either-right ea (either-right eb refl)
    ... | ca , ea | cb , eb | QOmega = CTPi ca cb , either-right ea (either-right eb refl)

@0 neutral-head : (rs : Singleton sig) (Γ : Context α) (u v : Term α) {a : Type α}
  → NeutralPath Γ u v a → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ u v)
neutral-head rs Γ u v path =
  let n , h = neutral-ok rs Γ path
  in n , λ fe fr le lr → go path (MkTCEnv rs fe) fr (h fe fr le lr)
  where
    @0 go : ∀ {u v a} → NeutralPath Γ u v a → ∀ env fl
      → (Σ[ d ∈ (Γ ⊢ u ~ v ∶ a) ] runTCM (convertNeutral {{fl = fl}} Γ u v) env ≡ Right (a , d))
      → TCMOk env (convertTypeTermWhnf {{fl = fl}} Γ u v)
    go (variable-path _ _) env fl (d , e) = CTNeu d , either-right e refl
    go (axiom-path _ _) env fl (d , e) = CTNeu d , either-right e refl
    go (apply-path _ _ _) env fl (d , e) = CTNeu d , either-right e refl

-- A successful neutral comparison also suffices on its own. This path
-- needs no reduction witnesses for either application.
@0 direct-neutral : (Γ : Context α) (u v : Term α) (env : TCEnv) (fl : Fuel)
  → (isNeutralHead u && isNeutralHead v) ≡ True
  → TCMOk env (convertNeutral {{fl = fl}} Γ u v)
  → TCMOk env (convertTypeTermCheck {{fl = More {{fl}}}} Γ u v)
direct-neutral Γ u v env fl eq ((a , d) , e) with synEqTerm u v
... | Just (Erased refl) = CTRefl , refl
... | Nothing rewrite eq = first-ok env
  (do _ , c ← convertNeutral {{fl = fl}} Γ u v; return (CTNeu c))
  (fallback Γ u v fl) (CTNeu d , either-right e refl)

@0 neutral-shape : NeutralPath Γ u v a → (isNeutralHead u && isNeutralHead v) ≡ True
neutral-shape (variable-path _ _) = refl
neutral-shape (axiom-path _ _) = refl
neutral-shape (apply-path _ _ _) = refl

-- Membership only asks for syntactic tests and terminating reduction
-- witnesses. No membership constructor assumes converter success.
data Fragment : {@0 α : Scope Name} → Context α → Type α → Type α → Set where
  same : ∀ {Γ : Context α} {a} → synEqType a a ≡ Just (Erased refl) → Fragment Γ a a
  change-sort : ∀ {Γ : Context α} {s t u v}
    → Fragment Γ (El s u) (El s v) → SortPath Γ s t
    → Fragment Γ (El s u) (El t v)
  level : ∀ {Γ : Context α} {u v}
    → ReducesTo Γ u TLevel → ReducesTo Γ v TLevel
    → Fragment Γ (El levelSort u) (El levelSort v)
  universe : ∀ {Γ : Context α} {s t u v k l}
    → SortPath Γ s t → SortPath Γ k l
    → ReducesTo Γ u (TSort k) → ReducesTo Γ v (TSort l)
    → Fragment Γ (El s u) (El t v)
  pi-types : ∀ {Γ : Context α} {s u v q x y a a′ b b′}
    → synEqSort s s ≡ Just (Erased refl)
    → ReducesTo Γ u (TPi q x a b) → ReducesTo Γ v (TPi q y a′ b′)
    → Fragment Γ a a′
    → Fragment (CtxExtend Γ x a) b (renameTopType (singScope Γ) b′)
    → Fragment Γ (El s u) (El s v)

  direct : ∀ {Γ : Context α} {s u v a}
    → synEqSort s s ≡ Just (Erased refl)
    → NeutralPath Γ u v a → Fragment Γ (El s u) (El s v)
  neutral-types : ∀ {Γ : Context α} {s u v l r a}
    → synEqSort s s ≡ Just (Erased refl)
    → ReducesTo Γ u l → ReducesTo Γ v r → NeutralPath Γ l r a
    → Fragment Γ (El s u) (El s v)
  data-types : ∀ {Γ : Context α} {s u v} {d : NameData} {ps qs is js}
    → synEqSort s s ≡ Just (Erased refl)
    → ReducesTo Γ u (TData d ps is) → ReducesTo Γ v (TData d qs js)
    → Arguments Γ ps qs (instDataParTel (sigData sig d))
    → Arguments Γ is js (instDataIxTel (sigData sig d) ps)
    → Fragment Γ (El s u) (El s v)
  record-types : ∀ {Γ : Context α} {s u v} {r : NameRec} {ps qs}
    → synEqSort s s ≡ Just (Erased refl)
    → ReducesTo Γ u (TRec r ps) → ReducesTo Γ v (TRec r qs)
    → Arguments Γ ps qs (instRecParTel (sigRecs sig r))
    → Fragment Γ (El s u) (El s v)

@0 complete : (rs : Singleton sig) → Fragment Γ a b → ConvertsGen rs Γ a b
complete {Γ = Γ} {a} rs (same e) = fast rs Γ a a refl e
complete {Γ = Γ} rs (change-sort {s = s} {t} {u} {v} d q) =
  let n , h = complete rs d
      m , g = sorts rs Γ q
      i = fLe-maxL n m
      j = fLe-maxR n m
  in More {{maxFuel n m}} , λ where
    fe (More {{fl}}) le lr@(FLeMore _) →
      let k = fLe-trans (fLe-step (maxFuel n m)) le
          l = fLe-trans (fLe-step (maxFuel n m)) lr
      in type-ok Γ u v s t _ (More {{fl}}) (g fe _ (fLe-trans j k) (fLe-trans j l))
        (term-from-type Γ u v s _ fl (h fe _ (fLe-trans i k) (fLe-trans i l)))
complete {Γ = Γ} rs (level {u = u} {v} p q) =
  heads rs Γ levelSort levelSort u v TLevel TLevel (equal-sort refl) p q (None , λ _ _ _ _ → CTLevel , refl)
complete {Γ = Γ} rs (universe {s = s} {t} {u} {v} {k} {l} es ek p q) =
  let n , h = sorts rs Γ ek
  in heads rs Γ s t u v (TSort k) (TSort l) es p q (n , λ fe fr le lr →
    let cv , e = h fe fr le lr in CTSort cv , map-right CTSort e)
complete {Γ = Γ} rs (pi-types {s = s} {u} {v} {q} {x} {y} {a} {a′} {b} {b′} es p r dom cod) =
  heads rs Γ s s u v (TPi q x a b) (TPi q y a′ b′) (equal-sort es) p r
    (pi-head rs Γ q x y a a′ b b′ (complete rs dom) (complete rs cod))

complete {Γ = Γ} rs (direct {s = s} {u} {v} {a} es path) =
  let n , h = neutral-ok rs Γ path
  in More {{n}} , λ where
    fe (More {{fl}}) le (FLeMore lr) →
      let d , e = h fe fl (fLe-trans (fLe-step n) le) lr
      in type-ok Γ u v s s _ (More {{fl}}) (sort-ok Γ s s refl es _ _)
        (direct-neutral Γ u v _ fl (neutral-shape path) ((a , d) , e))
complete {Γ = Γ} rs (neutral-types {s = s} {u} {v} {l} {r} es p q path) =
  heads rs Γ s s u v l r (equal-sort es) p q (neutral-head rs Γ l r path)
complete {Γ = Γ} rs (data-types {s = s} {u} {v} {d} {ps} {qs} {is} {js} es p q par ix) =
  heads rs Γ s s u v (TData d ps is) (TData d qs js) (equal-sort es) p q (data-head rs Γ d ps qs is js par ix)
complete {Γ = Γ} rs (record-types {s = s} {u} {v} {r} {ps} {qs} es p q par) =
  heads rs Γ s s u v (TRec r ps) (TRec r qs) (equal-sort es) p q (record-head rs Γ r ps qs par)

@0 solver : (rs : Singleton sig) → Solver rs Fragment
solver rs _ _ d = let n , h = complete rs d in n , λ fl le → h fl fl le le

module @0 Complete (rs : Singleton sig) = Solve {rsig = rs} Fragment (solver rs)
