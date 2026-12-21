{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.ClosureLookup
open import Agda.Core.Metatheory.ClosureMirror
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj; sing-eq)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substTerm-unStack; substStack; reduceState-unwind; list-append-nil)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.ResumedConversion using (Path; next; done; Runs; prepend; prefix; suffix)

module Agda.Core.Metatheory.ClosureReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 r : Singleton sig
  @0 s t : State α
  @0 w : Term α

@0 Prepared : Context α → Singleton sig → State α → State α → Set
Prepared {α} Γ r s t = Σ[ z ∈ State α ] Path Γ r s z ×
  (Σ[ p ∈ Pair (singScope Γ) z t ] Ready p)

@0 Walking : ∀ {r : Singleton α} {s t} → Pair r s t → Set
Walking (pair {e₁ = e} {f} {τ} {v} m) = Walk e f τ v

@0 follow-walk : (p : Pair (singScope Γ) s t) →
  Walking p →
  Prepared Γ r s t
follow-walk p@(pair m) (stop h) = _ , done , p , h
follow-walk {Γ = Γ} {r = r} (pair {e₁ = e} {f} {τ} {st = st} m) (follow {w} {k} {u} h l a) =
  let z , path , q = follow-walk {Γ = Γ} {r = r} (pair {v = u} {st = st} m) a
  in z , next (cong (stepVarEnv Γ e st) h) path ,
     transport (λ t → Σ[ p ∈ Pair (singScope Γ) z (MkState f t (substStack τ st)) ] Ready p) (sym l) q

@0 prepare : Pair (singScope Γ) s t → Prepared Γ r s t
prepare {Γ = Γ} p@(pair {v = v} m) = follow-walk {Γ = Γ} p (resolve m v)

-- Follow the finite run on the right. Initial lookups on the left
-- take no steps on the right and terminate by ClosureLookup.resolve.
@0 back : Pair (singScope Γ) s t → Runs Γ r t w → Runs Γ r s w
@0 run : ∀ (i : Fuel) → Pair (singScope Γ) s t →
  reduceState Γ r t {{i}} ≡ Just w → Runs Γ r s w
run None _ ()
run {Γ = Γ} {s = s} {t} {r} (More {{i}}) p h with prepare {Γ = Γ} {r = r} p
... | z , path , q , visible with step Γ r z in e
...   | Nothing =
  let a = trans (sym (cong (λ m → reduceStep Γ r t m {{i}}) (stuck q visible e))) h
      b = trans (cong (λ m → reduceStep Γ r z m {{None}}) e) (trans (cong Just (sym (readback q))) a)
  in prepend path (More {{None}} ⟨ b ⟩)
...   | Just z′ with advance q visible e
...     | moves t′ k q′ = prepend path (prepend (next e done)
  (run i q′ (trans (sym (cong (λ m → reduceStep Γ r t m {{i}}) k)) h)))

back p (i ⟨ h ⟩) = run i p h

-- Readback can be evaluated outside the original closure, then the
-- resulting run can be transferred back through every local binding.
@0 restore : ReducesTo Γ (unState (singScope Γ) s) w → Runs Γ r s w
restore {Γ = Γ} {s = MkState e v st} {w} {r} (⟨ i ⟩ (f ⟨ h ⟩)) =
  let σ = envToSubst (singScope Γ) e
      a = substStack σ st
      t = substTerm σ v
      q = transport (λ x → reduceState Γ i (makeState x) {{f}} ≡ Just w)
        (substTerm-unStack σ st v) h
      g , j = reduceState-unwind i a [] t f q
      k = transport (λ b → reduceState Γ i (MkState EnvNil t b) {{g}} ≡ Just w)
        (list-append-nil a) j
  in back {Γ = Γ} (pair {v = v} {st = st} (start e))
    (g ⟨ transport (λ z → reduceState Γ z (MkState EnvNil t a) {{g}} ≡ Just w) (sing-eq i r) k ⟩)

@0 resume : ∀ {σ : α ⇒ β} {Γ Δ u v w} → Equations σ Γ Δ → ReducesTo Γ u v →
  ReducesTo Δ (substTerm σ v) w → ReducesTo Δ (substTerm σ u) w
resume {Δ = Δ} {w = w} eq p q =
  let t , path , h = prefix eq p
  in ⟨ sing sig ⟩ (prepend path (restore {s = t} (transport (λ v → ReducesTo Δ v w) (sym h) q)))

-- In the other direction, each source step either disappears or
-- corresponds to one step in the machine running the readback.
@0 simulate : ∀ {s′} (p : Pair (singScope Γ) s t) → Walking p → step Γ r s ≡ Just s′ →
  Σ[ t′ ∈ State _ ] Path Γ r t t′ × Pair (singScope Γ) s′ t′
simulate p@(pair m) (stop h) k with advance p h k
... | moves t′ j q = t′ , next j done , q
simulate {Γ = Γ} (pair {e₁ = e} {f} {τ} {st = st} m) (follow {u = u} h l _) k =
  let a = just-inj (trans (sym (cong (stepVarEnv Γ e st) h)) k)
  in _ , done , transport (λ z → Pair (singScope Γ) z _) a
    (transport (λ v → Pair (singScope Γ) (MkState e u st) (MkState f v (substStack τ st))) (sym l) (pair m))

@0 halt : (p : Pair (singScope Γ) s t) → Walking p → step Γ r s ≡ Nothing → step Γ r t ≡ Nothing
halt p@(pair m) (stop h) k = stuck p h k
halt {Γ = Γ} (pair {e₁ = e} {st = st} m) (follow h _ _) k =
  case trans (sym (cong (stepVarEnv Γ e st) h)) k of λ ()

@0 walking : (p : Pair (singScope Γ) s t) → Walking p
walking (pair {v = v} m) = resolve m v

@0 forward : (i : Fuel) → Pair (singScope Γ) s t →
  reduceState Γ r s {{i}} ≡ Just w → Runs Γ r t w
forward None _ ()
forward {Γ = Γ} {s = s} {t} {r} (More {{i}}) p h with step Γ r s in e
... | Nothing = More {{None}} ⟨ trans
  (cong (λ m → reduceStep Γ r t m {{None}}) (halt p (walking {Γ = Γ} p) e))
  (trans (cong Just (readback p)) h) ⟩
... | Just z with simulate p (walking {Γ = Γ} p) e
...   | t′ , path , q = prepend path (forward i q h)

@0 wind : ∀ (st rest : Stack α) (v : Term α) {Γ : Context α} {r w} →
  Runs Γ r (MkState EnvNil v (st ++ rest)) w →
  Runs Γ r (MkState EnvNil (unStack st v) rest) w
wind [] _ _ h = h
wind (FApp x ∷ st) rest v h = wind st rest (TApp v x) (prepend (next refl done) h)
wind (FProj f ∷ st) rest v h = wind st rest (TProj v f) (prepend (next refl done) h)
wind (FCase d r bs m ∷ st) rest v h = wind st rest (TCase d r v bs m) (prepend (next refl done) h)

@0 flatten : Runs Γ r s w → ReducesTo Γ (unState (singScope Γ) s) w
flatten {Γ = Γ} {r} {s = MkState e v st} {w} (i ⟨ h ⟩) =
  let σ = envToSubst (singScope Γ) e
      a = substStack σ st
      t = substTerm σ v
      q = forward {Γ = Γ} {r = r} i (pair {v = v} {st = st} (start e)) h
      j = wind a [] t (transport (λ b → Runs Γ r (MkState EnvNil t b) w) (sym (list-append-nil a)) q)
  in transport (λ x → ReducesTo Γ x w) (sym (substTerm-unStack σ st v)) (⟨ r ⟩ j)

@0 residual : ∀ {σ : α ⇒ β} {Γ Δ u v w} → Equations σ Γ Δ → ReducesTo Γ u v →
  ReducesTo Δ (substTerm σ u) w → ReducesTo Δ (substTerm σ v) w
residual {σ = σ} {Δ = Δ} {u} {w = w} eq p (⟨ r ⟩ q) =
  let t , path , h = prefix eq p
      a = transport (λ i → Path Δ i (makeState (substTerm σ u)) t) (sing-eq (sing sig) r) path
  in transport (λ v → ReducesTo Δ v w) h (flatten (suffix a q))
