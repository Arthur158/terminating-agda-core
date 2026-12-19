{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.EquationConversion as C
open import Agda.Core.Metatheory.IntrinsicApplication using (Family)
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substStack; substTerm-unStack; reduceState-unwind; list-append-nil)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj; sing-eq)
open import Agda.Core.Metatheory.ReductionSubst

module Agda.Core.Metatheory.ResumedConversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  Γ Δ : Context α
  r : Singleton sig
  s t : State α
  u v w : Term α

-- A finite prefix has no final stuckness requirement.
data Path {α : Scope Name} (Γ : Context α) (r : Singleton sig) : State α → State α → Set where
  done : ∀ {s} → Path Γ r s s
  next : ∀ {s t z} → step Γ r s ≡ Just t → Path Γ r t z → Path Γ r s z

@0 trace : (f : Fuel) → reduceState Γ r s {{f}} ≡ Just w →
  Σ[ t ∈ State _ ] Path Γ r s t × ((step Γ r t ≡ Nothing) × (unState (singScope Γ) t ≡ w))
trace None ()
trace {Γ = Γ} {r} {s} (More {{f}}) p with step Γ r s in e
... | Nothing = s , done , e , just-inj p
... | Just t = let (z , h , q) = trace f p in z , next e h , q

@0 simulate : ∀ {σ : α ⇒ β} {Γ Δ r s t s'} → Equations σ Γ Δ →
  Path Γ r s t → StateSubstRel σ s s' →
  Σ[ t' ∈ State β ] Path Δ r s' t' × StateSubstRel σ t t'
simulate e done h = _ , done , h
simulate e (next p ps) h with step-equations e h p
... | SSOZero q = simulate e ps q
... | SSOOne _ a q = let (z , b , c) = simulate e ps q in z , next a b , c

@0 readback : ∀ {σ : α ⇒ β} (Γ : Context α) (Δ : Context β) {s t} →
  StateSubstRel σ s t → unState (singScope Δ) t ≡ substTerm σ (unState (singScope Γ) s)
readback Γ Δ (MkStateSubst {v = v} {st = st} h) = unState-subst h (singScope Γ) (singScope Δ) v st

-- Every reduction transports as far as the image of its answer.
-- The target machine may have more work after that point.
@0 prefix : ∀ {σ : α ⇒ β} {Γ Δ u w} → Equations σ Γ Δ → ReducesTo Γ u w →
  Σ[ t ∈ State β ] Path Δ (sing sig) (makeState (substTerm σ u)) t ×
    (unState (singScope Δ) t ≡ substTerm σ w)
prefix {σ = σ} {Γ} {Δ} e (⟨ r ⟩ (f ⟨ p ⟩)) =
  let (t , h , _ , q) = trace f p
      (z , k , l) = simulate e h (MkStateSubst ESRNil)
  in z , transport (λ i → Path Δ i _ z) (sing-eq r (sing sig)) k ,
     trans (readback Γ Δ l) (cong (substTerm σ) q)

@0 Runs : Context α → Singleton sig → State α → Term α → Set
Runs Γ r s w = ∃[ f ∈ Fuel ] reduceState Γ r s {{f}} ≡ Just w

@0 prepend : Path Γ r s t → Runs Γ r t w → Runs Γ r s w
prepend done q = q
prepend {Γ = Γ} {r} {s} (next p ps) q with prepend ps q
... | f ⟨ h ⟩ = More {{f}} ⟨ trans (cong (λ m → reduceStep Γ r s m {{f}}) p) h ⟩

@0 suffix : Path Γ r s t → Runs Γ r s w → Runs Γ r t w
suffix done q = q
suffix (next p ps) (None ⟨ () ⟩)
suffix {Γ = Γ} {r} {s} (next p ps) (More {{f}} ⟨ h ⟩) =
  suffix ps (f ⟨ trans (cong (λ m → reduceStep Γ r s m {{f}}) (sym p)) h ⟩)

-- Replay a prefix ending with any pending eliminations but no local
-- bindings. Unwinding the new answer restores exactly those frames.
@0 resume : ∀ {σ : α ⇒ β} {Γ Δ r u v st w} → Equations σ Γ Δ →
  Path Γ r (makeState u) (MkState EnvNil v st) →
  ReducesTo Δ (substTerm σ (unStack st v)) w →
  ReducesTo Δ (substTerm σ u) w
resume {σ = σ} {Δ = Δ} {r} {u} {v} {st} {w} e h (⟨ i ⟩ (f ⟨ p ⟩))
  with simulate e h (MkStateSubst ESRNil)
... | _ , k , MkStateSubst ESRNil =
  let t = substTerm σ v
      a = substStack σ st
      q = transport (λ x → reduceState Δ i (makeState x) {{f}} ≡ Just w)
            (substTerm-unStack σ st v) p
      (g , j) = reduceState-unwind i a [] t f q
      l = transport (λ b → reduceState Δ i (MkState EnvNil t b) {{g}} ≡ Just w)
            (list-append-nil a) j
  in ⟨ i ⟩ (prepend (transport (λ z → Path Δ z (makeState (substTerm σ u)) (MkState EnvNil t a))
             (sing-eq r i) k) (g ⟨ l ⟩))

-- Even with local bindings, two paths to the same closure have a
-- common image. The environment and its lifted substitution are
-- determined together, since the internal scope is existential.
@0 Image : ∀ {α β} → (α ⇒ β) → (@0 γ : Scope Name) → Set
Image {β = β} σ γ = Σ0[ δ ∈ Scope Name ] (Environment β δ × (γ ⇒ δ))

@0 image : ∀ {α β γ} (σ : α ⇒ β) → Environment α γ → Image σ γ
image σ EnvNil = ⟨ _ ⟩ (EnvNil , σ)
image σ (EnvCons e x v) with image σ e
... | ⟨ δ ⟩ (d , τ) = ⟨ δ ▸ x ⟩ (EnvCons d x (substTerm τ v) , liftBindSubst τ)

@0 exact : ∀ {α β γ δ} {σ : α ⇒ β} {e : Environment α γ} {d : Environment β δ} {τ} →
  EnvSubstRel σ e d τ → image σ e ≡ (⟨ δ ⟩ (d , τ))
exact ESRNil = refl
exact {σ = σ} (ESRCons {e₁ = e} h x v) rewrite exact h = refl

@0 mapped : ∀ {α β} → (α ⇒ β) → State α → State β
mapped σ (MkState e v st) with image σ e
... | ⟨ δ ⟩ (d , τ) = MkState d (substTerm τ v) (substStack τ st)

@0 functional : ∀ {α β} {σ : α ⇒ β} {s t} → StateSubstRel σ s t → mapped σ s ≡ t
functional (MkStateSubst h) rewrite exact h = refl

@0 replay : ∀ {σ : α ⇒ β} {Γ Δ r u t} → Equations σ Γ Δ →
  Path Γ r (makeState u) t → Path Δ r (makeState (substTerm σ u)) (mapped σ t)
replay {σ = σ} {Δ = Δ} {r} {u} e h =
  let (z , p , q) = simulate e h (MkStateSubst ESRNil)
  in transport (Path Δ r (makeState (substTerm σ u))) (sym (functional q)) p

@0 share : ∀ {σ : α ⇒ β} {Γ Δ r u v t w} → Equations σ Γ Δ →
  Path Γ r (makeState u) t → Path Γ r (makeState v) t →
  ReducesTo Δ (substTerm σ u) w → ReducesTo Δ (substTerm σ v) w
share {σ = σ} {Γ} {Δ} {r} {u} {v} {t} e p q (⟨ i ⟩ h) =
  ⟨ i ⟩ (prepend (change v q) (suffix (change u p) h))
  where
  @0 change : ∀ a → Path Γ r (makeState a) t →
    Path Δ i (makeState (substTerm σ a)) (mapped σ t)
  change a k = transport (λ j → Path Δ j (makeState (substTerm σ a)) (mapped σ t))
    (sing-eq r i) (replay e k)

-- Both proofs below use just one terminating run in the target.
@0 Join : Context α → Term α → Term α → Set
Join {α} Γ u v = Σ[ w ∈ Term α ] (ReducesTo Γ u w × ReducesTo Γ v w)

@0 shared : ∀ {σ : α ⇒ β} {Γ Δ r u v t w} → Equations σ Γ Δ →
  Path Γ r (makeState u) t → Path Γ r (makeState v) t →
  ReducesTo Δ (substTerm σ u) w → Join Δ (substTerm σ u) (substTerm σ v)
shared e p q h = _ , h , share e p q h

@0 resumed : ∀ {σ : α ⇒ β} {Γ Δ r u v st w} → Equations σ Γ Δ →
  Path Γ r (makeState u) (MkState EnvNil v st) →
  ReducesTo Δ (substTerm σ (unStack st v)) w →
  Join Δ (substTerm σ u) (substTerm σ (unStack st v))
resumed e p h = _ , resume e p h , h

@0 heads : Join Γ u v → Γ ⊢ u ≅ᵀᵐ v
heads (_ , p , q) = CTRedL p (CTRedR q CTRefl)

@0 terms : ∀ {a} → Join Γ u v → Γ ⊢ u ≅ v ∶ a
terms (_ , p , q) = CRedL p (CRedR q CRefl)

@0 levels : Join Γ u v → Γ ⊢ u +[ Zero ]≤ˡ v
levels (_ , p , q) = LLRedL p (LLRedR q LLRefl)

@0 set-sort : Join Γ u v → Γ ⊢ STyp u ≅ˢ STyp v
set-sort j@(_ , p , q) = CSortTyp (levels j) (levels (_ , q , p))

-- Transport sort evidence independently. The type heads can compute
-- further, so the original head comparison need not satisfy HeadsOK.
@0 cast : ∀ {σ : α ⇒ β} {Γ Δ s t u v a} → Equations σ Γ Δ →
  (d : Γ ⊢ s ≅ˢ t) → C.SortsOK d →
  Join Δ (substTerm σ u) (substTerm σ v) →
  Δ ⊢ⁱ a ∶ substType σ (El s u) → I.Formed Δ (substType σ (El t v)) →
  Δ ⊢ⁱ a ∶ substType σ (El t v)
cast e d ok j h b = I.cast h (CType (C.sorts e d ok) (heads j)) b

-- A structural certificate for paths to a common closure. Only the
-- evaluated side of an elimination is traversed. A beta step and a
-- local binding install the same environment entry.
data Align {α : Scope Name} : Term α → Term α → Set where
  same : ∀ {u} → Align u u
  annL : ∀ {u v a} → Align u v → Align (TAnn u a) v
  annR : ∀ {u v a} → Align u v → Align u (TAnn v a)
  app : ∀ {u v a} → Align u v → Align (TApp u a) (TApp v a)
  proj : ∀ {rn u v p} → Align u v → Align (TProj {rn = rn} u p) (TProj v p)
  split : ∀ {@0 x} {d i u v bs m} → Align u v →
    Align (TCase {x = x} d i u bs m) (TCase d i v bs m)
  local : ∀ {@0 x} {a u v} → Align {α ▸ x} u v →
    Align (TLet x a u) (TLet x a v)
  beta : ∀ {@0 x} {a u v} → Align {α ▸ x} u v →
    Align (TApp (TLam x u) a) (TLet x a v)

@0 meet : ∀ {α γ} {Γ : Context α} {r} {u v : Term γ} →
  (e : Environment α γ) (st : Stack γ) → Align u v →
  Σ[ z ∈ State α ] Path Γ r (MkState e u st) z × Path Γ r (MkState e v st) z
meet e st same = _ , done , done
meet e st (annL h) = let (z , p , q) = meet e st h in z , next refl p , q
meet e st (annR h) = let (z , p , q) = meet e st h in z , p , next refl q
meet e st (app {a = a} h) =
  let (z , p , q) = meet e (FApp a ∷ st) h in z , next refl p , next refl q
meet e st (proj {p = f} h) =
  let (z , p , q) = meet e (FProj f ∷ st) h in z , next refl p , next refl q
meet e st (split {d = d} {i} {bs = bs} {m} h) =
  let (z , p , q) = meet e (FCase d i bs m ∷ st) h in z , next refl p , next refl q
meet e st (local {x} {a} h) =
  let (z , p , q) = meet (EnvCons e x a) (weakenStack (subBindDrop subRefl) st) h
  in z , next refl p , next refl q
meet e st (beta {x} {a} h) =
  let (z , p , q) = meet (EnvCons e x a) (weakenStack (subBindDrop subRefl) st) h
  in z , next refl (next refl p) , next refl q

-- Align never reads a source context. It survives arbitrary images,
-- even when the substitution does not preserve unrelated let equations.
@0 replace : ∀ {u v} (σ : α ⇒ β) → Align u v → Align (substTerm σ u) (substTerm σ v)
replace σ same = same
replace σ (annL h) = annL (replace σ h)
replace σ (annR h) = annR (replace σ h)
replace σ (app h) = app (replace σ h)
replace σ (proj h) = proj (replace σ h)
replace σ (split h) = split (replace σ h)
replace σ (local h) = local (replace (liftBindSubst σ) h)
replace σ (beta h) = beta (replace (liftBindSubst σ) h)

data Chain {α : Scope Name} : Term α → Term α → Set where
  link : ∀ {u v} → Align u v → Chain u v
  flip-link : ∀ {u v} → Chain u v → Chain v u
  via : ∀ {u v w} → Chain u v → Chain v w → Chain u w

@0 run-chain : ∀ {σ : α ⇒ β} {Δ u v w} → Chain u v →
  ReducesTo Δ (substTerm σ u) w → ReducesTo Δ (substTerm σ v) w
@0 reverse-chain : ∀ {σ : α ⇒ β} {Δ u v w} → Chain u v →
  ReducesTo Δ (substTerm σ v) w → ReducesTo Δ (substTerm σ u) w

run-chain {σ = σ} {Δ} (link h) (⟨ r ⟩ p) =
  let (z , a , b) = meet {Γ = Δ} {r = r} EnvNil [] (replace σ h)
  in ⟨ r ⟩ (prepend b (suffix a p))
run-chain {σ = σ} (flip-link h) p = reverse-chain {σ = σ} h p
run-chain {σ = σ} (via h k) p = run-chain {σ = σ} k (run-chain {σ = σ} h p)

reverse-chain {σ = σ} {Δ} (link h) (⟨ r ⟩ p) =
  let (z , a , b) = meet {Γ = Δ} {r = r} EnvNil [] (replace σ h)
  in ⟨ r ⟩ (prepend a (suffix b p))
reverse-chain {σ = σ} (flip-link h) p = run-chain {σ = σ} h p
reverse-chain {σ = σ} (via h k) p = reverse-chain {σ = σ} h (reverse-chain {σ = σ} k p)

@0 close : ∀ {Δ u v w} (σ : α ⇒ β) → Chain u v →
  ReducesTo Δ (substTerm σ u) w → Join Δ (substTerm σ u) (substTerm σ v)
close σ h p = _ , p , run-chain {σ = σ} h p

-- Separate weak-head termination from the typing proof. A stable
-- source answer supplies it uniformly, and a chain transports it
-- without ever requiring the intermediate terms to normalize separately.
@0 Ready : Context α → Term α → Set
Ready {α} Γ u = ∀ {@0 β} {σ : α ⇒ β} {Δ} → Env σ Γ Δ →
  Σ[ w ∈ Term β ] ReducesTo Δ (substTerm σ u) w

@0 ready : ReducesTo Γ u w → IsStableWHNF w → Ready Γ u
ready {Γ = Γ} p h {σ = σ} {Δ} e =
  _ , C.reduce-image {σ = σ} {Γ} {Δ} (equations (snd e)) p h

@0 along : Chain u v → Ready Γ u → Ready Γ v
along h n {σ = σ} e = let (w , p) = n e in w , run-chain {σ = σ} h p

@0 stable-cast : ∀ {α} {Γ : Context α} {s t u v a} →
  (d : Γ ⊢ s ≅ˢ t) → C.SortsOK d → Chain u v → Ready Γ u →
  Stable Γ a (El s u) → Family Γ (El t v) → Stable Γ a (El t v)
stable-cast {Γ = Γ} {u = u} {v} d ok h n p b {σ = σ} {Δ} e =
  let (w , q) = n e
  in cast {σ = σ} {Γ} {Δ} {u = u} {v} (equations (snd e)) d ok
       (close σ h q) (p e) (b e)
