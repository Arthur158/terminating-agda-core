{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substType-SNil-id; substTerm-SNil-id; subst-sortType; substTerm-weaken-drop; inBindCase-there)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj; CtxWk; wkLet)
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil)
open import Agda.Core.Metatheory.ReductionSubst using (IsStableWHNF; isStableWHNF-stuck; ReducesTo-law)
import Agda.Core.Metatheory.IntrinsicSubstitution as I

module Agda.Core.Metatheory.IntrinsicLets
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.ReductionSubst public using (Link; Law; from-context)

private variable
  @0 α β γ : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a : Type α

@0 compose-law : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ Δ Θ} →
  Law σ Γ Δ → Law τ Δ Θ → Law (composeSubst σ τ) Γ Θ
compose-law {σ = σ} {τ} h g {w} k v eq
  rewrite lookup-composeSubst σ τ w k | sym (substTerm-comp σ τ v) with h k v eq
... | Left e = Left (cong (substTerm τ) e)
... | Right (j , e , q) rewrite e = g j (substTerm σ v) q

@0 Env : (σ : α ⇒ β) → Context α → Context β → Set
Env σ Γ Δ = I.Images σ Γ Δ × Law σ Γ Δ

@0 Stable : (Γ : Context α) → Term α → Type α → Set
Stable {α} Γ u a = ∀ {@0 β} {σ : α ⇒ β} {Δ} → Env σ Γ Δ → Δ ⊢ⁱ substTerm σ u ∶ substType σ a

@0 embed : I.Stable Γ u a → Stable Γ u a
embed h (im , _) = h im

@0 identity : (Γ : Context α) → I.ContextOK Γ → Env (idSubst (singScope Γ)) Γ Γ
identity Γ ok = I.identity Γ ok , law
  where
  @0 law : Law (idSubst (singScope Γ)) Γ Γ
  law {w} k v eq = Right (k , substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k)) ,
    trans eq (cong Just (sym (substTerm-id (singScope Γ) v))))

private
  @0 invert-map : ∀ {A B : Set} {f : A → B} {m : Maybe A} {b : B}
    → fmap f m ≡ Just b → Σ[ a ∈ A ] (m ≡ Just a × f a ≡ b)
  invert-map {m = Just a} refl = a , refl , refl

  @0 tail-link : ∀ {@0 x w} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
    (h : Law σ Γ Δ) (k : w ∈ α) (t : Term β) (b : Term (α ▸ x))
    → (fmap {{iFunctorMaybe}} (weakenTerm {α = α} (subBindDrop {y = x} subRefl)) (lookupLet Γ k)) ≡ Just b
    → Link Δ w (lookupSubst (σ ▹ x ↦ t) w (inThere k)) (substTerm (σ ▹ x ↦ t) b)
  tail-link {x = x} {w} {Γ} {Δ} {σ} h k t b eq =
    let (u , l , p) = invert-map {f = weakenTerm (subBindDrop {y = x} subRefl)} {m = lookupLet Γ k} eq
        e = lookupSubst-cons-there-c {y = x} σ t w k
        q = trans (sym (substTerm-weaken-drop {x = x} σ t u)) (cong (substTerm (σ ▹ x ↦ t)) p)
    in case h k u l of λ where
      (Left r) → Left (trans e (trans r q))
      (Right (j , r , s)) → Right (j , trans e r , trans s (cong Just q))

opaque
  unfolding ScopeThings
  @0 empty : Env SNil CtxEmpty Δ
  empty = I.empty , λ where (_ ⟨ () ⟩)

  -- Extending a variable binding imposes no equation on its image.
  @0 bind-law : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} (a : Type α) (t : Term β) →
    Law σ Γ Δ → Law (σ ▹ x ↦ t) (Γ , x ∶ a) Δ
  bind-law {x = x} {σ} {Γ} {Δ} a t h = law
    where
    @0 law : Law (σ ▹ x ↦ t) (Γ , x ∶ a) Δ
    law (Zero ⟨ IsZero refl ⟩) b ()
    law (Suc n ⟨ IsSuc k ⟩) b eq = tail-link {x = x} {Γ = Γ} {Δ} {σ} h (n ⟨ k ⟩) t b
      (trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) eq)

  @0 extend : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} {a : Type α} {t : Term β} →
    Env σ Γ Δ → Δ ⊢ⁱ t ∶ substType σ a → Env (σ ▹ x ↦ t) (Γ , x ∶ a) Δ
  extend {x = x} {σ} {Γ} {Δ} {a} {t} (im , h) d = I.extend {x = x} {σ} {Γ} {Δ} {a = a} im d ,
    bind-law {x = x} {σ} {Γ} {Δ} a t h

  -- Extending the equation law needs no typing assumption on the image.
  @0 define-law : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} {a : Type α} {v : Term α} →
    Law σ Γ Δ → Law (σ ▹ x ↦ substTerm σ v) (CtxLet Γ x v a) Δ
  define-law {β = β} {x = x} {σ} {Γ} {Δ} {a} {v} h = law
    where
    @0 t : Term β
    t = substTerm σ v
    @0 law : Law (σ ▹ x ↦ t) (CtxLet Γ x v a) Δ
    law (Zero ⟨ IsZero refl ⟩) b eq = Left (trans (sym (substTerm-weaken-drop {x = x} σ t v))
      (cong (substTerm (σ ▹ x ↦ t)) (just-inj eq)))
    law (Suc n ⟨ IsSuc k ⟩) b eq = tail-link {x = x} {Γ = Γ} {Δ} {σ} h (n ⟨ k ⟩) t b
      (trans (sym (inBindCase-there (n ⟨ k ⟩) (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q)
        (λ _ → Just (weakenTerm (subBindDrop subRefl) v)))) eq)

  @0 define : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} {a : Type α} {v : Term α} →
    Env σ Γ Δ → Δ ⊢ⁱ substTerm σ v ∶ substType σ a →
    Env (σ ▹ x ↦ substTerm σ v) (CtxLet Γ x v a) Δ
  define {β = β} {x = x} {σ} {Γ} {Δ} {a} {v} (im , h) d = I.let-image {x = x} {σ} {Γ} {Δ} {a = a} {v = v} im d ,
    define-law {x = x} {σ} {Γ} {Δ} {a} {v} h

-- Both beta and zeta now admit bodies which depend on earlier equations.
@0 beta : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} {a : Type α}
  {body : Term (α ▸ x)} {b : Type (α ▸ x)} {t : Term β} →
  Env σ Γ Δ → Δ ⊢ⁱ t ∶ substType σ a → Stable (Γ , x ∶ a) body b →
  Δ ⊢ⁱ substTerm (σ ▹ x ↦ t) body ∶ substType (σ ▹ x ↦ t) b
beta {x = x} {σ} {Γ} {Δ} {a} h d p = p (extend {x = x} {σ} {Γ} {Δ} {a} h d)

@0 zeta : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} {a : Type α}
  {body : Term (α ▸ x)} {b : Type (α ▸ x)} {v : Term α} →
  Env σ Γ Δ → Δ ⊢ⁱ substTerm σ v ∶ substType σ a → Stable (CtxLet Γ x v a) body b →
  Δ ⊢ⁱ substTerm (σ ▹ x ↦ substTerm σ v) body ∶ substType (σ ▹ x ↦ substTerm σ v) b
zeta {x = x} {σ} {Γ} {Δ} {a} {v = v} h d p = p (define {x = x} {σ} {Γ} {Δ} {a} {v} h d)

@0 Persistent : (σ : α ⇒ β) → Context α → Context β → Set
Persistent {α} σ Γ Δ = ∀ {@0 w} (k : w ∈ α) →
  Stable Δ (lookupSubst σ w k) (substType σ (lookupVar Γ (⟨ w ⟩ k)))

@0 compose : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ Δ Θ} →
  Law σ Γ Δ → Persistent σ Γ Δ → Env τ Δ Θ → Env (composeSubst σ τ) Γ Θ
compose {σ = σ} {τ} {Γ} {Δ} {Θ} h p e = images , compose-law {σ = σ} {τ} {Γ} {Δ} {Θ} h (snd e)
  where
  @0 images : I.Images (composeSubst σ τ) Γ Θ
  images {w} k rewrite lookup-composeSubst σ τ w k | sym (substType-comp σ τ (lookupVar Γ (⟨ w ⟩ k))) = p k e

@0 specialize : ∀ {σ : α ⇒ β} {Γ Δ u a} → Law σ Γ Δ → Persistent σ Γ Δ →
  Stable Γ u a → Stable Δ (substTerm σ u) (substType σ a)
specialize {σ = σ} {Γ} {Δ} {u} {a} h p q {σ = τ} {Θ} e
  rewrite substTerm-comp σ τ u | substType-comp σ τ a = q (compose {σ = σ} {τ} {Γ} {Δ} {Θ} h p e)

private
  @0 already : ∀ {Γ : Context α} {v} → IsStableWHNF v → ReducesTo Γ v v
  already {Γ = Γ} {v} h = ⟨ sing sig ⟩ (More {{None}} ⟨ run ⟩)
    where
    @0 run : reduce Γ (sing sig) v {{More {{None}}}} ≡ Just v
    run rewrite isStableWHNF-stuck Γ (sing sig) {EnvNil} {v} h | substTerm-id (singScope Γ) v = refl

  @0 unfold-var : ∀ {Γ : Context α} {@0 w} {k : w ∈ α} {v z} →
    lookupLet Γ k ≡ Just v → ReducesTo Γ v z → ReducesTo Γ (TVar (⟨ w ⟩ k)) z
  unfold-var {Γ = Γ} {w} {k} {v} {z} eq (⟨ r ⟩ (fl ⟨ ev ⟩)) = ⟨ r ⟩ (More {{fl}} ⟨ run ⟩)
    where
    @0 run : reduce Γ r (TVar (⟨ w ⟩ k)) {{More {{fl}}}} ≡ Just z
    run rewrite eq | weakenTerm-id v = ev

  @0 via-link : ∀ {Γ : Context α} {@0 w} {s : Sort α} {u t v z} →
    Link Γ w t v → ReducesTo Γ v z → Γ ⊢ⁱ t ∶ sortType s →
    Γ ⊢ⁱ u ∶ El s v → Γ ⊢ⁱ u ∶ El s t
  via-link (Left refl) _ _ d = d
  via-link {Γ = Γ} {w} {s} (Right (j , refl , eq)) ev (wf , n , p) d =
    I.cast d (CType CSortRefl (CTRedL ev (CTRedR (unfold-var {Γ = Γ} {w} {j} eq ev) CTRefl))) (n , wf , p)

-- A type alias can be kept or substituted away. The retained case
-- obtains formation from the image and conversion from a common reduct.
@0 computed-alias : ∀ {Γ : Context α} {@0 w} (k : w ∈ α) {v u z : Term α} {s : Sort α} →
  lookupLet Γ k ≡ Just v → lookupVar Γ (⟨ w ⟩ k) ≡ sortType s →
  ReducesTo Γ v z → IsStableWHNF z → Stable Γ u (El s v) → Stable Γ u (El s (TVar (⟨ w ⟩ k)))
computed-alias {Γ = Γ} {w} k {v} {u} {z} {s} eq ty ev h p {σ = σ} {Δ} e =
  via-link {Γ = Δ} {w} {substSort σ s} (snd e k v eq)
    (ReducesTo-law {σ = σ} {Γ} {Δ} (snd e) ev h)
    (transport (λ a → Δ ⊢ⁱ lookupSubst σ w k ∶ a)
      (trans (cong (substType σ) ty) (subst-sortType σ s)) (fst e k)) (p e)

@0 alias : ∀ {Γ : Context α} {@0 w} (k : w ∈ α) {v u : Term α} {s : Sort α} →
  lookupLet Γ k ≡ Just v → lookupVar Γ (⟨ w ⟩ k) ≡ sortType s →
  IsStableWHNF v → Stable Γ u (El s v) → Stable Γ u (El s (TVar (⟨ w ⟩ k)))
alias {Γ = Γ} {w} k {v} {u} {s} eq ty h =
  computed-alias {Γ = Γ} {w} k {v} {u} {v} {s} eq ty (already {Γ = Γ} {v} h) h

@0 weakening-law : ∀ {p : α ⊆ β} {Γ Δ} → CtxWk p Γ Δ →
  Law (subToSubst (singScope Γ) p) Γ Δ
weakening-law {p = p} {Γ} cw {w} k v eq = Right (coerce p k , lookup-subToSubst (singScope Γ) p w k ,
    trans (wkLet cw k) (trans (cong (λ m → weakenTerm p <$> m) eq)
      (cong Just (sym (substTerm-subToSubst (singScope Γ) p v)))))

@0 weakening : ∀ {p : α ⊆ β} {Γ Δ} → CtxWk p Γ Δ → I.ContextOK Δ →
  Env (subToSubst (singScope Γ) p) Γ Δ
weakening {p = p} {Γ} {Δ} cw ok = I.weakening cw ok , weakening-law cw

@0 alias-conversion : ∀ {Γ : Context α} {@0 w} (k : w ∈ α) {v : Term α} {s : Sort α} →
  lookupLet Γ k ≡ Just v → IsStableWHNF v →
  Γ ⊢ El s v ≅ᵀ El s (TVar (⟨ w ⟩ k))
alias-conversion {Γ = Γ} {w} k {v} eq h =
  CType CSortRefl (CTRedR (unfold-var {Γ = Γ} {w} {k} eq (already {Γ = Γ} {v} h)) CTRefl)

-- The result has the actual type used by the let typing rule.
private variable
  @0 x : Name
  @0 dom : Type mempty
  @0 rhs : Term mempty

@0 zeta-closed : ∀ {body : Term (mempty ▸ x)} {b : Type (mempty ▸ x)}
  → CtxEmpty ⊢ⁱ rhs ∶ dom → Stable (CtxLet CtxEmpty x rhs dom) body b
  → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ rhs) body ∶ substTop (singScope CtxEmpty) rhs b
zeta-closed {x = x} {rhs = rhs} {dom = dom} {body = v} {b} arg h =
  let t = transport (λ z → CtxEmpty ⊢ⁱ z ∶ substType SNil dom) (sym (substTerm-SNil-id rhs))
          (transport (λ z → CtxEmpty ⊢ⁱ rhs ∶ z) (sym (substType-SNil-id dom)) arg)
      p = zeta {x = x} {σ = SNil} {Γ = CtxEmpty} {a = dom} {body = v} {b} {v = rhs} empty t h
  in transport (λ σ → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ rhs) v ∶ substType σ b)
       (sym (subId-nil {x = x} rhs))
       (transport (λ z → CtxEmpty ⊢ⁱ substTerm (SNil ▹ x ↦ z) v ∶ substType (SNil ▹ x ↦ z) b)
         (substTerm-SNil-id rhs) p)

@0 now : I.ContextOK Γ → Stable Γ u a → Γ ⊢ⁱ u ∶ a
now {Γ = Γ} {u} {a} ok p =
  transport (λ v → Γ ⊢ⁱ v ∶ a) (substTerm-id (singScope Γ) u)
    (transport (λ b → Γ ⊢ⁱ substTerm (idSubst (singScope Γ)) u ∶ b)
      (substType-id (singScope Γ) a) (p (identity Γ ok)))

-- In a context without definitions the additional law is vacuous.
@0 without-lets : ∀ {Γ : Context α} {u a} →
  (∀ {@0 w} (k : w ∈ α) → lookupLet Γ k ≡ Nothing) →
  Stable Γ u a → I.Stable Γ u a
without-lets {Γ = Γ} absent p {σ = σ} {Δ} im = p (im , law)
  where
  @0 law : Law σ Γ Δ
  law k v eq with trans (sym (absent k)) eq
  ... | ()

-- A converse to compose for the image component. Only the let law
-- is needed separately to turn persistent images into an environment.
@0 necessary : ∀ {σ : α ⇒ β} {Γ Δ} →
  (∀ {@0 γ} {τ : β ⇒ γ} {Θ} → Env τ Δ Θ → Env (composeSubst σ τ) Γ Θ) →
  Persistent σ Γ Δ
necessary {σ = σ} {Γ} {Δ} extend-env {w} k {σ = τ} {Θ} e
  rewrite substTerm-comp σ τ (TVar (⟨ w ⟩ k)) | substType-comp σ τ (lookupVar Γ (⟨ w ⟩ k)) =
    fst (extend-env e) k

-- Both the annotation and the argument may depend on local equations.
@0 annotate : ∀ {Γ : Context α} {u : Term α} {a : Type α} →
  Stable Γ (annotationLevel (typeSort a)) levelType →
  Stable Γ (unType a) (sortType (typeSort a)) → Stable Γ u a → Stable Γ (TAnn u a) a
annotate {a = El s v} lev wf d {σ = σ} {Δ} e =
  I.annotate {Γ = Δ} {a = El (substSort σ s) (substTerm σ v)}
    (transport (λ l → Δ ⊢ⁱ l ∶ levelType) (Agda.Core.Metatheory.CoreSubjectReduction.subst-annotationLevel σ s) (lev e))
    (transport (λ b → Δ ⊢ⁱ substTerm σ v ∶ b) (subst-sortType σ s) (wf e)) (d e)
