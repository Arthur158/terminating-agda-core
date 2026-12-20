{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.Converter using (reduceToPi)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Pi)
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.PolyFamilies
open import Agda.Core.Metatheory.PolyImages
open import Agda.Core.Metatheory.LevelFamilies using (Expr; covered; typed; index; kind; small)
open import Agda.Core.Metatheory.DependentApplication using (Exact; check-exact; exact-ann; named; application)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable; lambda; cast)
open import Agda.Core.Metatheory.ConversionConfluence using (renameTopType-refl)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type; Kind; sort-formed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk; wkVar)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookup-subToSubst; substType-subToSubst-gen)
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.IntrinsicSubstitution as I
import Agda.Core.Metatheory.SimpleValidity as V
import Agda.Core.Metatheory.SimpleFormation as S

module Agda.Core.Metatheory.PolyChecking
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a : Type α
  @0 n : Nat

@0 domain : Poly Γ a n → C.TypeCovered Γ a
domain lev = C.level-domain
domain (set-at p) = C.universe-domain {s = STyp _} (kind (small p)) (C.set-term (covered p))
domain {Γ = Γ} (ref {i = i} p e) =
  C.ordinary refl (kind (small p)) (C.var i (transport (I.Formed Γ) (sym e)
    (sort-formed {s = STyp _} (kind (small p)))))
domain (arr {q = q} p r) =
  let k = kind (pi-kind (sort-of p) (sort-of r))
  in C.ordinary refl k (C.pi-term q (C.check-at (covered (index (sort-of p))) level-type)
    (C.check-at (covered (index (sort-of r))) level-type) (domain p) (domain r) k)

open import Agda.Core.Metatheory.CoreTypingMetatheory using (ctxWk-extend)
open import Agda.Core.Metatheory.PolyStrengthening using (reflect-poly)
import Agda.Core.Metatheory.PolySubstitution as Sub

@0 codomain : ∀ {Γ : Context α} {x q a m} {b : Type (α ▸ x)} →
  Poly Γ (pi q a b) (suc m) → Poly (Γ , x ∶ a) b m
codomain (arr _ r) = r

-- Count the actual arrows after substitution, independently of the
-- remaining source binders used by Chain.
@0 arity : Type α → Nat
arity (El _ (TPi _ _ _ b)) = suc (arity b)
arity _ = zero

@0 count : Poly Γ a n → n ≡ arity a
count lev = refl
count (set-at _) = refl
count (ref _ _) = refl
count (arr _ r) = cong suc (count r)

-- Arguments with both checker coverage and a syntactic substitution image.
data Code (Γ : Context α) : Term α → Type α → Set where
  as-level : ∀ {l} → Expr Γ l → Code Γ l levelType
  as-type : ∀ {l u m} → Poly Γ (El (STyp l) u) m → Code Γ u (sortType (STyp l))

@0 code-image : Code Γ v a → Sub.Image Γ v a
code-image (as-level p) = Sub.level p
code-image (as-type p) = Sub.type-image p

@0 code-checks : Code Γ v a → C.Checks Γ v a
code-checks (as-level p) = C.check-at (covered p) level-type
code-checks (as-type p) fl ρ eq = snd (domain p fl ρ eq)

data Body : ∀ {@0 α} → Context α → Term α → Type α → Nat → Set where
  use : ∀ {Γ : Context α} {i n} → Poly Γ (lookupVar Γ i) n →
    Body Γ (TVar i) (lookupVar Γ i) n
  lam : ∀ {Γ : Context α} {x q a m n} {u : Term (α ▸ x)} {b} →
    Poly Γ a m → Body (Γ , x ∶ a) u b n → Body Γ (TLam x u) (pi q a b) (suc n)

  annotated-body : ∀ {Γ : Context α} {u a n} →
    Body Γ u a n → Body Γ (TAnn u a) a n

  -- Keep the exact substituted type. Its Poly witness supplies the
  -- formation needed for the application and any enclosing binder.
  app : ∀ {Γ : Context α} {x q a m n j u v} {b : Type (α ▸ x)} →
    Body Γ u (pi q a b) (suc m) → Body Γ v a n →
    Poly Γ (substTop (singScope Γ) v b) j →
    Body Γ (TApp u v) (substTop (singScope Γ) v b) j

  call-code : ∀ {Γ : Context α} {x q a m u v} {b : Type (α ▸ x)} →
    Body Γ u (pi q a b) (suc m) → Code Γ v a →
    Body Γ (TApp u v) (substTop (singScope Γ) v b)
      (arity (substTop {t = Type} (singScope Γ) v b))

open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)

@0 shape : Body Γ u a n → Poly Γ a n
shape (use p) = p
shape (lam p r) = arr p (shape r)
shape (annotated-body t) = shape t
shape (app _ _ p) = p
shape {Γ = Γ} (call-code f t) =
  let j , p = Sub.single (code-image t) (codomain (shape f))
  in transport (Poly Γ _) (count p) p

@0 variable-image : ∀ {Γ : Context α} {i a n} →
  Body Γ (TVar i) a n → Sub.Image Γ (TVar i) a
variable-image (use {i = i} _) = Sub.variable′ i

-- The equality can simplify the displayed type without asking the
-- caller for any evidence about its formation.
@0 apply-as : ∀ {Γ : Context α} {x q a m n u v} {c : Type α} {b : Type (α ▸ x)} →
  Body Γ u (pi q a b) (suc m) → Body Γ v a n → Sub.Image Γ v a →
  substTop {t = Type} (singScope Γ) v b ≡ c → Body Γ (TApp u v) c (arity c)
apply-as {Γ = Γ} {u = u} {v} f t h refl =
  let j , p = Sub.single h (codomain (shape f))
  in transport (Body Γ (TApp u v) _) (count p) (app f t p)

@0 apply-variable : ∀ {Γ : Context α} {x q a m n u i} {b : Type (α ▸ x)} →
  Body Γ u (pi q a b) (suc m) → Body Γ (TVar i) a n →
  Body Γ (TApp u (TVar i)) (substTop (singScope Γ) (TVar i) b)
    (arity (substTop {t = Type} (singScope Γ) (TVar i) b))
apply-variable f t = apply-as f t (variable-image t) refl

-- In an open context, eliminating a nondependent binder is propositional.
-- Transport the result evidence and the body across the same equality.
@0 apply-body : ∀ {Γ : Context α} {x q a b m n u v} →
  Body Γ u (pi {x = x} q a (weakenType (subBindDrop subRefl) b)) (suc m) →
  Body Γ v a n → Body Γ (TApp u v) b m
apply-body {Γ = Γ} {x} {a = a} {b} {m} {u = u} {v} f t =
  let p = reflect-poly (ctxWk-extend {x = x} Γ a) b (codomain (shape f))
      e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) v b)
                (substType-id (singScope Γ) b)
  in transport (λ a → Body Γ (TApp u v) a m) e
    (app f t (transport (λ a → Poly Γ a m) (sym e) p))

@0 intro : Body Γ u a n → Checkable Γ u a
@0 synth : Body Γ u a n → Exact Γ u a

synth (use {i = i} p) = named i (original p)
synth (lam _ _) None ρ ()
synth (lam _ _) (More {{fl}}) ρ ()
synth (annotated-body t) = exact-ann
  (C.annotated (covered (index (sort-of (shape t)))) (domain (shape t)) (intro t))
synth (app f v p) = application (synth f) (intro v (original (shape v))) (λ _ → original p)

synth (call-code f t) = application (synth f) (code-checks t) (λ _ → original (shape (call-code f t)))

intro (annotated-body t) = C.check-at
  (C.annotated (covered (index (sort-of (shape t)))) (domain (shape t)) (intro t))
intro (call-code f t) = λ _ → check-exact (synth (call-code f t))
intro (app f v p) = λ _ → check-exact (synth (app f v p))
intro (use {i = i} p) = C.check-at (C.var i (original p))
intro {Γ = Γ} (lam {x = x} {q} {a} {u = u} {b} p r) =
  let Δ = Γ , x ∶ a
      e = sym (renameTopType-refl (singScope Γ) b)
      f = sort-of p
      s = sort-of (shape r)
      hi = transport (λ z → Δ ⊢ⁱ annotationLevel (typeSort z) ∶ levelType) e (typed (index s))
      k = transport (λ z → Kind Γ (piSort (typeSort a) (typeSort z))) e (kind (pi-kind f s))
  in lambda {Γ = Γ} {x} {x} {u} {pi q a b} {q} {a} {b}
      ReducesTo-refl-Pi (typed (index f)) hi (domain p)
      (transport (C.TypeCovered Δ) e (domain (shape r))) (transport (Checkable Δ u) e (intro r)) k

@0 Chain : (Γ : Context α) → Term α → Type α → Nat → Set
Chain Γ u a n = (fl : Fuel) (ρ : TCEnv) → ∀ {r} →
  runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r →
  fst r ≡ a × (Certified (snd r) × Residual Γ a n)

@0 start : Body Γ u a n → Chain Γ (TAnn u a) a n
start p fl ρ eq =
  let h = shape p
      e , c = exact-ann (C.annotated (covered (index (sort-of h))) (domain h) (intro p)) fl ρ eq
  in e , c , initial h

@0 exact : Chain Γ u a n → Exact Γ u a
exact h fl ρ eq = let e , c , _ = h fl ρ eq in e , c

@0 check : Chain Γ (TApp u v) a n → C.Checks Γ (TApp u v) a
check h = check-exact (exact h)

@0 Argument : (Γ : Context α) → Term α → Type α → Set
Argument Γ v a = (fl : Fuel) (ρ : TCEnv) → ∀ {d} →
  runTCM (checkTypeF {{fl = fl}} Γ v a) ρ ≡ Right d → Certified d × Image Γ v a

@0 level-arg : S.Local Γ → S.Fragment v → Argument Γ v levelType
level-arg g p fl ρ eq = let c , m = V.check-mobile fl ρ g p S.lev eq in c , level m

@0 variable-arg : ∀ {Γ : Context α} {i n} → Poly Γ (lookupVar Γ i) n →
  Argument Γ (TVar i) (lookupVar Γ i)
variable-arg {i = i} p fl ρ eq =
  C.check-at (C.var i (original p)) (original p) fl ρ eq , variable′ i

@0 weaken-env : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Env (subToSubst (singScope Γ) p) Γ Δ
weaken-env {Γ = Γ} {Δ} {p} cw {w} k
  rewrite lookup-subToSubst (singScope Γ) p w k =
  transport (Image Δ _) (trans (wkVar cw k)
    (sym (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) (lookupVar Γ (⟨ w ⟩ k)))))
    (variable′ (⟨ w ⟩ coerce p k))

@0 weakened : ∀ {p : α ⊆ β} → CtxWk p Γ Δ → Poly Γ a n → I.Formed Δ (weakenType p a)
weakened {Γ = Γ} {Δ} {a} {p = p} cw t =
  transport (I.Formed Δ) (substType-subToSubst-gen (lookup-subToSubst (singScope Γ) p) a)
    (formed {σ = subToSubst (singScope Γ) p} (weaken-env cw) t)

@0 type-arg : ∀ {l} → Poly Γ (El (STyp l) v) n → Argument Γ v (sortType (STyp l))
type-arg p fl ρ eq = snd (domain p fl ρ eq) , type-image (λ cw → weakened cw p)

-- Access the actual residual before certifying the next argument.
@0 step-chain : ∀ {Γ : Context α} {x q u v a n s} {b : Type (α ▸ x)} →
  Chain Γ u (El s (TPi q x a b)) (suc n) →
  (Residual Γ (El s (TPi q x a b)) (suc n) → (fl : Fuel) (ρ : TCEnv) → ∀ {d} →
    runTCM (checkTypeF {{fl = fl}} Γ v a) ρ ≡ Right d →
    Certified d × Residual Γ (substTop (singScope Γ) v b) n) →
  Chain Γ (TApp u v) (substTop (singScope Γ) v b) n
step-chain f arg None ρ ()
step-chain {Γ = Γ} {x} {q} {u} {v} {a} {b = b} f arg (More {{fl}}) ρ eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in et
... | Left _ = case eq of λ ()
... | Right (ty , t) with f fl ρ et
...   | refl , ht , res@(more _ _ _) with runTCM (reduceToPi Γ (TPi q x a b) "couldn't reduce term to a pi type") ρ
...     | Left _ = case eq of λ ()
...     | Right (_ , (⟨ _ ⟩ ((_ , _) ⟨ red ⟩))) with ReducesTo-det ReducesTo-refl-Pi red
...       | refl with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a b) (sortType (piSort (typeSort a) (typeSort b)))) ρ
...         | Left _ = case eq of λ ()
...         | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ in ee
...           | Left _ = case eq of λ ()
...           | Right e with eq
...             | refl =
  let he , r = arg res fl ρ ee
      cv = CType CSortRefl (CTRedL red CTRefl)
      t′ = TyConv {b = El (piSort (typeSort a) (typeSort b)) (TPi q x a b)} t cv
      n , z = C.join t′ e (cast {t = t} cv (I.formed (t , ht)) ht) he
  in refl , C.attach (TyApp t′ e) (valid r) n z , r

@0 next : ∀ {Γ : Context α} {x q u v a n} {b : Type (α ▸ x)} →
  Chain Γ u (pi q a b) (suc n) → Argument Γ v a →
  Chain Γ (TApp u v) (substTop (singScope Γ) v b) n
next {v = v} f arg = step-chain f λ res fl ρ ee →
  let he , m = arg fl ρ ee in he , advance {v = v} res m

-- In the final A → A step, keep the already established formation of A.
-- No level recheck or substitution evidence for the value is needed.
@0 finish-id : ∀ {Γ : Context α} {x q u v a} →
  Chain Γ u (pi {x = x} q a (weakenType (subBindDrop subRefl) a)) 1 →
  Checkable Γ v a → Chain Γ (TApp u v) a 0
finish-id {Γ = Γ} {x} {q} {u} {v} {a} f arg =
  let e = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) v a)
                (substType-id (singScope Γ) a)
  in transport (λ b → Chain Γ (TApp u v) b 0) e
    (step-chain {v = v} f λ where
      (more _ w _) fl ρ eq → arg w fl ρ eq , stop (transport (I.Formed Γ) (sym e) w))

-- Pi arguments can never be interpreted as a level or a type
-- parameter, including after weakening.
@0 function-arg : ∀ {Γ : Context α} {x q a v} {b : Type (α ▸ x)} →
  Checkable Γ v (pi q a b) → I.Formed Γ (pi q a b) → Argument Γ v (pi q a b)
function-arg h w fl ρ eq = h w fl ρ eq , (λ cw → (λ ()) , (λ l ()))

@0 pass-function : ∀ {Γ : Context α} {x y q r a u v n} {b : Type (α ▸ y)} {c : Type (α ▸ x)} →
  Chain Γ u (pi q (pi r a b) c) (suc n) → Checkable Γ v (pi r a b) →
  Chain Γ (TApp u v) (substTop (singScope Γ) v c) n
pass-function f h = step-chain f λ where
  res@(more _ w _) fl ρ eq →
    let d , m = function-arg h w fl ρ eq in d , advance res m

open import Agda.Core.Checkers.Converter using (convertType)
open import Agda.Core.Metatheory.CheckerTransfer using (map-ok)
open import Agda.Core.Metatheory.IntrinsicUniverses using (next-kind)

-- A computed level need not satisfy the Expr grammar. The level check
-- inside Set supplies the evidence for the weakened type image.
@0 universe-arg : ∀ {l} → S.Local Γ → S.Fragment l →
  Argument Γ (TSort (STyp l)) (sortType (STyp (TLSuc l)))
universe-arg g p None ρ ()
universe-arg {Γ = Γ} {l} g p (More {{fl}}) ρ eq
  with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ in et
... | Left _ = case eq of λ ()
... | Right t =
  let (n , c) , m = V.check-mobile fl ρ g p S.lev et
      a = sortType (STyp (TLSuc l))
      w = sort-formed {s = STyp (TLSuc l)} (next-kind {s = STyp l} (n , t , c))
      h = C.attach (TyType t) w n c
  in map-ok (runTCM (convertType Γ a a) ρ) (TyConv (TyType t)) eq λ cv _ e →
    transport Certified e (cast {t = TyType t} cv w h) ,
    type-image (λ cw → let d , j , r = m cw in sort-formed {s = STyp _} (j , d , r))

-- Even in a context containing open type variables, a literal zero
-- level needs no assumptions about the other entries.
@0 zero-arg : Argument Γ TLZero levelType
zero-arg fl ρ eq = C.check-at C.lzero level-type fl ρ eq , level (λ _ → I.zero-level)
