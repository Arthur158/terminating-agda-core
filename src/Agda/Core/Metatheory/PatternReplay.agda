{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl; coerce-subBindDrop-subRefl)

module Agda.Core.Metatheory.PatternReplay
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 α : Scope Name
  @0 β : RScope Name
  d : NameData
  c : NameDataCon d
  i : NameIn α
  vs : List (NameIn α)
  eqs : List (PatEq α)

-- Membership preserves the full equation, including the order of the fields.
data Recorded (p : PatEq α) : List (PatEq α) → Set where
  first : ∀ {ps} → Recorded p (p ∷ ps)
  later : ∀ {q ps} → Recorded p ps → Recorded p (q ∷ ps)

@0 same-names : ∀ (xs ys : List (NameIn α)) → eqNameList xs ys ≡ True → xs ≡ ys
same-names [] [] _ = refl
same-names [] (_ ∷ _) ()
same-names (_ ∷ _) [] ()
same-names (x ∷ xs) (y ∷ ys) ok with decIn (proj₂ x) (proj₂ y)
... | False ⟨ _ ⟩ = case ok of λ ()
... | True ⟨ refl ⟩ = cong (x ∷_) (same-names xs ys ok)

@0 found : ∀ d (c : NameDataCon d) vs (eqs : List (PatEq α)) →
  findPatEq d c vs eqs ≡ Just i → Recorded (MkPatEq d c vs i) eqs
found d c vs [] ()
found d c vs (MkPatEq d′ c′ ws j ∷ ps) h with decIn (proj₂ d) (proj₂ d′)
... | False ⟨ _ ⟩ = later (found d c vs ps h)
... | True ⟨ refl ⟩ with decInR (proj₂ c) (proj₂ c′)
...   | False ⟨ _ ⟩ = later (found d c vs ps h)
...   | True ⟨ refl ⟩ with eqNameList vs ws in test
...     | False = later (found d c vs ps h)
...     | True with same-names vs ws test | h
...       | refl | refl = first

@0 valueOf : Subst α mempty → NameIn α → Term mempty
valueOf θ i = substTerm θ (TVar i)

@0 values : Subst α mempty → List (NameIn α) → List (Term mempty)
values θ [] = []
values θ (i ∷ is) = valueOf θ i ∷ values θ is

@0 flatten : TermS mempty β → List (Term mempty)
flatten TSNil = []
flatten (TSCons t ts) = t ∷ flatten ts

opaque
  unfolding ScopeThings RScope extScope subExtScope rScopeVars
  @0 old : ∀ {@0 γ} (r : Singleton β) (p : α ⊆ γ) (θ : Subst γ mempty)
    (ts : TermS mempty β) (i : NameIn α) →
    valueOf (extSubst θ ts) (weakenNameIn (subExtScope r p) i) ≡ valueOf θ (weakenNameIn p i)
  old (sing []) p θ TSNil i = refl
  old (sing (Erased x ∷ xs)) p θ (TSCons t ts) (⟨ y ⟩ k) =
    trans (old (sing xs) (subBindDrop {y = x} p) (θ ▹ x ↦ t) ts (⟨ y ⟩ k))
      (lookupSubst-cons-there-c θ t y (coerce p k))

  @0 preserved : ∀ (r : Singleton β) (θ : Subst α mempty) (ts : TermS mempty β) i →
    valueOf (extSubst θ ts) (weakenNameIn (subExtScope r subRefl) i) ≡ valueOf θ i
  preserved r θ ts (⟨ y ⟩ k) = trans (old r subRefl θ ts (⟨ y ⟩ k))
    (cong (lookupSubst θ y) (coerce-subRefl k))

  @0 fresh : ∀ (r : Singleton β) (θ : Subst α mempty) (ts : TermS mempty β) →
    values (extSubst θ ts) (rScopeVars r) ≡ flatten ts
  fresh (sing []) θ TSNil = refl
  fresh (sing (Erased x ∷ xs)) θ (TSCons t ts)
    rewrite preserved (sing xs) (θ ▹ x ↦ t) ts (⟨ x ⟩ inHere)
          | fresh (sing xs) (θ ▹ x ↦ t) ts = refl

-- The relation can identify differently written terms. In particular a
-- recorded scrutinee might only reduce to its constructor form.
module Semantics (_≈_ : Term mempty → Term mempty → Set) where
  data Fields : ∀ {@0 β} → TermS mempty β → List (Term mempty) → Set where
    nil : Fields TSNil []
    cons : ∀ {@0 x β} {t u us} {ts : TermS mempty β} → t ≈ u → Fields ts us →
      Fields (TSCons {x = x} t ts) (u ∷ us)

  @0 Holds : Subst α mempty → PatEq α → Set
  Holds θ (MkPatEq d c vs i) = ∀ ts → Fields ts (values θ vs) →
    TDataCon {d = d} c ts ≈ valueOf θ i

  @0 Valid : Subst α mempty → List (PatEq α) → Set
  Valid θ ps = ∀ {p} → Recorded p ps → Holds θ p

  @0 empty : ∀ (θ : Subst α mempty) → Valid θ []
  empty θ ()

  @0 weaken-valid : ∀ {@0 γ} (p : α ⊆ γ) (θ : Subst α mempty) (σ : Subst γ mempty)
    → (∀ i → valueOf σ (weakenNameIn p i) ≡ valueOf θ i)
    → ∀ ps → Valid θ ps → Valid σ (weakenPatEqs p ps)
  weaken-valid p θ σ same ps = go ps
    where
      @0 args : ∀ is → values σ (map (weakenNameIn p) is) ≡ values θ is
      args [] = refl
      args (i ∷ is) rewrite same i | args is = refl

      @0 go : ∀ qs → Valid θ qs → Valid σ (weakenPatEqs p qs)
      go [] _ ()
      go (MkPatEq d c is i ∷ qs) valid first ts h rewrite args is | same i = valid first ts h
      go (_ ∷ qs) valid (later m) = go qs (λ k → valid (later k)) m

  @0 binder : ∀ {@0 x} (θ : Subst α mempty) t ps → Valid θ ps →
    Valid (θ ▹ x ↦ t) (weakenPatEqs (subBindDrop subRefl) ps)
  binder {x = x} θ t = weaken-valid (subBindDrop subRefl) θ (θ ▹ x ↦ t) λ where
    (⟨ y ⟩ k) → trans (cong (lookupSubst (θ ▹ x ↦ t) y) (coerce-subBindDrop-subRefl k))
      (lookupSubst-cons-there-c θ t y k)

  @0 Observed : ∀ {d} (c : NameDataCon d) → TermS mempty (dataFieldScope c) →
    Subst α mempty → Maybe (NameIn α) → Set
  Observed c ts θ Nothing = ⊤
  Observed {d = d} c ts θ (Just i) = ∀ us → Fields us (flatten ts) →
    TDataCon {d = d} c us ≈ valueOf θ i

  @0 branch : ∀ d (c : NameDataCon d) r ts (θ : Subst α mempty) m ps →
    Valid θ ps → Observed c ts θ m →
    Valid (extSubst θ ts) (branchPatEqs d c r m ps)
  branch d c r ts θ Nothing ps valid _ =
    weaken-valid (subExtScope r subRefl) θ (extSubst θ ts) (preserved r θ ts) ps valid
  branch d c r ts θ (Just i) ps valid obs first us h
    rewrite fresh r θ ts | preserved r θ ts i = obs us h
  branch d c r ts θ (Just i) ps valid obs (later k) =
    weaken-valid (subExtScope r subRefl) θ (extSubst θ ts) (preserved r θ ts) ps valid k

  module Replay (@0 identity : ∀ t → t ≈ t)
    (@0 annotation : ∀ t A u → t ≈ u → TAnn t A ≈ u)
    {@0 α : Scope Name} (θ : Subst α mempty) (ps : List (PatEq α)) (@0 valid : Valid θ ps) where

    @0 term : ∀ e {i} → evalTermVar ps e ≡ Just i → substTerm θ e ≈ valueOf θ i
    @0 terms : ∀ {@0 β} (es : TermS α β) {vs} → evalTermVars ps es ≡ Just vs →
      Fields (substTermS θ es) (values θ vs)

    term (TVar i) refl = identity _
    term (TAnn e A) h = annotation _ _ _ (term e h)
    term (TDataCon {d} c es) h with evalTermVars ps es in hit
    ... | Nothing = case h of λ ()
    ... | Just vs = valid (found d c vs ps h) _ (terms es hit)
    term (TDef _) ()
    term (TData _ _ _) ()
    term (TRec _ _) ()
    term (TRecCon _ _) ()
    term (TLam _ _) ()
    term (TApp _ _) ()
    term (TProj _ _) ()
    term (TCase _ _ _ _ _) ()
    term (TPi _ _ _ _) ()
    term (TSort _) ()
    term TLevel ()
    term TLZero ()
    term (TLSuc _) ()
    term (TLMax _ _) ()
    term (TPrimTy _) ()
    term (TLit _) ()
    term (TLet _ _ _) ()

    terms TSNil refl = nil
    terms (TSCons e es) h with evalTermVar ps e in head-eq
    ... | Nothing = case h of λ ()
    ... | Just i with evalTermVars ps es in tail-eq
    ...   | Nothing = case h of λ ()
    ...   | Just is with h
    ...     | refl = cons (term e head-eq) (terms es tail-eq)
