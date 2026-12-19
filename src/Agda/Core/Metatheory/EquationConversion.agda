{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (TypeHead; ConvHeadSafe; ReducesToHead; ReducesToHead-unique; ReducesTo-idem; eqPrimType-sound;
    HKLevel; HKSort; HKPi; HKData; HKRec; HKPrimTy; ReducesTo-refl-Sort; ReducesTo-refl-Level;
    ReducesTo-refl-PrimTy; ReducesTo-refl-Pi; ReducesTo-refl-Data; ReducesTo-refl-Rec)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (ctxWk-drop-extend; inBindCase-there; substTerm-weaken-lift; substSort-preserves-prop;
    subst-instDataParTel; subst-instDataIxTel; subst-instRecParTel; subst-instConIndTel;
    subst-instRecConArgTel; substTel-substTop; subst-etaProjTermS)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (wkLet; ReducesTo-det)
open import Agda.Core.Metatheory.ReductionSubst
  using (Equations; equations; Law; IsStableWHNF; ReducesTo-law)
open import Agda.Core.Metatheory.DeclarativeConversionMetatheory using (renameTop-substitution)

-- Transport the original conversion judgments. This does not claim
-- that the converter will discover the transported derivations.
module Agda.Core.Metatheory.EquationConversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 Δ : Context β
  @0 u v : Term α
  @0 a b : Type α
  @0 s t : Sort α

private
  @0 invert-map : ∀ {A B : Set} {f : A → B} {m : Maybe A} {b : B}
    → fmap f m ≡ Just b → Σ[ a ∈ A ] (m ≡ Just a × f a ≡ b)
  invert-map {m = Just a} refl = a , refl , refl

opaque
  unfolding ScopeThings
  -- The fresh variable is not a definition. All older equations are
  -- shifted together on the two sides of the lifted substitution.
  @0 lift : ∀ {@0 x} {σ : α ⇒ β} {Γ Δ} (a : Type α) → Equations σ Γ Δ →
    Equations (liftBindSubst {x = x} {y = x} σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
  lift {x = x} {σ} {Γ} {Δ} a (equations h) = equations law
    where
    @0 law : Law (liftBindSubst {x = x} {y = x} σ) (Γ , x ∶ a) (Δ , x ∶ substType σ a)
    law (Zero ⟨ IsZero refl ⟩) _ ()
    law {w} (Suc n ⟨ IsSuc k ⟩) body eq =
      let p = subBindDrop {y = x} subRefl
          l = trans (sym (inBindCase-there (n ⟨ k ⟩)
            (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) eq
          (v , lv , ev) = invert-map {f = weakenTerm (subBindDrop {y = x} subRefl)} {m = lookupLet Γ (n ⟨ k ⟩)} l
          et = trans (lookupSubst-cons-there-c {y = x} (weakenSubst p σ)
            (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩)) (lookupSubst-weaken-c p σ w (n ⟨ k ⟩))
          eb = trans (sym (substTerm-weaken-lift {x = x} σ v))
            (cong (substTerm (liftBindSubst {x = x} {y = x} σ)) ev)
      in case h (n ⟨ k ⟩) v lv of λ where
        (Left r) → Left (trans et (trans (cong (weakenTerm p) r) eb))
        (Right (j , r , q)) → Right (coerce p j , trans et (cong (weakenTerm p) r) ,
          trans (wkLet (ctxWk-drop-extend {x = x} Δ (substType σ a)) j)
            (trans (cong (fmap (weakenTerm p)) q) (cong Just eb)))

@0 reduce-image : ∀ {σ : α ⇒ β} {Γ Δ u v} → Equations σ Γ Δ → ReducesTo Γ u v → IsStableWHNF v →
  ReducesTo Δ (substTerm σ u) (substTerm σ v)
reduce-image {σ = σ} {Γ} {Δ} (equations h) = ReducesTo-law {σ = σ} {Γ} {Δ} h

@0 LevelsOK : ∀ {i} → Γ ⊢ u +[ i ]≤ˡ v → Set
LevelsOK LLRefl = ⊤
LevelsOK LLZero = ⊤
LevelsOK (LLSucL p) = LevelsOK p
LevelsOK (LLSucR p) = LevelsOK p
LevelsOK (LLSucBoth p) = LevelsOK p
LevelsOK (LLMaxL p q) = LevelsOK p × LevelsOK q
LevelsOK (LLMaxR1 p) = LevelsOK p
LevelsOK (LLMaxR2 p) = LevelsOK p
LevelsOK (LLRedL {u' = w} _ p) = IsStableWHNF w × LevelsOK p
LevelsOK (LLRedR {v' = w} _ p) = IsStableWHNF w × LevelsOK p
LevelsOK {u = u} {v} (LLNeu _) = u ≡ v

@0 levels : ∀ {σ : α ⇒ β} {Γ Δ u v i} → Equations σ Γ Δ → (d : Γ ⊢ u +[ i ]≤ˡ v) → LevelsOK d →
  Δ ⊢ substTerm σ u +[ i ]≤ˡ substTerm σ v
levels e LLRefl _ = LLRefl
levels e LLZero _ = LLZero
levels e (LLSucL p) h = LLSucL (levels e p h)
levels e (LLSucR p) h = LLSucR (levels e p h)
levels e (LLSucBoth p) h = LLSucBoth (levels e p h)
levels e (LLMaxL p q) (h , k) = LLMaxL (levels e p h) (levels e q k)
levels e (LLMaxR1 p) h = LLMaxR1 (levels e p h)
levels e (LLMaxR2 p) h = LLMaxR2 (levels e p h)
levels e (LLRedL r p) (h , k) = LLRedL (reduce-image e r h) (levels e p k)
levels e (LLRedR r p) (h , k) = LLRedR (reduce-image e r h) (levels e p k)
levels e (LLNeu _) refl = LLRefl

@0 SortsOK : Γ ⊢ s ≅ˢ t → Set
SortsOK (CSortTyp p q) = LevelsOK p × LevelsOK q
SortsOK (CSortProp p q) = LevelsOK p × LevelsOK q
SortsOK (CSortSSet p q) = LevelsOK p × LevelsOK q
SortsOK _ = ⊤

@0 sorts : ∀ {σ : α ⇒ β} {Γ Δ s t} → Equations σ Γ Δ → (d : Γ ⊢ s ≅ˢ t) → SortsOK d →
  Δ ⊢ substSort σ s ≅ˢ substSort σ t
sorts e CSortRefl _ = CSortRefl
sorts e (CSortTyp p q) (h , k) = CSortTyp (levels e p h) (levels e q k)
sorts e (CSortProp p q) (h , k) = CSortProp (levels e p h) (levels e q k)
sorts e (CSortSSet p q) (h , k) = CSortSSet (levels e p h) (levels e q k)
sorts e (CSortInf m n eq) _ = CSortInf m n eq
sorts e (CSortPropInf m n eq) _ = CSortPropInf m n eq
sorts e (CSortSSetInf m n eq) _ = CSortSSetInf m n eq

-- Every reduction used for transport must end at a stable head.
-- A neutral comparison is usable when the endpoints are identical,
-- even when their images cease to be neutral.
@0 TypesOK : Γ ⊢ a ≅ᵀ b → Set
@0 HeadsOK : Γ ⊢ u ≅ᵀᵐ v → Set
@0 TermsOK : Γ ⊢ u ≅ v ∶ a → Set
@0 SpinesOK : ∀ {@0 r} {Γ : Context α} {us vs : TermS α r} {tel} → Γ ⊢ˢ us ⇔ vs ∶ tel → Set

TypesOK CTypeRefl = ⊤
TypesOK (CType p q) = SortsOK p × HeadsOK q
HeadsOK CTRefl = ⊤
HeadsOK (CTRedL {u' = w} _ p) = IsStableWHNF w × HeadsOK p
HeadsOK (CTRedR {v' = w} _ p) = IsStableWHNF w × HeadsOK p
HeadsOK (CTSort p) = SortsOK p
HeadsOK CTLevel = ⊤
HeadsOK (CTPrimTy _ _ _) = ⊤
HeadsOK (CTPi p q) = TypesOK p × TypesOK q
HeadsOK (CTData _ p q) = SpinesOK p × SpinesOK q
HeadsOK (CTRec _ p) = SpinesOK p
HeadsOK {u = u} {v} (CTNeu _) = u ≡ v
TermsOK CRefl = ⊤
TermsOK (CPropIrrel _) = ⊤
TermsOK (CTyRed {ta' = w} _ p) = IsStableWHNF w × TermsOK p
TermsOK (CFunEta p) = TermsOK p
TermsOK (CRecEta _ _ _ p) = SpinesOK p
TermsOK (CRedL {u' = w} _ p) = IsStableWHNF w × TermsOK p
TermsOK (CRedR {v' = w} _ p) = IsStableWHNF w × TermsOK p
TermsOK (CDataCon _ p) = SpinesOK p
TermsOK (CRecCon _ p) = SpinesOK p
TermsOK (CTypeTerm p) = HeadsOK p
TermsOK (CLevel p q) = LevelsOK p × LevelsOK q
TermsOK (CLit _ _ _ _ _) = ⊤
TermsOK {u = u} {v} (CNeu _) = u ≡ v
SpinesOK CSNil = ⊤
SpinesOK (CSCons p q) = TermsOK p × SpinesOK q

opaque
  unfolding ScopeThings
  @0 eta-image : ∀ {@0 x} (σ : α ⇒ β) (u : Term α) →
    substTerm (liftBindSubst {x = x} {y = x} σ) (TApp (weakenTerm (subBindDrop subRefl) u) (TVar (⟨ x ⟩ inHere)))
      ≡ TApp (weakenTerm (subBindDrop subRefl) (substTerm σ u)) (TVar (⟨ x ⟩ inHere))
  eta-image {x = x} σ u =
    cong (λ t → TApp t (TVar (⟨ x ⟩ inHere))) (substTerm-weaken-lift {x = x} σ u)

@0 types : ∀ {σ : α ⇒ β} {Γ Δ a b} → Equations σ Γ Δ →
  (d : Γ ⊢ a ≅ᵀ b) → TypesOK d → Δ ⊢ substType σ a ≅ᵀ substType σ b
@0 heads : ∀ {σ : α ⇒ β} {Γ Δ u v} → Equations σ Γ Δ →
  (d : Γ ⊢ u ≅ᵀᵐ v) → HeadsOK d → Δ ⊢ substTerm σ u ≅ᵀᵐ substTerm σ v
@0 terms : ∀ {σ : α ⇒ β} {Γ Δ u v a} → Equations σ Γ Δ →
  (d : Γ ⊢ u ≅ v ∶ a) → TermsOK d → Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a
@0 spines : ∀ {@0 r} {σ : α ⇒ β} {Γ Δ} {us vs : TermS α r} {tel} → Equations σ Γ Δ →
  (d : Γ ⊢ˢ us ⇔ vs ∶ tel) → SpinesOK d →
  Δ ⊢ˢ substTermS σ us ⇔ substTermS σ vs ∶ substTelescope σ tel

types e CTypeRefl _ = CTypeRefl
types e (CType p q) (h , k) = CType (sorts e p h) (heads e q k)
heads e CTRefl _ = CTRefl
heads e (CTRedL r p) (h , k) = CTRedL (reduce-image e r h) (heads e p k)
heads e (CTRedR r p) (h , k) = CTRedR (reduce-image e r h) (heads e p k)
heads e (CTSort p) h = CTSort (sorts e p h)
heads e CTLevel _ = CTLevel
heads e (CTPrimTy p q eq) _ = CTPrimTy p q eq
heads {σ = σ} {Γ} {Δ} {TPi _ x a _} {TPi _ _ _ b'} e (CTPi p q) (h , k) =
  CTPi (types e p h) (transport (λ ty → _ ⊢ _ ≅ᵀ ty)
    (renameTop-substitution {x = x} σ (singScope Γ) (singScope Δ) b')
    (types (lift {x = x} a e) q k))
heads {σ = σ} {Δ = Δ} e (CTData d {ps = ps} p i) (h , k) =
  CTData d (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instDataParTel σ (sigData sig d)) (spines e p h))
    (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instDataIxTel σ (sigData sig d) ps) (spines e i k))
heads {σ = σ} {Δ = Δ} e (CTRec r p) h =
  CTRec r (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instRecParTel σ (sigRecs sig r)) (spines e p h))
heads e (CTNeu _) refl = CTRefl

terms e CRefl _ = CRefl
terms {σ = σ} e (CPropIrrel {s = s} eq) _ = CPropIrrel (trans (substSort-preserves-prop σ s) eq)
terms {a = El _ _} e (CTyRed r p) (h , k) = CTyRed (reduce-image e r h) (terms e p k)
terms {σ = σ} {Δ = Δ} {u} {v} {El _ (TPi _ x a b)} e (CFunEta p) h =
  CFunEta (shift (eta-image {x = x} σ u) (eta-image {x = x} σ v)
    (terms (lift {x = x} a e) p h))
  where
  @0 shift : ∀ {l r l' r'} → l ≡ l' → r ≡ r' →
    (Δ , x ∶ substType σ a) ⊢ l ≅ r ∶ substType (liftBindSubst σ) b →
    (Δ , x ∶ substType σ a) ⊢ l' ≅ r' ∶ substType (liftBindSubst σ) b
  shift refl refl d = d
terms {σ = σ} {Δ = Δ} {u} {v} e (CRecEta rn rf {pars = ps} eta p) h =
  CRecEta rn rf eta
    (transport (λ t → Δ ⊢ˢ t ⇔ _ ∶ _) (subst-etaProjTermS σ rf (TProj {rn = rn} u))
      (transport (λ t → Δ ⊢ˢ _ ⇔ t ∶ _) (subst-etaProjTermS σ rf (TProj {rn = rn} v))
        (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instRecConArgTel σ (sigRecs sig rn) ps) (spines e p h))))
terms e (CRedL r p) (h , k) = CRedL (reduce-image e r h) (terms e p k)
terms e (CRedR r p) (h , k) = CRedR (reduce-image e r h) (terms e p k)
terms {σ = σ} {Δ = Δ} e (CDataCon {d = d} c {pars = ps} p) h =
  CDataCon c (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instConIndTel σ (sigCons sig d c) ps) (spines e p h))
terms {σ = σ} {Δ = Δ} e (CRecCon rn {pars = ps} p) h =
  CRecCon rn (transport (λ tel → Δ ⊢ˢ _ ⇔ _ ∶ tel) (subst-instRecConArgTel σ (sigRecs sig rn) ps) (spines e p h))
terms e (CTypeTerm p) h = CTypeTerm (heads e p h)
terms e (CLevel p q) (h , k) = CLevel (levels e p h) (levels e q k)
terms e (CLit l r pt a b) _ = CLit l r pt a b
terms e (CNeu _) refl = CRefl
spines e CSNil _ = CSNil
spines {σ = σ} {Γ} {Δ} {TSCons u us} {TSCons v vs} {ExtendTel _ x a tel} e (CSCons p ps) (h , k) =
  CSCons (terms e p h) (transport (λ t → Δ ⊢ˢ substTermS σ us ⇔ substTermS σ vs ∶ t)
    (substTel-substTop {x = x} σ (singScope Γ) (singScope Δ) u tel) (spines e ps k))

-- The same evidence gives the head invariant needed for inversion.
-- This works in open contexts, without any neutral preservation axiom.
private
  @0 forward : (h : TypeHead) → ReducesTo Γ u v → ReducesToHead Γ u h → ReducesToHead Γ v h
  forward HKSort r (s , p) rewrite ReducesTo-det r p = s , ReducesTo-refl-Sort
  forward HKLevel r p rewrite ReducesTo-det r p = ReducesTo-refl-Level
  forward (HKPrimTy pt) r p rewrite ReducesTo-det r p = ReducesTo-refl-PrimTy
  forward (HKPi q) r (⟨ x ⟩ (a , b , p)) rewrite ReducesTo-det r p = ⟨ x ⟩ (a , b , ReducesTo-refl-Pi)
  forward (HKData d) r (ps , is , p) rewrite ReducesTo-det r p = ps , is , ReducesTo-refl-Data
  forward (HKRec rn) r (ps , p) rewrite ReducesTo-det r p = ps , ReducesTo-refl-Rec

  @0 backward : (h : TypeHead) → ReducesTo Γ u v → ReducesToHead Γ v h → ReducesToHead Γ u h
  backward HKSort r (s , p) = s , transport (ReducesTo _ _) (ReducesTo-idem r p) r
  backward HKLevel r p = transport (ReducesTo _ _) (ReducesTo-idem r p) r
  backward (HKPrimTy pt) r p = transport (ReducesTo _ _) (ReducesTo-idem r p) r
  backward (HKPi q) r (⟨ x ⟩ (a , b , p)) = ⟨ x ⟩ (a , b , transport (ReducesTo _ _) (ReducesTo-idem r p) r)
  backward (HKData d) r (ps , is , p) = ps , is , transport (ReducesTo _ _) (ReducesTo-idem r p) r
  backward (HKRec rn) r (ps , p) = ps , transport (ReducesTo _ _) (ReducesTo-idem r p) r

  @0 both : (k : TypeHead) → ReducesToHead Γ u k → ReducesToHead Γ v k →
    (h : TypeHead) → ReducesToHead Γ u h → ReducesToHead Γ v h
  both k p q h r = transport (ReducesToHead _ _) (ReducesToHead-unique {H₁ = k} {H₂ = h} p r) q

@0 head-safe : (d : Γ ⊢ u ≅ᵀᵐ v) → HeadsOK d → ConvHeadSafe d
head-safe CTRefl _ _ p = p
head-safe (CTRedL r d) (_ , q) h p = head-safe d q h (forward h r p)
head-safe (CTRedR r d) (_ , q) h p = backward h r (head-safe d q h p)
head-safe (CTNeu _) refl _ p = p
head-safe (CTSort _) _ = both HKSort (_ , ReducesTo-refl-Sort) (_ , ReducesTo-refl-Sort)
head-safe CTLevel _ = both HKLevel ReducesTo-refl-Level ReducesTo-refl-Level
head-safe (CTPrimTy p q eq) _ with eqPrimType-sound {p1 = p} {p2 = q} eq
... | refl = both (HKPrimTy p) ReducesTo-refl-PrimTy ReducesTo-refl-PrimTy
head-safe (CTPi {q = q} _ _) _ = both (HKPi q)
  (⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi)) (⟨ _ ⟩ (_ , _ , ReducesTo-refl-Pi))
head-safe (CTData d _ _) _ = both (HKData d) (_ , _ , ReducesTo-refl-Data) (_ , _ , ReducesTo-refl-Data)
head-safe (CTRec rn _) _ = both (HKRec rn) (_ , ReducesTo-refl-Rec) (_ , ReducesTo-refl-Rec)
