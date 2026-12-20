{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.TCM.Instances
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
import Agda.Core.Rules.Intrinsic as I
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
open import Agda.Core.TCM.TCM using (runTCM; TCEnv)
open import Agda.Core.Metatheory.Regularity using (check-valid; infer-valid)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-Pi; ReducesTo-Data; ReducesTo-Rec)
open import Agda.Core.Metatheory.StableConversion
open import Agda.Core.Metatheory.CoreSubjectReduction using (CastStable)
open import Agda.Core.Metatheory.CheckerCompleteness using (synthesis)

module Agda.Core.Metatheory.StablePrincipality
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

-- Only the major premise of an elimination needs a stable path to its head.
@0 Exposed : Γ ⊢ u ∶ a → Set
Exposed {Γ = Γ} {a = a} d = Join Γ (unType (synthesis d)) (unType a)

@0 Exact : Γ ⊢ u ∶ a → Set
Exact {a = a} d = synthesis d ≡ a

@0 Covered : Γ ⊢ u ∶ a → Set
Covered (TyConv t _) = Covered t
Covered (TyApp f _) = Covered f × Exposed f
Covered (TyCase _ _ _ t) = Covered t × Exposed t
Covered (TyProj _ _ t) = Covered t × Exposed t
Covered (TyLet d e) = (Covered d × Exact d) × (Covered e × Exact e)
Covered (TyLam _) = ⊥
Covered (TyDataCon {d = d} _) = dataParScope d ≡ mempty
Covered (TyRecCon {rn = rn} _) = recParScope rn ≡ mempty
Covered _ = ⊤

private
  @0 bridge : (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b)
    → synthesis d ≡ synthesis e → Exposed d → Exposed e → Join Γ (unType a) (unType b)
  bridge {Γ = Γ} d e eq p q =
    chain (reverse-join p) (transport (λ v → Join Γ v _) (sym (cong unType eq)) q)

  @0 rigid : (∀ {w} → ReducesTo Γ u w → w ≡ u) → (∀ {w} → ReducesTo Γ v w → w ≡ v)
    → Join Γ u v → u ≡ v
  rigid _ _ same = refl
  rigid l r (common p q _) = trans (sym (l p)) (r q)

  opaque
    unfolding RScope ScopeThings
    @0 empty-args : ∀ {r} → r ≡ mempty → (us vs : TermS α r) → us ≡ vs
    empty-args refl TSNil TSNil = refl

@0 unique : (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b)
  → Covered d → Covered e → synthesis d ≡ synthesis e
unique (TyConv d _) e p q = unique d e p q
unique d (TyConv e _) p q = unique d e p q
unique TyTVar TyTVar _ _ = refl
unique TyDef TyDef _ _ = refl
unique (TyData _ _) (TyData _ _) _ _ = refl
unique (TyRec _) (TyRec _) _ _ = refl
unique (TyPi _ _ _ _) (TyPi _ _ _ _) _ _ = refl
unique TyLevel TyLevel _ _ = refl
unique TyLZero TyLZero _ _ = refl
unique (TyLSuc _) (TyLSuc _) _ _ = refl
unique (TyLMax _ _) (TyLMax _ _) _ _ = refl
unique (TyPrimTy _) (TyPrimTy _) _ _ = refl
unique (TyLit _) (TyLit _) _ _ = refl
unique (TyType _) (TyType _) _ _ = refl
unique (TyProp _) (TyProp _) _ _ = refl
unique (TySSet _) (TySSet _) _ _ = refl
unique TyInf TyInf _ _ = refl
unique TyPropInf TyPropInf _ _ = refl
unique TySSetInf TySSetInf _ _ = refl
unique (TyAnn _ _ _) (TyAnn _ _ _) _ _ = refl
unique (TyLam _) _ ()
unique (TyDataCon {pars = ps} _) (TyDataCon {pars = qs} _) p _ with empty-args p ps qs
... | refl = refl
unique (TyRecCon {pars = ps} _) (TyRecCon {pars = qs} _) p _ with empty-args p ps qs
... | refl = refl
unique (TyApp f _) (TyApp g _) (p , x) (q , y)
  with rigid ReducesTo-Pi ReducesTo-Pi (bridge f g (unique f g p q) x y)
... | refl = refl
unique (TyProj (sing _) _ f) (TyProj (sing _) _ g) (p , x) (q , y)
  with rigid ReducesTo-Rec ReducesTo-Rec (bridge f g (unique f g p q) x y)
... | refl = refl
unique (TyCase _ _ _ f) (TyCase _ _ _ g) (p , x) (q , y)
  with rigid ReducesTo-Data ReducesTo-Data (bridge f g (unique f g p q) x y)
... | refl = refl
unique (TyLet d e) (TyLet f g) ((p , x) , q , y) ((r , z) , s , w)
  with trans (sym x) (trans (unique d f p r) z)
... | refl with trans (sym y) (trans (unique e g q s) w)
...   | refl = refl

-- Even outside Covered, stripping conversions preserves an intrinsic
-- certificate. Each conversion node already paid for its child's tree.
@0 strip : (d : Γ ⊢ u ∶ a) → I.Certified d → Γ I.⊢ⁱ u ∶ synthesis d
strip (TyConv d _) (suc n , _ , child) = strip d (n , child)
strip d@TyTVar c = d , c
strip d@TyDef c = d , c
strip d@(TyData _ _) c = d , c
strip d@(TyRec _) c = d , c
strip d@(TyPi _ _ _ _) c = d , c
strip d@TyLevel c = d , c
strip d@TyLZero c = d , c
strip d@(TyLSuc _) c = d , c
strip d@(TyLMax _ _) c = d , c
strip d@(TyPrimTy _) c = d , c
strip d@(TyLit _) c = d , c
strip d@(TyType _) c = d , c
strip d@(TyProp _) c = d , c
strip d@(TySSet _) c = d , c
strip d@TyInf c = d , c
strip d@TyPropInf c = d , c
strip d@TySSetInf c = d , c
strip d@(TyAnn _ _ _) c = d , c
strip d@(TyLam _) c = d , c
strip d@(TyDataCon _) c = d , c
strip d@(TyRecCon _) c = d , c
strip d@(TyApp _ _) c = d , c
strip d@(TyProj _ _ _) c = d , c
strip d@(TyCase _ _ _ _) c = d , c
strip d@(TyLet _ _) c = d , c

@0 formation : (d : Γ ⊢ u ∶ a) → I.Certified d → WfType Γ (synthesis d)
formation d c = I.validity (strip d c)

-- A join only compares underlying terms. Sort agreement is separate.
@0 Anchored : Γ ⊢ u ∶ a → Set
Anchored {a = a} d = Covered d × ((typeSort (synthesis d) ≡ typeSort a) × Exposed d)

private
  @0 assemble : WfType Γ a → WfType Γ b → typeSort a ≡ typeSort b
    → Join Γ (unType a) (unType b) → TypeEq Γ a b
  assemble {a = El _ _} {b = El _ _} p q refl j = typed p q j

@0 agree : (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b)
  → Anchored d → Anchored e → WfType Γ a → WfType Γ b → TypeEq Γ a b
agree d e (p , x , j) (q , y , k) l r =
  let eq = unique d e p q
  in assemble l r (trans (sym x) (trans (cong typeSort eq) y)) (bridge d e eq j k)

@0 agree-stable : (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b)
  → Anchored d → Anchored e → I.Certified d → I.Certified e → CastStable Γ a b
agree-stable d e p q l r = stable (agree d e p q (I.validity (d , l)) (I.validity (e , r)))

-- The two public runs may have different fuel and environments.
@0 infer-check-agree : ∀ {i j : TCEnv} {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  → runTCM (inferType Γ u) i ≡ Right (a , d)
  → runTCM (checkType Γ u b) j ≡ Right e
  → Anchored d → Anchored e → TypeEq Γ a b
infer-check-agree {i = i} {j} {d} {e} l r p q =
  agree d e p q (infer-valid {env = i} {d = d} l) (check-valid {env = j} {d = e} r)
