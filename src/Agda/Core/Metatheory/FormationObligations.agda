{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl; CType; CSortRefl; CTRefl)
open import Agda.Core.Metatheory.DependentTransport using (same-type)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkTermS; checkType; inferType)
import Agda.Core.Metatheory.IntrinsicChecker as I
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; formed; zero-level)
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerCoverage using (primitive-type)
open import Agda.Core.Metatheory.IntroductionCoverage using (pi-formation)
open import Agda.Core.Metatheory.RecursiveValidity

import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.ResultFormation as R

module Agda.Core.Metatheory.FormationObligations
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- A rule may use facts reconstructed at the immediate premises.
-- The reverse direction prevents it from imposing extra restrictions.
record Rule (d : Γ ⊢ u ∶ a) : Set₁ where
  constructor rule
  field
    Need : Set
    @0 read : Local d → Need
    @0 rebuild : Need → Premises Local d → Local d

module Using (@0 plan : ∀ {@0 α} {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) → Rule d) where
  @0 Required : Property
  Required d = Rule.Need (plan d)

  @0 reduce : (d : Γ ⊢ u ∶ a) → Certified d → Every Required d
  reduce d (n , h) = Traverse.read-term Required
    (λ t c → Rule.read (plan t) (local t c)) d n h

  @0 restore : (d : Γ ⊢ u ∶ a) → Every Required d → Every Local d
  restore = Fold.fold-term Required Local (λ t p → Rule.rebuild (plan t) (fst p))

  @0 certify : (d : Γ ⊢ u ∶ a) → Every Required d → Certified d
  certify d h = build-term d (restore d h)

-- Any intrinsically formed type also certifies its own sort annotation.
@0 sort-kind : Formed Γ a → Kind Γ (typeSort a)
sort-kind {a = El s t} w = kind-of {s = s} (formed (fst (snd w) , formation {a = El s t} w))

@0 annotation : (s : Sort α) → Kind Γ s → Γ ⊢ⁱ annotationLevel s ∶ levelType
annotation (STyp _) (n , t , h) = t , n , h
annotation (SProp _) (n , t , h) = t , n , h
annotation (SSSet _) (n , t , h) = t , n , h
annotation (SInf _) _ = zero-level
annotation (SPropInf _) _ = zero-level
annotation (SSSetInf _) _ = zero-level

@0 form-pi : ∀ {@0 x} (q : Qty) {b : Type α} {c : Type (α ▸ x)} →
  Formed Γ b → Formed (Γ , x ∶ b) c → Kind Γ (piSort (typeSort b) (typeSort c)) →
  Formed Γ (El (piSort (typeSort b) (typeSort c)) (TPi q x b c))
form-pi {x = x} q {b} {c} dom cod = pi-formation {x = x} q {b} {c}
  (annotation (typeSort b) (sort-kind {a = b} dom))
  (annotation (typeSort c) (sort-kind {a = c} cod))
  (fst (snd dom)) (formation {a = b} dom)
  (fst (snd cod)) (formation {a = c} cod)

-- Search is only one possible source of evidence for the rule.
record Method (d : Γ ⊢ u ∶ a) : Set₁ where
  constructor method
  field
    obligation : Rule d
    @0 solve : Nat → TCM (Rule.Need obligation)

private
  @0 both : ∀ {A B : Set} → TCM A → TCM B → TCM (A × B)
  both p q = do
    x ← p
    y ← q
    return (x , y)

  @0 sort-search : Nat → (Γ : Context α) → (s : Sort α) → TCM (Kind Γ s)
  sort-search n Γ s = do
    h ← I.levels n Γ s
    return (n , h)

  @0 automatic : (d : Γ ⊢ u ∶ a) → (Premises Local d → Local d) → Method d
  automatic d f = method (rule ⊤ (λ _ → tt) (λ _ → f)) (λ _ → return tt)

  -- Inspect the result independently of the typing rule. Retain all
  -- hidden premises even when the result type is known by construction.
  @0 fallback : (a : Type α) (d : Γ ⊢ u ∶ a) → (Nat → TCM (Hidden d)) → Method d
  fallback (El (STyp TLZero) TLevel) d get =
    method (rule (Hidden d) snd (λ h _ → level-type , h)) get
  fallback (El (STyp TLZero) (TPrimTy pt)) d get =
    method (rule (Hidden d) snd (λ h _ → primitive-type pt , h)) get
  fallback {Γ = Γ} a d get = method (rule (Local d) (λ h → h) (λ h _ → h))
    (λ n → both (I.formed n Γ a) (get n))

  @0 universe-rule : (s : Sort α) (d : Γ ⊢ u ∶ sortType s) → Hidden d → Method d
  universe-rule {Γ = Γ} s d h = method
    (rule (Kind Γ s) (λ p → kind-of {s = s} (fst p)) (λ k _ → sort-formed {s = s} k , h))
    (λ n → sort-search n Γ s)

  @0 upper : ∀ {l} (t : Γ ⊢ l ∶ levelType) → Every Local t →
    Formed Γ (sortType (STyp (TLSuc l)))
  upper {l = l} t p with build-term t p
  ... | n , h = sort-formed {s = STyp (TLSuc l)} (next-kind {s = STyp l} (n , t , h))

  -- Share substitution across the two rules. An unrecognized open
  -- family still gets the original search on the instantiated type.
  @0 specialize : ∀ {x v a Ξ} (c : Type (α ▸ x)) → A.Site Γ x a v Ξ →
    (d : Γ ⊢ u ∶ substTop {t = Type} {x = x} (singScope Γ) v c) →
    Hidden d → (Premises Local d → Γ ⊢ⁱ v ∶ a) → Method d
  specialize c site d h arg with R.recognize site c
  ... | Just make = automatic d (λ p → make (arg p) , h)
  ... | Nothing = fallback _ d (λ _ → return h)

@0 choose : (d : Γ ⊢ u ∶ a) → Method d
choose {Γ = Γ} d@(TyLam {x = x} {a = b} {b = c} {q = q} t) =
  method (rule (Formed Γ b × Kind Γ (piSort (typeSort b) (typeSort c)))
    (λ where (w , dom) → dom , sort-kind {a = El _ (TPi q x b c)} w)
    (λ where (dom , k) p → form-pi {x = x} q {b} {c} dom (fst (fst p)) k , dom))
    (λ n → both (I.formed n Γ b) (sort-search n Γ (piSort (typeSort b) (typeSort c))))
choose d@(TyAnn _ _ _) = automatic d (λ p → fst (fst (snd (snd p))) , tt)
choose d@(TyType l) = automatic d (λ p → upper l p , tt)
choose d@(TyProp l) = automatic d (λ p → upper l p , tt)
choose d@(TySSet {l} t) = automatic d λ p →
  let n , h = build-term t p
  in sort-formed {s = SSSet (TLSuc l)} (next-kind {s = SSSet l} (n , t , h)) , tt
choose d@(TyInf {n}) = automatic d (λ _ → sort-formed {s = SInf (1 + n)} (0 , tt) , tt)
choose d@(TyPropInf {n}) = automatic d (λ _ → sort-formed {s = SInf (1 + n)} (0 , tt) , tt)
choose d@(TySSetInf {n}) = automatic d (λ _ → sort-formed {s = SSSetInf (1 + n)} (0 , tt) , tt)
choose d@TyLevel = automatic d (λ _ → sort-formed {s = levelSort} level-kind , tt)
choose d@(TyPrimTy _) = automatic d (λ _ → sort-formed {s = levelSort} level-kind , tt)
choose d@(TyPi _ _ _ _) = universe-rule _ d tt
choose d@(TyData _ _) = universe-rule _ d tt
choose d@(TyRec _) = universe-rule _ d tt
choose {Γ = Γ} {a = a} d@(TyDataCon {d = dt} {pars = ps} _) = fallback a d λ n → do
  p ← checkTermS Γ (instDataParTel (sigData sig dt)) ps
  h ← I.fields n p
  return (p , n , h)
choose {Γ = Γ} {a = a} d@(TyRecCon {rn = r} {pars = ps} _) = fallback a d λ n → do
  p ← checkTermS Γ (instRecParTel (sigRecs sig r)) ps
  h ← I.fields n p
  return (p , n , h)
choose {a = a} d@TyTVar = fallback a d (λ _ → return tt)
choose {a = a} d@TyDef = fallback a d (λ _ → return tt)
choose {u = TLet x v _} d@(TyLet {a = a} {b = c} t _) =
  specialize {x = x} {v} {a} c A.binding d tt (λ p → t , build-term t (fst p))
choose {u = TApp _ v} d@(TyApp {x = x} {c = c} {b = a} _ t) =
  specialize {x = x} {v} {a} c A.argument d tt (λ p → t , build-term t (snd p))
choose d@(TyConv _ CTypeRefl) = automatic d (λ p → fst (fst p) , tt)
choose d@(TyConv _ (CType CSortRefl CTRefl)) = automatic d (λ p → fst (fst p) , tt)
-- A checker-generated conversion may record reduction even when both
-- types coincide. Only a proof of equality permits this shortcut.
choose {a = a} d@(TyConv {a = b} _ _) with same-type b a
... | Just (Erased refl) = automatic d (λ p → fst (fst p) , tt)
... | Nothing = fallback a d (λ _ → return tt)
choose {a = a} d@(TyCase _ _ _ _) = fallback a d (λ _ → return tt)
choose {a = a} d@(TyProj _ _ _) = fallback a d (λ _ → return tt)
choose {a = a} d@TyLZero = fallback a d (λ _ → return tt)
choose {a = a} d@(TyLSuc _) = fallback a d (λ _ → return tt)
choose {a = a} d@(TyLMax _ _) = fallback a d (λ _ → return tt)
choose {a = a} d@(TyLit _) = fallback a d (λ _ → return tt)

@0 plan : (d : Γ ⊢ u ∶ a) → Rule d
plan d = Method.obligation (choose d)

open module @0 Default = Using plan public

-- Sequence one local search per explicit node. No recursive call on
-- the original derivation consumes the local formation budget.
module Gather (@0 P : Property)
  (@0 solve : ∀ {@0 α} {Γ : Context α} {u a} (d : Γ ⊢ u ∶ a) → TCM (P d)) where
  private open module @0 G = Globals globals
  @0 visit-term : (t : Γ ⊢ u ∶ a) → TCM (Every P t)
  @0 visit-kids : (t : Γ ⊢ u ∶ a) → TCM (Premises P t)
  @0 visit-args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} → (t : Γ ⊢ˢ us ∶ tel) → TCM (OnFields P t)
  @0 visit-cases : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {bs : Branches α d cs} → (t : TyBranches Γ dt ps ixs u rt bs) → TCM (OnBranches P t)
  @0 visit-arm : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {@0 x : Name}
    {Γ : Context α} {dt : Datatype d} {ps ixs u} {rt : Type (α ◂▸ dataIxScope d ▸ x)}
    {b : Branch α c} → (t : TyBranch Γ dt ps ixs u rt b) → TCM (OnBranch P t)

  visit-term d = both (solve d) (visit-kids d)
  visit-kids TyTVar = return tt
  visit-kids TyDef = return tt
  visit-kids (TyData p i) = both (visit-args p) (visit-args i)
  visit-kids (TyRec p) = visit-args p
  visit-kids (TyDataCon args) = visit-args args
  visit-kids (TyRecCon args) = visit-args args
  visit-kids (TyLam t) = visit-term t
  visit-kids (TyApp f v) = both (visit-term f) (visit-term v)
  visit-kids (TyCase _ m bs v) = both (visit-term m) (both (visit-cases bs) (visit-term v))
  visit-kids (TyProj _ _ t) = visit-term t
  visit-kids (TyPi l k t v) = both (visit-term l) (both (visit-term k) (both (visit-term t) (visit-term v)))
  visit-kids (TyType l) = visit-term l
  visit-kids (TyProp l) = visit-term l
  visit-kids (TySSet l) = visit-term l
  visit-kids TyInf = return tt
  visit-kids TyPropInf = return tt
  visit-kids TySSetInf = return tt
  visit-kids TyLevel = return tt
  visit-kids TyLZero = return tt
  visit-kids (TyLSuc l) = visit-term l
  visit-kids (TyLMax l k) = both (visit-term l) (visit-term k)
  visit-kids (TyPrimTy _) = return tt
  visit-kids (TyLit _) = return tt
  visit-kids (TyLet t v) = both (visit-term t) (visit-term v)
  visit-kids (TyAnn l w t) = both (visit-term l) (both (visit-term w) (visit-term t))
  visit-kids (TyConv t _) = visit-term t
  visit-args TyNil = return tt
  visit-args (TyCons t ts) = both (visit-term t) (visit-args ts)
  visit-cases TyBsNil = return tt
  visit-cases (TyBsCons b bs) = both (visit-arm b) (visit-cases bs)
  visit-arm (TyBBranch _ _ t) = visit-term t
  visit-arm (TyBBranchUnify _ _ _ t) = visit-term t
  visit-arm (TyBBranchRed _ _ _ t) = visit-term t
  visit-arm (TyBAbsurd _ _) = return tt
  visit-arm (TyBAbsurdRed _ _ _ _) = return tt

@0 search : Nat → (d : Γ ⊢ u ∶ a) → TCM (Every Required d)
search n = Gather.visit-term Required (λ d → Method.solve (choose d) n)

@0 validate : Nat → (d : Γ ⊢ u ∶ a) → TCM (Certified d)
validate n d = do
  h ← search n d
  return (certify d h)

-- Preserve the worker result itself, including all inserted casts.
@0 Verified : ∀ {A : Set} → TCEnv → TCM A → (A → Set) → Set
Verified ρ worker P = Σ[ r ∈ _ ] ((runTCM worker ρ ≡ Right r) × P r)

@0 verify : ∀ {A : Set} (ρ : TCEnv) (worker : TCM A) (P : A → Set) →
  (∀ r → TCM (P r)) → Either TCError (Verified ρ worker P)
verify ρ worker P solve with runTCM worker ρ
... | Left err = Left err
... | Right r with runTCM (solve r) ρ
...   | Left err = Left err
...   | Right h = Right (r , refl , h)

@0 check : (ρ : TCEnv) → Nat → (Γ : Context α) (u : Term α) (a : Type α) →
  Either TCError (Verified ρ (checkType Γ u a) Certified)
check ρ n Γ u a = verify ρ (checkType Γ u a) Certified (validate n)

@0 infer : (ρ : TCEnv) → Nat → (Γ : Context α) (u : Term α) →
  Either TCError (Verified ρ (inferType Γ u) (λ r → Certified (snd r)))
infer ρ n Γ u = verify ρ (inferType Γ u) (λ r → Certified (snd r)) (λ r → validate n (snd r))

-- An extra reflexive cast does not change the local search budget,
-- regardless of the term, the context or the type of the premise.
@0 search-refl : (ρ : TCEnv) (n : Nat) (d : Γ ⊢ u ∶ a) (h : Every Required d) →
  runTCM (search n d) ρ ≡ Right h →
  runTCM (search n (TyConv d CTypeRefl)) ρ ≡ Right (tt , h)
search-refl ρ n d h hit rewrite hit = refl
