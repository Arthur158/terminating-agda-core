{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerTransfer using (infer-worker)
open import Agda.Core.Metatheory.StablePrincipality using (Exact; Covered; unique)
open import Agda.Core.Metatheory.StableConversion using (Join; common)
open import Agda.Core.Metatheory.CheckerCompleteness using (synthesis)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (ReducesTo-refl-Pi; ReducesTo-refl-Rec; ReducesTo-refl-Data)

module Agda.Core.Metatheory.InferencePrincipality
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- These are properties of the actual returned derivation, independent
-- of the amount of fuel spent on formation and conversion.
@0 Principal : ∀ {Γ : Context α} {u a} → Γ ⊢ u ∶ a → Set
Principal d = Covered d × Exact d

private
  @0 expose : ∀ {Γ : Context α} {u a v} (d : Γ ⊢ u ∶ a)
    → Principal d → Join Γ (unType a) v → Covered d × Join Γ (unType (synthesis d)) v
  expose {Γ = Γ} {v = v} d (p , e) h = p , transport (λ a → Join Γ (unType a) v) (sym e) h

@0 worker : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (u : Term α) {r}
  → runTCM (inferTypeF {{fl = fl}} Γ u) ρ ≡ Right r → Principal (snd r)
worker None ρ Γ u ()
worker (More {{fl}}) ρ Γ (TVar x) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ TLevel eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ TLZero eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TPrimTy p) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TLit l) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (SInf n)) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (SPropInf n)) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (SSSetInf n)) eq with eq
... | refl = tt , refl
worker (More {{fl}}) (MkTCEnv (sing sig) _) Γ (TDef f) eq with eq
... | refl = tt , refl
worker (More {{fl}}) ρ Γ (TLam x u) ()
worker (More {{fl}}) ρ Γ (TDataCon c us) ()
worker (More {{fl}}) ρ Γ (TRecCon r us) ()
worker (More {{fl}}) ρ Γ (TLSuc u) eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with eq
...   | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (STyp u)) eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with eq
...   | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (SProp u)) eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with eq
...   | refl = tt , refl
worker (More {{fl}}) ρ Γ (TSort (SSSet u)) eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with eq
...   | refl = tt , refl
worker (More {{fl}}) ρ Γ (TLMax u v) eq with runTCM (checkTypeF {{fl = fl}} Γ u levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v levelType) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with eq
...     | refl = tt , refl
worker (More {{fl}}) ρ Γ (TAnn u a) eq with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ u a) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with eq
...     | refl = tt , refl
worker (More {{fl}}) ρ Γ (TPi q x (El s u) (El t v)) eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel s) levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) (annotationLevel t) levelType) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} Γ u (sortType s)) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTypeF {{fl = fl}} (Γ , x ∶ El s u) v (sortType t)) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with eq
...     | refl = tt , refl
worker (More {{fl}}) ρ@(MkTCEnv (sing sig) _) Γ (TData d ps ix) eq with runTCM (checkTermSF {{fl = fl}} Γ (instDataParTel (sigData sig d)) ps) ρ
... | Left _ = case eq of λ ()
... | Right _ with runTCM (checkTermSF {{fl = fl}} Γ (instDataIxTel (sigData sig d) ps) ix) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with eq
...     | refl = tt , refl
worker (More {{fl}}) ρ@(MkTCEnv (sing sig) _) Γ (TRec r ps) eq with runTCM (checkTermSF {{fl = fl}} Γ (instRecParTel (sigRecs sig r)) ps) ρ
... | Left _ = case eq of λ ()
... | Right _ with eq
...   | refl = tt , refl
worker (More {{fl}}) ρ Γ (TApp u v) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in iu
... | Left _ = case eq of λ ()
... | Right (El s t , d) with runTCM (reduceToPi Γ t "couldn't reduce term to a pi type") ρ
...   | Left _ = case eq of λ ()
...   | Right (q , (⟨ x ⟩ ((a , b) ⟨ red ⟩))) with runTCM (checkTypeF {{fl = fl}} Γ (TPi q x a b) (sortType s)) ρ
...     | Left _ = case eq of λ ()
...     | Right _ with runTCM (checkTypeF {{fl = fl}} Γ v a) ρ
...       | Left _ = case eq of λ ()
...       | Right _ with eq
...         | refl = expose d (worker fl ρ Γ u iu) (common red ReducesTo-refl-Pi tt) , refl
worker (More {{fl}}) ρ Γ (TLet x u v) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in iu
... | Left _ = case eq of λ ()
... | Right (a , d) with runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ
...   | Left _ = case eq of λ ()
...   | Right _ with runTCM (inferTypeF {{fl = fl}} (CtxLet Γ x u a) v) ρ in iv
...     | Left _ = case eq of λ ()
...     | Right (b , e) with runTCM (checkTypeF {{fl = fl}} (CtxLet Γ x u a) (unType b) (sortType (typeSort b))) ρ
...       | Left _ = case eq of λ ()
...       | Right _ with eq
...         | refl = (worker fl ρ Γ u iu , worker fl ρ (CtxLet Γ x u a) v iv) , refl
worker (More {{fl}}) ρ@(MkTCEnv (sing sig) _) Γ (TProj {rn = r} u f) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in iu
... | Left _ = case eq of λ ()
... | Right (El s t , d) with runTCM (reduceToRec Γ t "cannot type check a projection that is not of a record type") ρ
...   | Left _ = case eq of λ ()
...   | Right (r′ , ps ⟨ red ⟩) with decIn (proj₂ r) (proj₂ r′)
...     | False ⟨ _ ⟩ = case eq of λ ()
...     | True ⟨ refl ⟩ with runTCM (checkTypeF {{fl = fl}} Γ (TRec r ps) (sortType s)) ρ
...       | Left _ = case eq of λ ()
...       | Right _ with ((propProjOk s (typeSort (projectionType Γ
  (etaProjTermS (singTel (instRecConArgTel (sigRecs sig r) ps)) (TProj {rn = r} u)) (sigRecs sig r) ps f))) == True) | isEquality (propProjOk s (typeSort (projectionType Γ
  (etaProjTermS (singTel (instRecConArgTel (sigRecs sig r) ps)) (TProj {rn = r} u)) (sigRecs sig r) ps f))) True
...         | False | _ = case eq of λ ()
...         | True | _ with eq
...           | refl = expose d (worker fl ρ Γ u iu) (common red ReducesTo-refl-Rec tt) , refl
worker (More {{fl}}) ρ@(MkTCEnv (sing sig) _) Γ (TCase {x = x} n i@(sing _) u bs rt) eq
  with runTCM (inferTypeF {{fl = fl}} Γ u) ρ in iu
... | Left _ = case eq of λ ()
... | Right (El s t , d) with runTCM (reduceToData Γ t "can't typecheck a case scrutinee with a type that isn't a datatype") ρ
...   | Left _ = case eq of λ ()
...   | Right (n′ , (ps , ix) ⟨ red ⟩) with runTCM (convNamesIn n n′) ρ
...     | Left _ = case eq of λ ()
...     | Right (Erased refl) with ((propElimOk (instDataSort (sigData sig n) ps) (typeSort rt) bs) == True) | isEquality (propElimOk (instDataSort (sigData sig n) ps) (typeSort rt) bs) True
...       | False | _ = case eq of λ ()
...       | True | _ with runTCM (checkTypeF {{fl = fl}} Γ (TData n ps ix) (sortType (instDataSort (sigData sig n) ps))) ρ
...         | Left _ = case eq of λ ()
...         | Right _ with runTCM (convSorts Γ s (instDataSort (sigData sig n) ps)) ρ
...           | Left _ = case eq of λ ()
...           | Right _ with runTCM (checkTypeF {{fl = fl}} (caseMotiveCtx Γ n (sigData sig n) i ps x) (unType rt) (sortType (typeSort rt))) ρ
...             | Left _ = case eq of λ ()
...             | Right _ with runTCM (checkBranchesF {{fl = fl}} Γ (singBranches bs) bs (sigData sig n) ps ix u rt) ρ
...               | Left _ = case eq of λ ()
...               | Right _ with eq
...                 | refl = expose d (worker fl ρ Γ u iu) (common red ReducesTo-refl-Data tt) , refl

@0 compare-results : ∀ {Γ : Context α} {u a b} (d : Γ ⊢ u ∶ a) (e : Γ ⊢ u ∶ b)
  → Principal d → Principal e → a ≡ b
compare-results d e (p , x) (q , y) = trans (sym x) (trans (unique d e p q) y)

@0 principal : ∀ (ρ : TCEnv) (Γ : Context α) (u : Term α) {r}
  → runTCM (inferType Γ u) ρ ≡ Right r → Principal (snd r)
principal ρ Γ u h = worker (tcFuel ρ) ρ Γ u (infer-worker {Γ = Γ} {u} ρ h)

-- Neither a reference typing derivation nor a completeness hypothesis
-- is needed. The two budgets can be unrelated.
@0 agreement : ∀ (ρ τ : TCEnv) (Γ : Context α) (u : Term α) {r s}
  → runTCM (inferType Γ u) ρ ≡ Right r
  → runTCM (inferType Γ u) τ ≡ Right s
  → fst r ≡ fst s
agreement ρ τ Γ u {r} {s} i j =
  compare-results (snd r) (snd s) (principal ρ Γ u i) (principal τ Γ u j)

-- The same argument compares the output to a covered declarative
-- derivation, whose final conversions need not be produced by the checker.
@0 before-casts : ∀ (ρ : TCEnv) (Γ : Context α) (u : Term α) {r a} (d : Γ ⊢ u ∶ a)
  → runTCM (inferType Γ u) ρ ≡ Right r → Covered d → fst r ≡ synthesis d
before-casts ρ Γ u {r} d i p =
  let h , e = principal ρ Γ u i in trans (sym e) (unique (snd r) d h p)
