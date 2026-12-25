{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.DependentFragment as DF
import Agda.Core.Metatheory.DependentCompleteness as DC
import Agda.Core.Metatheory.LevelComparison as LC

-- | Part II: Specification boundary between declarative typing and the
-- executable bidirectional checker.
--
-- Proves universally (for all signatures, contexts, environments, and fuel
-- budgets) that:
--   1. Check-only introduction forms (TLam, TDataCon, TRecCon) are never
--      inferred by inferTypeF or inferType.
--   2. Unannotated beta-redexes (TApp (TLam ...) v) and let-bound lambdas
--      (TLet x (TLam ...) v) are rejected by BOTH inferTypeF and checkTypeF
--      at every fuel budget, even when declaratively well-typed.
--   3. Consequently, unrestricted declarative-to-algorithmic inference
--      completeness AND unrestricted declarative-to-algorithmic checking
--      completeness are both FALSE for the production checker.
--   4. In contrast, the same lambda checks against an expected Pi type,
--      and wrapping the lambda in TAnn recovers inference, application,
--      and let-binding checking.
module Agda.Core.Metatheory.CheckerSpecificationBoundary
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name

-- | A computation result is an error (never Right).
IsLeft : ∀ {A B : Set} → Either A B → Set
IsLeft (Left _)  = ⊤
IsLeft (Right _) = ⊥

IsRight : ∀ {A B : Set} → Either A B → Set
IsRight (Left _)  = ⊥
IsRight (Right _) = ⊤

isLeft-not-right : ∀ {A B : Set} {e : Either A B} → IsLeft e → IsRight e → ⊥
isLeft-not-right {e = Left _}  _ ()
isLeft-not-right {e = Right _} () _

-- Helper: bind over a Left stays Left.
either-bind-left : ∀ {A B C : Set} {e : Either A B} {f : B → Either A C} →
  IsLeft e → IsLeft (e >>= f)
either-bind-left {e = Left _}  _  = tt
either-bind-left {e = Right _} ()

either-fmap-left : ∀ {A B C : Set} {e : Either A B} {f : B → C} →
  IsLeft e → IsLeft (f <$> e)
either-fmap-left {e = Left _}  _  = tt
either-fmap-left {e = Right _} ()

-- =========================================================================
-- 1. Universal-fuel inference failures for check-only introduction forms
-- =========================================================================

inferTypeF-lam-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (x : Name) (u : Term (α ▸ x)) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TLam x u)) ρ)
inferTypeF-lam-fails None      _ _ _ _ = tt
inferTypeF-lam-fails (More {{_}}) _ _ _ _ = tt

inferTypeF-datacon-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  {d : NameData} (c : NameDataCon d) (args : TermS α (dataFieldScope c)) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TDataCon c args)) ρ)
inferTypeF-datacon-fails None      _ _ _ _ = tt
inferTypeF-datacon-fails (More {{_}}) _ _ _ _ = tt

inferTypeF-reccon-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (r : NameRec) (args : TermS α (recFieldScope r)) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TRecCon r args)) ρ)
inferTypeF-reccon-fails None      _ _ _ _ = tt
inferTypeF-reccon-fails (More {{_}}) _ _ _ _ = tt

-- Public inferType also always fails on these forms.
inferType-lam-fails : ∀ (ρ : TCEnv) (Γ : Context α) (x : Name) (u : Term (α ▸ x)) →
  IsLeft (runTCM (inferType Γ (TLam x u)) ρ)
inferType-lam-fails (MkTCEnv rs fl) Γ x u =
  either-bind-left (either-bind-left (inferTypeF-lam-fails fl (MkTCEnv rs fl) Γ x u))

inferType-datacon-fails : ∀ (ρ : TCEnv) (Γ : Context α)
  {d : NameData} (c : NameDataCon d) (args : TermS α (dataFieldScope c)) →
  IsLeft (runTCM (inferType Γ (TDataCon c args)) ρ)
inferType-datacon-fails (MkTCEnv rs fl) Γ c args =
  either-bind-left (either-bind-left (inferTypeF-datacon-fails fl (MkTCEnv rs fl) Γ c args))

inferType-reccon-fails : ∀ (ρ : TCEnv) (Γ : Context α)
  (r : NameRec) (args : TermS α (recFieldScope r)) →
  IsLeft (runTCM (inferType Γ (TRecCon r args)) ρ)
inferType-reccon-fails (MkTCEnv rs fl) Γ r args =
  either-bind-left (either-bind-left (inferTypeF-reccon-fails fl (MkTCEnv rs fl) Γ r args))

-- =========================================================================
-- 2. Universal-fuel failures for unannotated beta-redexes and let-lambdas
-- =========================================================================

-- Even in checking mode, TApp dispatches to inferAppF, which calls inferTypeF
-- on the function head. Hence TApp (TLam x u) v fails at EVERY fuel budget.
inferTypeF-app-lam-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (x : Name) (u : Term (α ▸ x)) (v : Term α) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TApp (TLam x u) v)) ρ)
inferTypeF-app-lam-fails None         _ _ _ _ _ = tt
inferTypeF-app-lam-fails (More {{fl}}) ρ Γ x u v =
  either-bind-left (inferTypeF-lam-fails fl ρ Γ x u)

checkTypeF-app-lam-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (x : Name) (u : Term (α ▸ x)) (v : Term α) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TApp (TLam x u) v) ty) ρ)
checkTypeF-app-lam-fails None         _ _ _ _ _ _ = tt
checkTypeF-app-lam-fails (More {{fl}}) ρ Γ x u v ty =
  either-bind-left (either-bind-left (inferTypeF-lam-fails fl ρ Γ x u))

checkType-app-lam-fails : ∀ (ρ : TCEnv) (Γ : Context α)
  (x : Name) (u : Term (α ▸ x)) (v : Term α) (ty : Type α) →
  IsLeft (runTCM (checkType Γ (TApp (TLam x u) v) ty) ρ)
checkType-app-lam-fails (MkTCEnv rs fl) Γ x u v ty with runTCM (checkFormationF {{fl = fl}} Γ ty) (MkTCEnv rs fl)
... | Left _  = tt
... | Right _ = either-fmap-left (either-bind-left (checkTypeF-app-lam-fails fl (MkTCEnv rs fl) Γ x u v ty))

-- Similarly, both inferLetF and checkLetF call inferTypeF on the let-bound term.
inferTypeF-let-lam-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (x y : Name) (u : Term (α ▸ y)) (v : Term (α ▸ x)) →
  IsLeft (runTCM (inferTypeF {{fl = fl}} Γ (TLet x (TLam y u) v)) ρ)
inferTypeF-let-lam-fails None         _ _ _ _ _ _ = tt
inferTypeF-let-lam-fails (More {{fl}}) ρ Γ x y u v =
  either-bind-left (inferTypeF-lam-fails fl ρ Γ y u)

checkTypeF-let-lam-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (x y : Name) (u : Term (α ▸ y)) (v : Term (α ▸ x)) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TLet x (TLam y u) v) ty) ρ)
checkTypeF-let-lam-fails None         _ _ _ _ _ _ _ = tt
checkTypeF-let-lam-fails (More {{fl}}) ρ Γ x y u v ty =
  either-bind-left (inferTypeF-lam-fails fl ρ Γ y u)

checkType-let-lam-fails : ∀ (ρ : TCEnv) (Γ : Context α)
  (x y : Name) (u : Term (α ▸ y)) (v : Term (α ▸ x)) (ty : Type α) →
  IsLeft (runTCM (checkType Γ (TLet x (TLam y u) v) ty) ρ)
checkType-let-lam-fails (MkTCEnv rs fl) Γ x y u v ty with runTCM (checkFormationF {{fl = fl}} Γ ty) (MkTCEnv rs fl)
... | Left _  = tt
... | Right _ = either-fmap-left (either-bind-left (checkTypeF-let-lam-fails fl (MkTCEnv rs fl) Γ x y u v ty))

-- Same for data/record constructors in application head or let-bound positions.
checkTypeF-app-datacon-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  {d : NameData} (c : NameDataCon d) (args : TermS α (dataFieldScope c))
  (v : Term α) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TApp (TDataCon c args) v) ty) ρ)
checkTypeF-app-datacon-fails None         _ _ _ _ _ _ = tt
checkTypeF-app-datacon-fails (More {{fl}}) ρ Γ c args v ty =
  either-bind-left (either-bind-left (inferTypeF-datacon-fails fl ρ Γ c args))

checkTypeF-let-datacon-fails : ∀ (fl : Fuel) (ρ : TCEnv) (Γ : Context α)
  (x : Name) {d : NameData} (c : NameDataCon d) (args : TermS α (dataFieldScope c))
  (v : Term (α ▸ x)) (ty : Type α) →
  IsLeft (runTCM (checkTypeF {{fl = fl}} Γ (TLet x (TDataCon c args) v) ty) ρ)
checkTypeF-let-datacon-fails None         _ _ _ _ _ _ _ = tt
checkTypeF-let-datacon-fails (More {{fl}}) ρ Γ x c args v ty =
  either-bind-left (inferTypeF-datacon-fails fl ρ Γ c args)

-- =========================================================================
-- 3. Declarative well-typedness witnesses + mechanized refutations
-- =========================================================================

-- Level identity type: (x : Level) → Level  in  Set₀
levelIdType : ∀ {@0 α} (x : Name) → Type α
levelIdType x = El (STyp TLZero) (TPi QOmega x levelType levelType)

levelIdTypePi : ∀ {@0 α} (x : Name) → Type α
levelIdTypePi x = El (STyp (TLMax TLZero TLZero)) (TPi QOmega x levelType levelType)

-- Unannotated constant lambda: λ x → lzero
constLam : ∀ {@0 α} (x : Name) → Term α
constLam x = TLam x TLZero

-- Declarative typing derivation: Γ ⊢ (λ x → lzero) ∶ ((x : Level) → Level)
@0 decl-constLam : ∀ (Γ : Context α) (x : Name) → Γ ⊢ constLam x ∶ levelIdTypePi x
decl-constLam Γ x = TyLam TyLZero

-- Declarative typing derivation for unannotated beta-redex:
-- Γ ⊢ (λ x → lzero) lzero ∶ Level
@0 decl-beta-redex : ∀ (Γ : Context α) (x : Name) →
  Γ ⊢ TApp (constLam x) TLZero ∶ levelType
decl-beta-redex Γ x = TyApp (decl-constLam Γ x) TyLZero

-- Declarative typing derivation for unannotated let-bound lambda:
-- Γ ⊢ (let f = (λ x → lzero) in lzero) ∶ Level
@0 decl-let-lam : ∀ (Γ : Context α) (f x : Name) →
  Γ ⊢ TLet f (constLam x) TLZero ∶ levelType
decl-let-lam Γ f x = TyLet (decl-constLam Γ x) TyLZero

-- Refutation 1: Unrestricted declarative-to-algorithmic INFERENCE completeness
-- is FALSE (for every signature and every context).
@0 refute-unrestricted-inference-completeness :
  (∀ {@0 α} (Γ : Context α) (u : Term α) (a : Type α) →
    Γ ⊢ u ∶ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → IsRight (runTCM (inferType Γ u) (MkTCEnv (sing sig) i)))) →
  ⊥
refute-unrestricted-inference-completeness hyp =
  let x = "x"
      n , ok = hyp CtxEmpty (constLam x) (levelIdTypePi x) (decl-constLam CtxEmpty x)
  in isLeft-not-right (inferType-lam-fails (MkTCEnv (sing sig) n) CtxEmpty x TLZero)
                      (ok n (fLe-refl n))

-- Refutation 2: Unrestricted declarative-to-algorithmic CHECKING completeness
-- (without annotation insertion) is FALSE (witnessed by beta-redex).
@0 refute-unrestricted-checking-completeness-beta :
  (∀ {@0 α} (Γ : Context α) (u : Term α) (a : Type α) →
    Γ ⊢ u ∶ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → IsRight (runTCM (checkType Γ u a) (MkTCEnv (sing sig) i)))) →
  ⊥
refute-unrestricted-checking-completeness-beta hyp =
  let x = "x"
      n , ok = hyp CtxEmpty (TApp (constLam x) TLZero) levelType (decl-beta-redex CtxEmpty x)
  in isLeft-not-right (checkType-app-lam-fails (MkTCEnv (sing sig) n) CtxEmpty x TLZero TLZero levelType)
                      (ok n (fLe-refl n))

-- Refutation 3: Unrestricted checking completeness is also FALSE for let-bound lambdas.
@0 refute-unrestricted-checking-completeness-let :
  (∀ {@0 α} (Γ : Context α) (u : Term α) (a : Type α) →
    Γ ⊢ u ∶ a →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → IsRight (runTCM (checkType Γ u a) (MkTCEnv (sing sig) i)))) →
  ⊥
refute-unrestricted-checking-completeness-let hyp =
  let f = "f"
      x = "x"
      n , ok = hyp CtxEmpty (TLet f (constLam x) TLZero) levelType (decl-let-lam CtxEmpty f x)
  in isLeft-not-right (checkType-let-lam-fails (MkTCEnv (sing sig) n) CtxEmpty f x TLZero TLZero levelType)
                      (ok n (fLe-refl n))

-- =========================================================================
-- 4. Positive bidirectional contrast: checking succeeds for idLam, and TAnn
--    recovers inference for idLam, beta-redex, and let-bound lambda
-- =========================================================================

-- One-fuel WHNF self-reduction witness.
@0 redWhnf : ∀ {Γ : Context α} {t : Term α} →
  reduce Γ (sing sig) t {{More {{None}}}} ≡ Just t → ReducesTo Γ t t
redWhnf eq = ⟨ sing sig ⟩ (More {{None}} ⟨ eq ⟩)

-- Level formation in DF.Check
@0 df-check-lzero : ∀ (Γ : Context α) → DF.Check Γ TLZero levelType
df-check-lzero Γ = DF.Check.via tt DF.Synth.lzero (Fragment.same refl)

@0 df-form-level : ∀ (Γ : Context α) → DF.Form Γ levelType
df-form-level Γ = DF.Check.via tt DF.Synth.level (Fragment.same refl)

@0 sortPath-maxZero-zero : ∀ (Γ : Context α) →
  LC.SortPath Γ (STyp (TLMax TLZero TLZero)) (STyp TLZero)
sortPath-maxZero-zero Γ =
  LC.SortPath.types
    (LC.Below.maximum-of (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
      (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl) (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl)))
      (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl) (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))
    (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
      (LC.Path.left-max (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl) (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))

@0 df-check-constLam : ∀ (Γ : Context α) (x : Name) → DF.Check Γ (constLam x) (levelIdType x)
df-check-constLam Γ x =
  DF.Check.lam (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
    (df-form-level Γ)
    (df-form-level (Γ , x ∶ levelType))
    (df-check-lzero (Γ , x ∶ levelType))
    (sortPath-maxZero-zero Γ)

@0 sortPath-suc-maxZero-zero : ∀ (Γ : Context α) →
  LC.SortPath Γ (sucSort (STyp (TLMax TLZero TLZero))) (sucSort (STyp TLZero))
sortPath-suc-maxZero-zero Γ =
  LC.SortPath.types
    (LC.Below.successor (redWhnf {Γ = Γ} {t = TLSuc (TLMax TLZero TLZero)} refl)
      (LC.Below.maximum-of (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
        (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
          (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
            (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))
        (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
          (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
            (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))))
    (LC.Below.successor (redWhnf {Γ = Γ} {t = TLSuc TLZero} refl)
      (LC.Below.bottom (redWhnf {Γ = Γ} {t = TLZero} refl)
        (LC.Path.consume (redWhnf {Γ = Γ} {t = TLSuc (TLMax TLZero TLZero)} refl)
          (LC.Path.left-max (redWhnf {Γ = Γ} {t = TLMax TLZero TLZero} refl)
            (LC.Path.at-zero (redWhnf {Γ = Γ} {t = TLZero} refl))))))

@0 df-form-levelIdType : ∀ (Γ : Context α) (x : Name) → DF.Form Γ (levelIdType x)
df-form-levelIdType Γ x =
  DF.Check.via tt
    (DF.Synth.pi (df-check-lzero Γ) (df-check-lzero (Γ , x ∶ levelType))
      (df-form-level Γ) (df-form-level (Γ , x ∶ levelType)))
    (Fragment.universe (sortPath-suc-maxZero-zero Γ) (sortPath-maxZero-zero Γ)
      (redWhnf {Γ = Γ} {t = TSort (STyp (TLMax TLZero TLZero))} refl)
      (redWhnf {Γ = Γ} {t = TSort (STyp TLZero)} refl))

-- Positive contrast 1: constLam CHECKS against levelIdType at every sufficiently large fuel.
@0 constLam-eventually-checks : ∀ (Γ : Context α) (x : Name) →
  EventuallyOk (sing sig) (λ _ → checkType Γ (constLam x) (levelIdType x))
constLam-eventually-checks Γ x =
  DF.Solve.checking (sing sig) (df-check-constLam Γ x) (df-form-levelIdType Γ x) (df-check-lzero Γ)

-- Positive contrast 2: Annotating constLam recovers inference!
@0 df-synth-annConstLam : ∀ (Γ : Context α) (x : Name) →
  DF.Synth Γ (TAnn (constLam x) (levelIdType x)) (levelIdType x)
df-synth-annConstLam Γ x =
  DF.Synth.ann (df-check-lzero Γ) (df-form-levelIdType Γ x) (df-check-constLam Γ x)

@0 annConstLam-eventually-infers : ∀ (Γ : Context α) (x : Name) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ TAnn (constLam x) (levelIdType x) ∶ levelIdType x) ]
      runTCM (inferType Γ (TAnn (constLam x) (levelIdType x))) (MkTCEnv (sing sig) i)
        ≡ Right (levelIdType x , d))
annConstLam-eventually-infers Γ x =
  DF.Solve.inference (sing sig) (df-synth-annConstLam Γ x) (df-form-levelIdType Γ x) (df-check-lzero Γ)

-- Positive contrast 3: Annotating the lambda head in the beta-redex recovers BOTH
-- inference and checking!
@0 df-synth-ann-beta-redex : ∀ (Γ : Context α) (x : Name) →
  DF.Synth Γ (TApp (TAnn (constLam x) (levelIdType x)) TLZero) levelType
df-synth-ann-beta-redex Γ x =
  DF.Synth.app (df-synth-annConstLam Γ x)
    (redWhnf {Γ = Γ} {t = TPi QOmega x levelType levelType} refl)
    (df-form-levelIdType Γ x)
    (df-check-lzero Γ)

@0 ann-beta-redex-eventually-infers : ∀ (Γ : Context α) (x : Name) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ TApp (TAnn (constLam x) (levelIdType x)) TLZero ∶ levelType) ]
      runTCM (inferType Γ (TApp (TAnn (constLam x) (levelIdType x)) TLZero)) (MkTCEnv (sing sig) i)
        ≡ Right (levelType , d))
ann-beta-redex-eventually-infers Γ x =
  DF.Solve.inference (sing sig) (df-synth-ann-beta-redex Γ x) (df-form-level Γ) (df-check-lzero Γ)

-- Positive contrast 4: Annotating the let-bound lambda recovers checking & inference!
@0 df-synth-ann-let-lam : ∀ (Γ : Context α) (f x : Name) →
  DF.Synth Γ (TLet f (TAnn (constLam x) (levelIdType x)) TLZero) levelType
df-synth-ann-let-lam Γ f x =
  DF.Synth.let-infer (df-synth-annConstLam Γ x) (df-form-levelIdType Γ x)
    DF.Synth.lzero (df-form-level (CtxLet Γ f (TAnn (constLam x) (levelIdType x)) (levelIdType x)))

@0 ann-let-lam-eventually-infers : ∀ (Γ : Context α) (f x : Name) →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
    Σ[ d ∈ (Γ ⊢ TLet f (TAnn (constLam x) (levelIdType x)) TLZero ∶ levelType) ]
      runTCM (inferType Γ (TLet f (TAnn (constLam x) (levelIdType x)) TLZero)) (MkTCEnv (sing sig) i)
        ≡ Right (levelType , d))
ann-let-lam-eventually-infers Γ f x =
  DF.Solve.inference (sing sig) (df-synth-ann-let-lam Γ f x) (df-form-level Γ) (df-check-lzero Γ)
