{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CheckerAgreement using (Trace; one; under; worker; explain)
open import Agda.Core.Metatheory.CheckerCoverage using (attach; join)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substType-weaken-drop)

module Agda.Core.Metatheory.TraceValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α
  @0 ρ : TCEnv

-- Both executions use exactly the same bound derivations and the
-- same final synthesis. No equality of the two body types is assumed.
@0 Shared Sources Targets : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} → Trace ρ d e → Set
Shared {d = d} (one _ _) = Certified d
Shared (under {t = t} _ _ tr _) = Certified t × Shared tr
Sources (one _ _) = ⊤
Sources {Γ = Γ} {a = a} (under _ _ tr _) = Formed Γ a × Sources tr
Targets {Γ = Γ} {b = b} (one _ _) = Formed Γ b
Targets {Γ = Γ} {b = b} (under _ _ tr _) = Formed Γ b × Targets tr

@0 read-infer : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Certified d → Shared tr × Sources tr
read-infer (one _ _) h = h , tt
read-infer (under _ _ tr _) (suc n , w , t , p) =
  let h , f = read-infer tr (n , p)
  in ((n , t) , h) , (n , w) , f

@0 read-check : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Certified e → Shared tr × Targets tr
read-check (one _ _) (suc n , w , p) = (n , p) , n , w
read-check (under _ _ tr _) (suc (suc n) , w , _ , t , p) =
  let h , f = read-check tr (n , p)
  in ((n , t) , h) , (suc n , w) , f

@0 build-infer : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Shared tr → Sources tr → Certified d
build-infer (one _ _) h _ = h
build-infer (under {t = t} {d = d} _ _ tr _) (ht , h) (w , f) =
  let n , p = join t d ht (build-infer tr h f)
  in attach (TyLet t d) w n p

@0 build-check : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Shared tr → Targets tr → Certified e
build-check {d = d} (one {cv = cv} _ _) (n , p) w = attach (TyConv d cv) w n p
build-check {Γ = Γ} {b = b} (under {x = x} {u = v} {t = t} {e = e} {cv = cv} _ _ tr _) (ht , h) (w , f) =
  let n , p = join t e ht (build-check tr h f)
      eq = trans (substType-weaken-drop {x = x} (idSubst (singScope Γ)) v b) (substType-id (singScope Γ) b)
      m , q = attach (TyLet t e) (transport (Formed Γ) (sym eq) w) n p
  in attach (TyConv (TyLet t e) cv) w m q

@0 forward : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Certified d → Targets tr → Certified e
forward tr h = build-check tr (fst (read-infer tr h))

@0 backward : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Certified e → Sources tr → Certified d
backward tr h = build-infer tr (fst (read-check tr h))

-- Level is unchanged under every let extension.
@0 level-targets : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  b ≡ levelType → Targets tr
level-targets (one _ _) refl = level-type
level-targets (under _ _ tr _) refl = level-type , level-targets tr refl

@0 check-level : (fl : Fuel) (env : TCEnv) {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ levelType} →
  runTCM (inferTypeF {{fl = fl}} Γ u) env ≡ Right (a , d) →
  runTCM (checkTypeF {{fl = fl}} Γ u levelType) env ≡ Right e →
  Certified d → Certified e
check-level {Γ = Γ} {u} fl env i j h =
  let tr = worker fl env Γ u i j
  in forward tr h (level-targets tr refl)

-- Only the inner targets remain when the public wrapper has already
-- checked the two formation premises of the outer target.
open import Agda.Core.Metatheory.WorkerFormation using (Supports; validate)

@0 Inner : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} → Trace ρ d e → Set
Inner (one _ _) = ⊤
Inner (under _ _ tr _) = Targets tr

@0 outer : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Formed Γ b → Inner tr → Targets tr
outer (one _ _) w _ = w
outer (under _ _ _ _) w f = w , f

@0 transfer : (env : TCEnv) {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b}
  (i : runTCM (inferType Γ u) env ≡ Right (a , d))
  (j : runTCM (checkType Γ u b) env ≡ Right e) →
  Certified d → Supports Γ b →
  Inner (snd (explain env {d = d} {e = e} i j)) → Certified e
transfer {Γ = Γ} {b = b} env {d} {e} i j h c f =
  let (w , ew) , tr = explain env {d = d} {e = e} i j
      _ , n , p = validate (tcFuel env) env Γ b c ew
  in forward tr h (outer tr (n , w , p) f)

-- Check the common subderivations once. Along a let path each side
-- contributes just one type to validate per binder. The depth budget
-- applies to each local search, not to the total reconstructed tree.
import Agda.Core.Metatheory.IntrinsicChecker as I

@0 obligations : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} (tr : Trace ρ d e) →
  Nat → TCM (Shared tr × (Sources tr × Targets tr))
obligations {Γ = Γ} {b = b} {d = d} (one _ _) n = do
  h ← I.certify n d
  f ← I.formed n Γ b
  return (h , tt , f)
obligations {Γ = Γ} {a = a} {b = b} (under {t = t} _ _ tr _) n = do
  p ← I.certify n t
  w ← I.formed n Γ a
  z ← I.formed n Γ b
  h , f , g ← obligations tr n
  return ((p , h) , (w , f) , z , g)

@0 certify : {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} → Trace ρ d e →
  Nat → TCM (Certified d × Certified e)
certify tr n = do
  h , f , g ← obligations tr n
  return (build-infer tr h f , build-check tr h g)

@0 certify-public : (env : TCEnv) {d : Γ ⊢ u ∶ a} {e : Γ ⊢ u ∶ b} →
  runTCM (inferType Γ u) env ≡ Right (a , d) →
  runTCM (checkType Γ u b) env ≡ Right e →
  Nat → TCM (Certified d × Certified e)
certify-public env {d} {e} i j = certify (snd (explain env {d = d} {e = e} i j))
