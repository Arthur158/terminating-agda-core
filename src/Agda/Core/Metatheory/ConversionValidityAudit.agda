{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Metatheory.BranchAudit using (branch-globals; sig; result; untypable)
open import Agda.Core.Metatheory.TypingValidity using (ValidityCovered; ValidityHyp; vhConvWf)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCLet; EvCLevel)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)
open import Agda.Core.Metatheory.ReductionSubst using (ReducesTo-subst-whnf)
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.ConversionValidityAudit where

private
  instance
    @0 ig : Globals
    ig = branch-globals

-- The let-bound expression has no possible type in this checked signature.
@0 bad : Type mempty
bad = El levelSort (TLet "unused" result TLevel)

@0 expands : CtxEmpty ⊢ levelType ≅ᵀ bad
expands = CType CSortRefl (CTRedR (evalC-reduces (EvCLet EvCLevel)) CTRefl)

@0 invalid-let : ∀ {a} → CtxEmpty ⊢ TLet "unused" result TLevel ∶ a → ⊥
invalid-let (TyConv t _) = invalid-let t
invalid-let (TyLet t _) = untypable t

@0 invalid : WfType CtxEmpty bad → ⊥
invalid = invalid-let

@0 witness : CtxEmpty ⊢ TLZero ∶ bad
witness = TyConv TyLZero expands

@0 covered : ValidityCovered witness
covered = tt

@0 impossible : ValidityHyp → ⊥
impossible h = invalid (vhConvWf h TyLevel expands)

-- Even stability of the typing judgment does not imply formation.
@0 persistent : P.Valid CtxEmpty (P.has TLZero bad)
persistent = P.valid witness (λ cs → TyConv TyLZero (CType CSortRefl
  (CTRedR (ReducesTo-subst-whnf cs
    (evalC-reduces (EvCLet {y = "unused"} {u = result} {body = TLevel} EvCLevel)) tt) CTRefl)))

-- The raw counterexample remains a regression witness. No regular
-- conclusion, annotation or successful public check can contain it.
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_; annotation-formed)
open import Agda.Core.TCM.TCM using (TCEnv; runTCM)
open import Agda.Core.Checkers.TypeCheck using (checkType; inferType)
open import Agda.Core.Metatheory.Regularity using (check-valid; infer-valid)

@0 not-regular : ∀ {u} → CtxEmpty ⊢ʳ u ∶ bad → ⊥
not-regular (_ , wf) = invalid wf

@0 no-annotation : ∀ {u a} → CtxEmpty ⊢ TAnn u bad ∶ a → ⊥
no-annotation t = invalid (annotation-formed t)

@0 check-rejected : ∀ (env : TCEnv) {u} (d : CtxEmpty ⊢ u ∶ bad)
  → runTCM (checkType CtxEmpty u bad) env ≡ Right d → ⊥
check-rejected env d eq = invalid (check-valid {env = env} {d = d} eq)

@0 cannot-infer : ∀ (env : TCEnv) {u} (d : CtxEmpty ⊢ u ∶ bad)
  → runTCM (inferType CtxEmpty u) env ≡ Right (bad , d) → ⊥
cannot-infer env d eq = invalid (infer-valid {env = env} {d = d} eq)

import Agda.Core.Metatheory.RegularSubstitution as RS

@0 cannot-persist : ∀ {u} → RS.Stable CtxEmpty u bad → ⊥
cannot-persist p = not-regular (RS.now p)

@0 good : RS.Stable CtxEmpty TLZero levelType
good = P.typing TyLZero tt , P.typing TyLevel tt

@0 good-again : CtxEmpty ⊢ʳ TAnn TLZero levelType ∶ levelType
good-again = RS.now (RS.specialize P.empty (RS.annotation (fst good) good))

import Agda.Core.Rules.Intrinsic as I

-- Both outer results are well formed. Neither exact derivation can
-- receive a tree, even when the faulty binder is never referenced.
@0 hidden-cast : CtxEmpty ⊢ʳ TLet "unused" TLZero TLZero ∶ levelType
hidden-cast = TyLet witness TyLZero , TyLevel

@0 rejected-cast : I.Certified (fst hidden-cast) → ⊥
rejected-cast (suc n , _ , h , _) = invalid (I.validity (witness , n , h))

@0 hidden-domain : CtxEmpty ⊢ʳ TLet "unused" (TLam "y" TLZero) TLZero ∶ levelType
hidden-domain = TyLet (TyLam {a = bad} {q = QOmega} TyLZero) TyLZero , TyLevel

@0 rejected-domain : I.Certified (fst hidden-domain) → ⊥
rejected-domain (suc (suc n) , _ , (_ , (wf , _) , _) , _) = invalid wf

-- Even an auxiliary proof for the Level boundary must expose its
-- introduction. A second cast cannot conceal an intermediate type.
@0 stacked : WfType CtxEmpty levelType
stacked = TyConv (TyConv TyLevel CTypeRefl) CTypeRefl

@0 rejected-boundary : ∀ {n} → I.Extra I.canonical n CtxEmpty levelType stacked → ⊥
rejected-boundary ()

open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (checkTypeF; inferTypeF)
import Agda.Core.Metatheory.LetCoverage as L

-- TLZero is accepted at Level. The impossible result here is the
-- particular derivation that hides a conversion to bad in the binder.
@0 no-hidden-check : ∀ (fl : Fuel) (env : TCEnv)
  → runTCM (checkTypeF {{fl = fl}} CtxEmpty (TLet "unused" TLZero TLZero) levelType) env
    ≡ Right (TyConv (fst hidden-cast) CTypeRefl) → ⊥
no-hidden-check fl env eq = invalid
  (L.checked-bound fl env CtxEmpty "unused" TLZero TLZero levelType eq)

@0 no-hidden-infer : ∀ (fl : Fuel) (env : TCEnv)
  → runTCM (inferTypeF {{fl = fl}} CtxEmpty (TLet "unused" TLZero TLZero)) env
    ≡ Right (levelType , fst hidden-cast) → ⊥
no-hidden-infer fl env eq = invalid
  (L.inferred-bound fl env CtxEmpty "unused" TLZero TLZero eq)
