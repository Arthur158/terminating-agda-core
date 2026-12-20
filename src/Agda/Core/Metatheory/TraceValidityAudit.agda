{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.TraceValidity
open import Agda.Core.Metatheory.CheckerCoverage using (check-at; level; lzero; set-term; lsuc)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.WorkerFormation using (Supports; validate; expand; Exact)
import Agda.Core.Metatheory.WorkerFormation as W
import Agda.Core.Metatheory.CheckerAgreementAudit as A

module Agda.Core.Metatheory.TraceValidityAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open A using (ρ)

opaque
  unfolding A.evidence A.inferred A.checked A.nested ScopeThings RScope extScope subExtScope subToSubst

  -- A and B are both used. Inference returns Level and checking uses
  -- an annotated alias. The two inner inference results depend on A and B.
  @0 both : Certified A.inferred × Certified A.checked
  both = extract (runTCM (certify (snd A.evidence) 12) ρ) tt

  @0 checked-again : Certified A.checked
  checked-again = forward (snd A.evidence) (fst both)
    (snd (read-check (snd A.evidence) (snd both)))

  @0 inferred-again : Certified A.inferred
  inferred-again = backward (snd A.evidence) (snd both)
    (snd (read-infer (snd A.evidence) (fst both)))

  @0 tight : ok (runTCM (certify (snd A.evidence) 0) ρ) → ⊥
  tight ()

  -- Change the requested type to Level. Now no inner formation
  -- evidence is supplied by the caller.
  @0 plain : CtxEmpty ⊢ A.nested ∶ levelType
  plain = extract (runTCM (checkType CtxEmpty A.nested levelType) ρ) tt

  @0 plain-certified : Certified plain
  plain-certified = check-level (tcFuel ρ) ρ {d = A.inferred} {e = plain} refl refl (fst both)

@0 support : Supports CtxEmpty levelType
support = check-at lzero level-type , check-at level

@0 zero-checked : CtxEmpty ⊢ TLZero ∶ levelType
zero-checked = extract (runTCM (checkType CtxEmpty TLZero levelType) ρ) tt

@0 zero-valid : Certified zero-checked
zero-valid = W.checked ρ {d = zero-checked} support (check-at lzero) refl

@0 sort-support : Supports CtxEmpty (sortType levelSort)
sort-support = check-at (lsuc lzero) level-type , check-at (set-term lzero)

@0 sort-proof : WfType CtxEmpty (sortType levelSort)
sort-proof = extract (runTCM (checkFormationF {{fl = tcFuel ρ}} CtxEmpty (sortType levelSort)) ρ) tt

@0 packed : Exact (sortType levelSort) sort-proof
packed = snd (validate (tcFuel ρ) ρ CtxEmpty (sortType levelSort) {w = sort-proof} sort-support refl)

@0 original : Certified sort-proof
original = expand (sortType levelSort) sort-proof packed

import Agda.Core.Metatheory.CheckPath as P
import Agda.Core.Metatheory.IntrinsicChecker as I

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 arrow : Type mempty
  arrow = El (STyp (TLMax TLZero TLZero)) (TPi QOmega "l" levelType levelType)

  -- A lambda between lets cannot be synthesized. Its body checks a
  -- local variable. The lambda and target Pi use different names.
  @0 mixed : Term mempty
  mixed = TLet "outer" TLZero (TLam "y" (TLet "inner" TLZero
    (TLet "last" TLZero (TVar (⟨ "last" ⟩ inHere)))))

  @0 cannot-infer : ok (runTCM (inferType CtxEmpty mixed) ρ) → ⊥
  cannot-infer ()

  @0 result : CtxEmpty ⊢ mixed ∶ arrow
  result = extract (runTCM (checkType CtxEmpty mixed arrow) ρ) tt

  @0 mixed-path : P.Path result
  mixed-path = P.path ρ {d = result} refl

  @0 local-search : Certified result
  local-search = extract (runTCM (P.certify ρ {d = result} refl 8) ρ) tt

  @0 direct-too-shallow : ok (runTCM (I.certify 8 result) ρ) → ⊥
  direct-too-shallow ()

  @0 rebuilt : Certified result
  rebuilt =
    let w , h = P.necessary mixed-path local-search
    in P.sufficient mixed-path w h

  @0 automatic : P.Accepted ρ CtxEmpty mixed arrow
  automatic = extract (P.check ρ CtxEmpty mixed arrow 8) tt

  @0 exact-result : fst automatic ≡ result
  exact-result = refl

  @0 rejected : ok (P.check ρ CtxEmpty (TApp TLZero TLZero) levelType 8) → ⊥
  rejected ()

  @0 no-budget : ok (P.check ρ CtxEmpty mixed arrow 0) → ⊥
  no-budget ()
