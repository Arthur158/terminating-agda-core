{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CheckerCompleteness using (TCMOk)
import Agda.Core.Metatheory.CheckerPredicativity as C
import Agda.Core.Metatheory.LevelDepth as D
import Agda.Core.Metatheory.TypedPredicativity as T

import Agda.Core.Metatheory.GlobalLevels as GL
import Agda.Core.Metatheory.LevelTermination as L

module Agda.Core.Metatheory.PredicativityAudit where

-- Deliberately omit the global termination check when building the local
-- environment. The full signature checker must reject this definition.
private
  rs = MkRawSignature
    (MkRawDefEntry "bad" QOmega (REl (RSTyp RLZero) RLevel)
      (RFunctionDef (RLSuc (RDef 0))) ∷ []) [] []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 bad : Term mempty
  bad = TDef (⟨ "bad" ⟩ (Zero ⟨ IsZero refl ⟩))

  @0 accepted-locally : ok (runTCM (checkType CtxEmpty bad levelType) (MkTCEnv (sing sig) (fuel 12)))
  accepted-locally = tt

  @0 certified-locally : CtxEmpty ⊢ⁱ bad ∶ levelType
  certified-locally = TyDef , 1 , (TyLevel , tt) , tt

  @0 cycle : CtxEmpty ⊢ TLSuc bad +[ Zero ]≤ˡ bad
  cycle = LLRedR (⟨ sing sig ⟩ (fuel 4 ⟨ refl ⟩)) LLRefl

  @0 certified-self : CtxEmpty ⊢ⁱ TSort (STyp bad) ∶ sortType (STyp bad)
  certified-self = T.cycle-to-self certified-locally cycle

  @0 no-depth : ∀ {i} → D.Depth CtxEmpty bad i → ⊥
  no-depth h = D.no-cycle h cycle

  @0 self-rejected : ∀ env → TCMOk env
    (checkType CtxEmpty (TSort (STyp bad)) (sortType (STyp bad))) → ⊥
  self-rejected = C.reject-self CtxEmpty (STyp bad)

  @0 definitions-accepted : ok (checkAllDefs sig (fuel 12) singDefScope id)
  definitions-accepted = tt

  @0 termination-rejected : ∀ fl → ok (checkWfTermination sig fl) → ⊥
  termination-rejected None ()
  termination-rejected (More {{None}}) ()
  termination-rejected (More {{More}}) ()

  @0 globally-rejected : ∀ fl → ok (checkRawSignature fl) → ⊥
  globally-rejected None ()
  globally-rejected (More {{None}}) ()
  globally-rejected (More {{More {{None}}}}) ()
  globally-rejected (More {{More {{More {{None}}}}}}) ()
  globally-rejected (More {{More {{More {{More}}}}}}) ()

  -- No fabricated graph, even one with different stored arities, can
  -- supply a termination certificate for this locally accepted signature.
  private
    @0 body : ∀ f → ⊤ → ∀ u → getDefinition sig f ≡ FunctionDef u → L.Expression (λ _ → ⊤) u
    body (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ _ refl = L.up (L.ref tt)
    body (⟨ _ ⟩ (Suc n ⟨ IsSuc () ⟩)) _ _ _

  @0 no-certificate : WfTermination sig → ⊥
  no-certificate t = L.acyclic-level
    (GL.Levels.from-termination rs (λ _ → ⊤) body t (L.ref tt)) cycle
