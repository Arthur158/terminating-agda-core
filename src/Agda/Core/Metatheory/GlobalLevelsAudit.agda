{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.LevelTermination
import Agda.Core.Metatheory.GlobalLevels as GL
import Agda.Core.Metatheory.PredicativityAudit

module Agda.Core.Metatheory.GlobalLevelsAudit where

-- Both a forward reference and a backward reference, with a shared leaf.
private
  lev = REl (RSTyp RLZero) RLevel
  endo = REl (RSTyp RLZero) (RPi QOmega lev lev)
  twice = RAnn (RLam (RLam (RApp (RVar 1) (RApp (RVar 1) (RVar 0)))))
    (REl (RSTyp RLZero) (RPi QOmega endo endo))
  inc = RAnn (RLam (RLSuc (RVar 0))) endo
  computation = RLet (RApp twice inc) (RLMax (RApp (RVar 0) (RDef 1)) (RDef 2))

module Accepted where
  private
    rs = MkRawSignature
      (MkRawDefEntry "top" QOmega lev (RFunctionDef computation) ∷
       MkRawDefEntry "lo" QOmega lev (RFunctionDef RLZero) ∷
       MkRawDefEntry "alias" QOmega lev (RFunctionDef (RDef 1)) ∷ []) [] []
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

    @0 checked : WfFullSignature sig
    checked = snd (extract (checkRawSignature (fuel 24)) tt)

    @0 top : Term mempty
    top = TDef (⟨ "top" ⟩ (Zero ⟨ IsZero refl ⟩))

    @0 bodies : ∀ f → ⊤ → ∀ u → getDefinition sig f ≡ FunctionDef u → Expression (λ _ → ⊤) u
    bodies (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ _ refl =
      let-in (app (ann (lam (lam (app (var (there here)) (app (var (there here)) (var here))))))
                  (ann (lam (up (var here)))))
        (maximum (app (var here) (ref tt)) (ref tt))
    bodies (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ _ refl = base
    bodies (⟨ _ ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)) _ _ refl = ref tt
    bodies (⟨ _ ⟩ (Suc (Suc (Suc _)) ⟨ IsSuc (IsSuc (IsSuc ())) ⟩)) _ _ _

    @0 typed : CtxEmpty ⊢ top ∶ levelType
    typed = TyDef

    @0 terminates : Result top
    terminates = GL.Levels.from-signature rs (λ _ → ⊤) bodies checked (ref tt)

    @0 no-self : CtxEmpty ⊢ TSort (STyp top) ∶ sortType (STyp top) → ⊥
    no-self = predicative terminates

    @0 no-cycle : CtxEmpty ⊢ TLSuc top +[ Zero ]≤ˡ top → ⊥
    no-cycle = acyclic-level terminates


-- The cycle crosses two names and a beta step. The recursive reference is
-- an argument of a local function, rather than the head of the application.
module Indirect where
  private
    raw = MkRawSignature
      (MkRawDefEntry "a" QOmega lev (RFunctionDef (RDef 1)) ∷
       MkRawDefEntry "b" QOmega lev (RFunctionDef (RApp inc (RDef 0))) ∷ []) [] []
    module I = SC.Scoped raw
    instance
      @0 other : Globals
      other = buildGlobals raw

  opaque
    unfolding ScopeThings RScope I.ScopeCheckThings
    instance
      @0 table : Signature
      table = extract I.scopeCheckSignature tt

    @0 local-ok : ok (I.checkAllDefs table (fuel 24) I.singDefScope id)
    local-ok = tt

    @0 a : Term mempty
    a = TDef (⟨ "a" ⟩ (Zero ⟨ IsZero refl ⟩))

    @0 cycle : CtxEmpty ⊢ TLSuc a +[ Zero ]≤ˡ a
    cycle = LLRedR (⟨ sing table ⟩ (fuel 12 ⟨ refl ⟩)) LLRefl

    @0 syntax-ok : ∀ f → ⊤ → ∀ u → getDefinition table f ≡ FunctionDef u →
      Expression (λ _ → ⊤) u
    syntax-ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ _ refl = ref tt
    syntax-ok (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ _ refl =
      app (ann (lam (up (var here)))) (ref tt)
    syntax-ok (⟨ _ ⟩ (Suc (Suc n) ⟨ IsSuc (IsSuc ()) ⟩)) _ _ _

    @0 impossible : I.WfFullSignature table → ⊥
    impossible wf = acyclic-level
      (GL.Levels.from-signature raw (λ _ → ⊤) syntax-ok wf (ref tt)) cycle
