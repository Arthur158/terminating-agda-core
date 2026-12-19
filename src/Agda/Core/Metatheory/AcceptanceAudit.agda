{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
import Agda.Core.Metatheory.LetReplay as LR
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDefSome; EvCDefNone; EvCLZero; EvCLet; EvCLam; EvCDataCon; EvCAppBeta; EvalC-det)
import Agda.Core.Metatheory.ResultTermination as U
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.AcceptanceAudit where


private
  lev = REl (RSTyp RLZero) RLevel

-- A transparent, nonrecursive signature. Even an evaluating definition
-- need not return an inductive constructor tree.
module LevelResult where
  private
    rs = MkRawSignature (MkRawDefEntry "lo" QOmega lev (RFunctionDef RLZero) ∷ []) [] []
    open SC.Scoped rs
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig
    open module @0 M = U rs using ()

  opaque
    unfolding ScopeThings RScope ScopeCheckThings
    instance
      @0 sig : Signature
      sig = extract scopeCheckSignature tt

    @0 checked : WfFullSignature sig
    checked = snd (extract (checkRawSignature (fuel 24)) tt)

    @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
    accepted = refl

    @0 lo : NameIn defScope
    lo = ⟨ "lo" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 evaluates : EvalC (TDef lo) TLZero
    evaluates = EvCDefSome refl EvCLZero

  module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
  module @0 Replay = LR.Whole rs {{sig}} (fuel 24) checked accepted

  opaque
    unfolding ScopeThings RScope ScopeCheckThings sig checked lo TS.run
    @0 no-tree : C.Output lo [] → ⊥
    no-tree (_ , ())

    @0 no-total : C.Total → ⊥
    no-total all = no-tree (all lo [] C.B.nil)

    @0 rejected : C.certify ≡ Nothing
    rejected = refl

    @0 still-rejected : Replay.certify ≡ Nothing
    still-rejected = refl

-- A closed application can be neutral. EvalC only applies lambdas.
module Neutral where
  private
    endo = REl (RSTyp RLZero) (RPi QOmega lev lev)
    raw = MkRawSignature
      (MkRawDefEntry "h" QOmega endo RAxiomDef ∷
       MkRawDefEntry "main" QOmega lev (RFunctionDef (RApp (RDef 0) RLZero)) ∷ []) [] []
    open SC.Scoped raw
    instance
      @0 ig : Globals
      ig = buildGlobals raw
    open module @0 G = Globals ig

  opaque
    unfolding ScopeThings RScope ScopeCheckThings
    instance
      @0 sig : Signature
      sig = extract scopeCheckSignature tt

    @0 checked : WfFullSignature sig
    checked = snd (extract (checkRawSignature (fuel 24)) tt)

    @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
    accepted = refl

    @0 h main : NameIn defScope
    h = ⟨ "h" ⟩ (Zero ⟨ IsZero refl ⟩)
    main = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

    @0 neutral : EvalC (TDef h) (TDef h)
    neutral = EvCDefNone refl

    @0 no-eval : ∀ {v} → EvalC (TDef main) v → ⊥
    no-eval (EvCDefNone ())
    no-eval (EvCDefSome refl (EvCAppBeta fn _)) with EvalC-det neutral fn
    ... | ()

-- Both definitions satisfy the intended semantic theorem. The unused
-- function binding fails the recognizer's saturation requirement.
module Unused where
  private
    set0 = RSTyp RLZero
    bit = REl set0 (RData 0 [] [])
    endo = REl set0 (RPi QOmega bit bit)
    rs = MkRawSignature
      (MkRawDefEntry "ident" QOmega endo (RFunctionDef (RLam (RVar 0))) ∷
       MkRawDefEntry "main" QOmega bit (RFunctionDef (RLet (RDef 0) (RDataCon 0 0 []))) ∷ [])
      (MkRawDataEntry "Bit" set0 [] []
        (MkRawConEntry "off" [] [] ∷ MkRawConEntry "on" [] [] ∷ []) ∷ []) []
    open SC.Scoped rs
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig
    open module @0 M = U rs using ()

  opaque
    unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
    instance
      @0 sig : Signature
      sig = extract scopeCheckSignature tt

    @0 checked : WfFullSignature sig
    checked = snd (extract (checkRawSignature (fuel 24)) tt)

    @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
    accepted = refl

  module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
  module @0 Replay = LR.Whole rs {{sig}} (fuel 24) checked accepted
  module @0 D = C.D

  opaque
    unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked TS.run
      D.lookupTag D.infer D.inspect C.In.inspect C.In.children C.In.arguments
    @0 total : C.Total
    total (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) _ (C.B.cons (k , D.node ev fields) C.B.nil) =
      k , D.node (EvCAppBeta (EvCDefSome refl EvCLam) ev) fields
    total (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) _ C.B.nil =
      zero , D.node (EvCDefSome refl (EvCLet EvCDataCon)) D.nil
    total (⟨ _ ⟩ (Suc (Suc _) ⟨ IsSuc (IsSuc ()) ⟩)) _ _

    @0 missed : C.certify ≡ Nothing
    missed = refl

    @0 recovered : C.Total
    recovered = extract (maybe (Left "closed let replay failed") Right Replay.certify) tt
