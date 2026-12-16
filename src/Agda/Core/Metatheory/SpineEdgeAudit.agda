{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.SizeDomain using (natural; Access)
open import Agda.Core.Metatheory.SpineReplay using (Same; backward)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDefSome; EvCDataCon; EvCAnn; EvCAppBeta; EvCLam; EvCLSuc)
import Agda.Core.Metatheory.GlobalLevels as GL
import Agda.Core.Metatheory.StoredCalls as Stored
import Agda.Core.Metatheory.SpineRoutes as Routes
import Agda.Core.Metatheory.SpineEdges as Edges

module Agda.Core.Metatheory.SpineEdgeAudit where

-- main = (case unit of unit -> idLevel) (lsuc lzero)
-- The definition stored at the leaf has no explicit arguments. Its
-- one argument comes entirely from the application outside the case.
private
  lev = REl (RSTyp RLZero) RLevel
  endo = REl (RSTyp RLZero) (RPi QOmega lev lev)
  expr = RApp (RCase 0 (RAnn (RDataCon 0 0 []) (REl (RSTyp RLZero) (RData 0 [] []))) (RBBranch 0 (RDef 0) ∷ []) endo) (RLSuc RLZero)
  rs = MkRawSignature
    (MkRawDefEntry "idLevel" QOmega endo (RFunctionDef (RLam (RVar 0))) ∷
     MkRawDefEntry "main" QOmega lev (RFunctionDef expr) ∷ [])
    (MkRawDataEntry "Unit" (RSTyp RLZero) [] [] (MkRawConEntry "unit" [] [] ∷ []) ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  @0 rank : Term mempty → List (Term mempty) → Nat → Set
  rank _ [] n = n ≡ zero
  rank _ (_ ∷ _) _ = ⊥

  @0 name : Bool → Nat
  name True = 1
  name False = 0

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  @0 main : NameIn defScope
  main = ⟨ "main" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 unit : NameData
  unit = ⟨ "Unit" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 point : NameDataCon unit
  point = ⟨ "unit" ⟩ (Zero ⟨ IsZeroR refl ⟩)

  @0 identity : Term mempty
  identity = TDef (⟨ "idLevel" ⟩ (Zero ⟨ IsZero refl ⟩))

  @0 state : Bool → Term mempty
  state True = TDef main
  state False = TApp identity (TLSuc TLZero)

module @0 E = Edges.Calls.Interpret rs {{sig}} natural name (λ _ _ → zero) state rank
module @0 I = E.I
module @0 C = Stored.Read rs {{sig}}

@0 certificate : WfTermination sig
certificate = I.R.certificate checked

@0 graph : List CallEdge
graph = I.R.graph certificate

module @0 R = Routes natural rank (λ _ → zero) graph 1 Zero
module @0 A = E.At graph True False Zero

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked main unit point identity state GL.lookup-calls

  @0 root : C.Focus graph 1 Zero
  root = extract (maybe (Left "no body") Right (C.locate (C.entry certificate main) [])) tt

  @0 body-of : SigDefinition → Term mempty
  body-of (FunctionDef b) = b
  body-of AxiomDef = TLZero

  @0 body : Term mempty
  body = body-of (getDefinition sig main)

  @0 source : TermCallsCovered graph 1 Zero OLe SEEmpty [] body
  source = C.Navigate.evidence root

  -- One step sees only the annotation. Two steps expose the constructor.
  @0 insufficient : R.Need (R.Automatic.plan (fuel 1) source SNil) → ⊥
  insufficient (_ , _ , () , _)

  @0 residual : R.F.Exit (substTerm SNil body) OLe
  residual = R.Automatic.replay (fuel 2) source SNil R.F.O.empty
    ((tt , tt) , (R.F.O.InScope.base (λ _ _ _ → R.F.O.nil) , λ where [] _ p → p) ,
      (zero , refl , tt) , tt)

  @0 pending : R.F.Exit.args residual ≡ TLSuc TLZero ∷ []
  pending = refl

  @0 missing-argument : A.target residual ≡ identity → ⊥
  missing-argument ()

  @0 wrong-argument : A.target residual ≡ TApp identity TLZero → ⊥
  wrong-argument ()

  @0 linked : Same (substTerm SNil body) (state False) × I.R.G.Related graph True False
  linked = A.connect residual refl (refl , refl , tt) (A.Local.direct tt tt)

  @0 evaluates : EvalC (state True) (TLSuc TLZero)
  evaluates = EvCDefSome refl (backward (fst linked) (EvCAppBeta (EvCDefSome refl EvCLam) EvCLSuc))

data Step : Bool → Bool → Set where
  call : Step True False

@0 accessible : ∀ x → Access Step x
accessible = I.R.from-raw (fuel 24) checked accepted Step (λ where _ _ call → snd linked)
