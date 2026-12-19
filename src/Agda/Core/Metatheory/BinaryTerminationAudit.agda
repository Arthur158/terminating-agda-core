{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.BinaryTermination as U

module Agda.Core.Metatheory.BinaryTerminationAudit where

-- keep x zero    = x           turn x zero    = x
-- keep x (s y)   = keep x y    turn x (s y)   = turn y x
-- Under the successor binder, indices 0, 1, 2 denote y, s y, x.
-- Replacing 0 by 1 in turn makes a pure permutation with no descent.
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  binary = REl set0 (RPi QOmega nat (REl set0 (RPi QOmega nat nat)))
  body : Nat → Nat → Nat → RawSigDef
  body f i j = RFunctionDef (RLam (RLam (RCase 0 (RVar 0)
    (RBBranch 0 (RVar 1) ∷
     RBBranch 1 (RApp (RApp (RDef f) (RVar i)) (RVar j)) ∷ []) nat)))
  program : Nat → RawSignature
  program i = MkRawSignature
    (MkRawDefEntry "keep" QOmega binary (body 0 2 0) ∷
     MkRawDefEntry "turn" QOmega binary (body 1 i 2) ∷ [])
    (MkRawDataEntry "N" set0 [] []
      (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []
  rs = program 0
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  open module @0 M = U rs using (first; later)

opaque
  unfolding ScopeThings RScope ScopeCheckThings
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 32)) tt)

  @0 accepted : checkRawSignature (fuel 32) ≡ Right (sig , checked)
  accepted = refl

  @0 keep′ turn′ : NameIn defScope
  keep′ = ⟨ "keep" ⟩ (Zero ⟨ IsZero refl ⟩)
  turn′ = ⟨ "turn" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 N : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 Both = M.Group {{sig}} N (keep′ ∷ turn′ ∷ [])
module @0 C = Both.Checked (fuel 32) checked accepted
opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked keep′ turn′ N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 certified : C.Total
  certified = extract (maybe (Left "group not recognized") Right C.certify) tt

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 input : ∀ n → Both.D.Tree (numeral n) n
  input zero = Both.D.node EvCDataCon Both.D.nil
  input (suc n) = Both.D.node EvCDataCon (Both.D.cons (input n) Both.D.nil)

@0 keep-total : ∀ m n → FI.Data (TApp (TApp (TDef keep′) (numeral m)) (numeral n))
keep-total m n = certified keep′ first (numeral m) (numeral n) (m , input m) (n , input n)

@0 turn-total : ∀ m n → FI.Data (TApp (TApp (TDef turn′) (numeral m)) (numeral n))
turn-total m n = certified turn′ (later first) (numeral m) (numeral n) (m , input m) (n , input n)

@0 eventually : ∀ m n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (TApp (TApp (TDef turn′) (numeral m)) (numeral n)) ≡ Just (turn-total m n)
eventually m n = H.cost (snd (turn-total m n)) , λ fl le → H.complete (snd (turn-total m n)) le

private
  open module @0 Bad = SC.Scoped (program 1) using ()

opaque
  unfolding ScopeThings RScope Bad.ScopeCheckThings
  @0 rejected : Bad.checkRawSignature (fuel 32) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  rejected = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked keep′ turn′ N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 direct rotated : CallMat
  direct = (OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ []
  rotated = (OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ []

  @0 edge : Nat → CallMat → Bool
  edge f m = edgeInBool (MkCallEdge f (Suc (Suc (Suc Zero))) f m) C.graph

  @0 second-decreases : edge 0 direct ≡ True
  second-decreases = refl

  @0 positions-swap : edge 1 rotated ≡ True
  positions-swap = refl

  @0 no-strict-diagonal : hasStrictDiag rotated ≡ False
  no-strict-diagonal = refl

  @0 twice : CallMat
  twice = mulMat (Suc (Suc (Suc Zero))) rotated rotated

  @0 two-step-edge : edge 1 twice ≡ True
  two-step-edge = refl

  @0 both-decrease : twice ≡
    (OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLt ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ []
  both-decrease = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked keep′ turn′ N z s numeral
    extScope extendSizeEnvR lookupSizeEnv rScopeVars
  @0 automatic : FI.Data (TApp (TApp (TDef turn′) (numeral 2)) (numeral 5))
  automatic = extract (maybe (Left "closed arguments not recognized") Right
    (C.invoke certified turn′ (numeral 2) (numeral 5))) tt

  @0 bad-second-input : C.invoke certified turn′ (numeral 1) (TDef keep′) ≡ Nothing
  bad-second-input = refl
