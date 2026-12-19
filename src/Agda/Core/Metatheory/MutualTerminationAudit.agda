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
import Agda.Core.Metatheory.UnaryTermination as U

module Agda.Core.Metatheory.MutualTerminationAudit where

-- copy n      = visit n
-- visit zero  = zero
-- visit (s n) = s (copy n)
-- Only the return edge decreases. Replacing the field by the entire
-- input yields a mutual loop with the same names, types and arities.
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  endo = REl set0 (RPi QOmega nat nat)
  program : Nat → RawSignature
  program i = MkRawSignature
    (MkRawDefEntry "copy" QOmega endo (RFunctionDef (RLam (RApp (RDef 1) (RVar 0)))) ∷
     MkRawDefEntry "visit" QOmega endo (RFunctionDef (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RDataCon 0 0 []) ∷
        RBBranch 1 (RDataCon 0 1 (RApp (RDef 0) (RVar i) ∷ [])) ∷ []) nat))) ∷ [])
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

  @0 copy visit : NameIn defScope
  copy = ⟨ "copy" ⟩ (Zero ⟨ IsZero refl ⟩)
  visit = ⟨ "visit" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 N : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 Both = M.Group {{sig}} N (copy ∷ visit ∷ [])
module @0 C = Both.Checked (fuel 32) checked accepted
module @0 Solo = M.Run.Checked {{sig}} N copy (fuel 32) checked accepted
module @0 Reverse = M.Group.Checked {{sig}} N (visit ∷ copy ∷ []) (fuel 32) checked accepted

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked copy visit N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 certified : C.Total
  certified = extract (maybe (Left "group not recognized") Right C.certify) tt

  @0 reversed : Reverse.Total
  reversed = extract (maybe (Left "reverse group not recognized") Right Reverse.certify) tt

  @0 incomplete : Solo.certify ≡ Nothing
  incomplete = refl

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 input : ∀ n → Both.D.Tree (numeral n) n
  input zero = Both.D.node EvCDataCon Both.D.nil
  input (suc n) = Both.D.node EvCDataCon (Both.D.cons (input n) Both.D.nil)

@0 copy-total : ∀ n → FI.Data (TApp (TDef copy) (numeral n))
copy-total n = certified copy first (numeral n) (n , input n)

@0 visit-total : ∀ n → FI.Data (TApp (TDef visit) (numeral n))
visit-total n = certified visit (later first) (numeral n) (n , input n)

@0 eventually : ∀ n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (TApp (TDef copy) (numeral n)) ≡ Just (copy-total n)
eventually n = H.cost (snd (copy-total n)) , λ fl le → H.complete (snd (copy-total n)) le

private
  open module @0 Bad = SC.Scoped (program 1) using ()

opaque
  unfolding ScopeThings RScope Bad.ScopeCheckThings
  @0 rejected : Bad.checkRawSignature (fuel 32) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  rejected = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked copy visit N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 matrix : Order → CallMat
  matrix o = (OLe ∷ OUn ∷ []) ∷ (OUn ∷ o ∷ []) ∷ []

  @0 weak-edge : edgeInBool (MkCallEdge 0 (Suc (Suc Zero)) 1 (matrix OLe)) C.graph ≡ True
  weak-edge = refl

  @0 no-local-decrease : hasStrictDiag (matrix OLe) ≡ False
  no-local-decrease = refl

  @0 strict-return : edgeInBool (MkCallEdge 1 (Suc (Suc Zero)) 0 (matrix OLt)) C.graph ≡ True
  strict-return = refl

  @0 no-weak-return : edgeInBool (MkCallEdge 1 (Suc (Suc Zero)) 0 (matrix OLe)) C.graph ≡ False
  no-weak-return = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked copy visit N z s numeral
    extScope extendSizeEnvR lookupSizeEnv rScopeVars
  @0 automatic : FI.Data (TApp (TDef visit) (numeral 3))
  automatic = extract (maybe (Left "closed call not recognized") Right
    (C.invoke certified visit (numeral 3))) tt

  @0 unsupported-input : C.invoke certified copy (TDef visit) ≡ Nothing
  unsupported-input = refl
