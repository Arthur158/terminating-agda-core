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
import Agda.Core.Metatheory.SpineTermination as U

module Agda.Core.Metatheory.SpineTerminationAudit where

-- send n = step n n
-- step x zero = base             step x (s y) = send y
-- rotate x y zero = x           rotate x y (s z) = rotate z x y
-- base = zero
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  unary = REl set0 (RPi QOmega nat nat)
  binary = REl set0 (RPi QOmega nat unary)
  ternary = REl set0 (RPi QOmega nat binary)
  program : Nat → RawSignature
  program i = MkRawSignature
    (MkRawDefEntry "send" QOmega unary (RFunctionDef
       (RLam (RApp (RApp (RDef 1) (RVar 0)) (RVar 0)))) ∷
     MkRawDefEntry "step" QOmega binary (RFunctionDef (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RDef 3) ∷ RBBranch 1 (RApp (RDef 0) (RVar 0)) ∷ []) nat)))) ∷
     MkRawDefEntry "rotate" QOmega ternary (RFunctionDef (RLam (RLam (RLam (RCase 0 (RVar 0)
       (RBBranch 0 (RVar 2) ∷
        RBBranch 1 (RApp (RApp (RApp (RDef 2) (RVar i)) (RVar 3)) (RVar 2)) ∷ []) nat))))) ∷
     MkRawDefEntry "base" QOmega nat (RFunctionDef (RDataCon 0 0 [])) ∷ [])
    (MkRawDataEntry "N" set0 [] []
      (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []
  rs = program 0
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
  checked = snd (extract (checkRawSignature (fuel 32)) tt)

  @0 accepted : checkRawSignature (fuel 32) ≡ Right (sig , checked)
  accepted = refl

  @0 send step rotate base : NameIn defScope
  send = ⟨ "send" ⟩ (Zero ⟨ IsZero refl ⟩)
  step = ⟨ "step" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  rotate = ⟨ "rotate" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)
  base = ⟨ "base" ⟩ (Suc (Suc (Suc Zero)) ⟨ IsSuc (IsSuc (IsSuc (IsZero refl))) ⟩)

  @0 N : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = M.Whole {{sig}} N (fuel 32) checked accepted
module @0 AllFns = C.B
module @0 Graph = C.C
module @0 Partial = M.Group.Checked {{sig}} N (send ∷ step ∷ rotate ∷ []) (fuel 32) checked accepted

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked send step rotate base N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 certified : C.Total
  certified = extract (maybe (Left "group not recognized") Right C.certify) tt

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 input : ∀ n → AllFns.D.Tree (numeral n) n
  input zero = AllFns.D.node EvCDataCon AllFns.D.nil
  input (suc n) = AllFns.D.node EvCDataCon (AllFns.D.cons (input n) AllFns.D.nil)

  @0 send-total : ∀ n → FI.Data (TApp (TDef send) (numeral n))
  send-total n = certified send (numeral n ∷ [])
    (AllFns.cons (n , input n) AllFns.nil)

  @0 step-total : ∀ m n → FI.Data (TApp (TApp (TDef step) (numeral m)) (numeral n))
  step-total m n = certified step (numeral m ∷ numeral n ∷ [])
    (AllFns.cons (m , input m) (AllFns.cons (n , input n) AllFns.nil))

  @0 triple : Nat → Nat → Nat → Term mempty
  triple l m n = TApp (TApp (TApp (TDef rotate) (numeral l)) (numeral m)) (numeral n)

  @0 rotate-total : ∀ l m n → FI.Data (triple l m n)
  rotate-total l m n = certified rotate (numeral l ∷ numeral m ∷ numeral n ∷ [])
    (AllFns.cons (l , input l) (AllFns.cons (m , input m) (AllFns.cons (n , input n) AllFns.nil)))

  @0 base-total : FI.Data (TDef base)
  base-total = certified base [] AllFns.nil

  @0 short : C.invoke certified step (numeral 1 ∷ []) ≡ Nothing
  short = refl

  @0 long : C.invoke certified send (numeral 1 ∷ numeral 2 ∷ []) ≡ Nothing
  long = refl

  @0 closed : FI.Data (triple 1 2 3)
  closed = extract (maybe (Left "closed call not recognized") Right
    (C.invoke certified rotate (numeral 1 ∷ numeral 2 ∷ numeral 3 ∷ []))) tt

@0 eventually : ∀ l m n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (triple l m n) ≡ Just (rotate-total l m n)
eventually l m n = H.cost (snd (rotate-total l m n)) , λ fl le → H.complete (snd (rotate-total l m n)) le

private
  open module @0 Bad = SC.Scoped (program 1) using ()

opaque
  unfolding ScopeThings RScope Bad.ScopeCheckThings
  @0 rejected : Bad.checkRawSignature (fuel 32) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  rejected = refl

opaque
  unfolding ScopeThings RScope ScopeCheckThings sig checked send step rotate base N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars

  @0 forward-edge : edgeInBool (MkCallEdge 0 (Suc (Suc Zero)) 1
    ((OLe ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ (OUn ∷ OLe ∷ []) ∷ [])) Graph.graph ≡ True
  forward-edge = refl

  @0 return-edge : edgeInBool (MkCallEdge 1 (Suc (Suc (Suc Zero))) 0
    ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ [])) Graph.graph ≡ True
  return-edge = refl

  @0 missing-base : Partial.certify ≡ Nothing
  missing-base = refl

  @0 width : Index
  width = Suc (Suc (Suc (Suc Zero)))

  @0 rotation : CallMat
  rotation = (OLe ∷ OUn ∷ OUn ∷ OUn ∷ []) ∷
             (OUn ∷ OUn ∷ OUn ∷ OLt ∷ []) ∷
             (OUn ∷ OLe ∷ OUn ∷ OUn ∷ []) ∷
             (OUn ∷ OUn ∷ OLe ∷ OUn ∷ []) ∷ []

  @0 rotated : edgeInBool (MkCallEdge 2 width 2 rotation) Graph.graph ≡ True
  rotated = refl

  @0 two : CallMat
  two = mulMat width rotation rotation

  @0 three : CallMat
  three = mulMat width rotation two

  @0 no-single : hasStrictDiag rotation ≡ False
  no-single = refl

  @0 no-double : hasStrictDiag two ≡ False
  no-double = refl

  @0 after-three : hasStrictDiag three ≡ True
  after-three = refl

  @0 composed : edgeInBool (MkCallEdge 2 width 2 three) Graph.graph ≡ True
  composed = refl
