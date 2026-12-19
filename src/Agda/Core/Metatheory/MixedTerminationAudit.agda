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
import Agda.Core.Metatheory.MixedTermination as U
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.MixedTerminationAudit where


-- walk flag n [] = n
-- walk off n (h ∷ t) = walk h (s n) t
-- walk on n (h ∷ t) = n
private
  set0 = RSTyp RLZero
  bit = REl set0 (RData 0 [] [])
  nat = REl set0 (RData 1 [] [])
  bits = REl set0 (RData 2 [] [])
  ty = REl set0 (RPi QOmega bit (REl set0 (RPi QOmega nat (REl set0 (RPi QOmega bits nat)))))
  again : RawTerm → RawTerm → RawTerm → RawTerm
  again b n l = RApp (RApp (RApp (RDef 0) b) n) l
  flag = RCase 0 (RVar 4)
    (RBBranch 0 (again (RVar 1) (RDataCon 1 1 (RVar 3 ∷ [])) (RVar 0)) ∷ RBBranch 1 (RVar 3) ∷ []) nat
  body = RCase 2 (RVar 0) (RBBranch 0 (RVar 1) ∷ RBBranch 1 flag ∷ []) nat
  rs = MkRawSignature
    (MkRawDefEntry "walk" QOmega ty (RFunctionDef (RLam (RLam (RLam body)))) ∷ [])
    (MkRawDataEntry "Bit" set0 [] []
       (MkRawConEntry "off" [] [] ∷ MkRawConEntry "on" [] [] ∷ []) ∷
     MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "Bits" set0 [] []
       (MkRawConEntry "empty" [] [] ∷
        MkRawConEntry "more" ((QOmega , bit) ∷ (QOmega , bits) ∷ []) [] ∷ []) ∷ []) []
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


  @0 walk : NameIn defScope
  walk = ⟨ "walk" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 B N L : NameData
  B = ⟨ "Bit" ⟩ (Zero ⟨ IsZero refl ⟩)
  N = ⟨ "N" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)
  L = ⟨ "Bits" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

  @0 off on : NameDataCon B
  off = ⟨ "off" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  on = ⟨ "on" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 empty′ more : NameDataCon L
  empty′ = ⟨ "empty" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  more = ⟨ "more" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
module @0 D = C.B.D

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked walk B N L off on z s empty′ more
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run

  @0 certified : C.Total
  certified = extract (maybe (Left "mixed group not recognized") Right C.certify) tt

  @0 boolean : Bool → Term mempty
  boolean False = TDataCon {d = B} off TSNil
  boolean True = TDataCon {d = B} on TSNil

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 prepend : Term mempty → Term mempty → Term mempty
  prepend h t = TDataCon {d = L} more (TSCons h (TSCons t TSNil))

  @0 list : List Bool → Term mempty
  list [] = TDataCon {d = L} empty′ TSNil
  list (b ∷ bs) = prepend (boolean b) (list bs)

  @0 bit-ok : ∀ b → D.Tree (Just B) (boolean b) 0
  bit-ok False = D.node EvCDataCon D.nil
  bit-ok True = D.node EvCDataCon D.nil

  @0 nat-ok : ∀ n → D.Tree (Just N) (numeral n) n
  nat-ok zero = D.node EvCDataCon D.nil
  nat-ok (suc n) = D.node EvCDataCon (D.cons (nat-ok n) D.nil)

  @0 list-ok : ∀ bs → D.Value (Just L) (list bs)
  list-ok [] = 0 , D.node EvCDataCon D.nil
  list-ok (b ∷ bs) with list-ok bs
  ... | k , p = _ , D.node EvCDataCon (D.cons (bit-ok b) (D.cons p D.nil))

  @0 call : Bool → Nat → List Bool → Term mempty
  call b n bs = TApp (TApp (TApp (TDef walk) (boolean b)) (numeral n)) (list bs)

  @0 total : ∀ b n bs → FI.Data (call b n bs)
  total b n bs = certified walk (boolean b ∷ numeral n ∷ list bs ∷ [])
    (C.B.cons (0 , bit-ok b) (C.B.cons (n , nat-ok n) (C.B.cons (list-ok bs) C.B.nil)))

  @0 automatic : FI.Data (call False 2 (True ∷ False ∷ []))
  automatic = extract (maybe (Left "mixed arguments not recognized") Right
    (C.invoke certified walk (boolean False ∷ numeral 2 ∷ list (True ∷ False ∷ []) ∷ []))) tt

  @0 swapped : C.invoke certified walk (numeral 0 ∷ boolean False ∷ list [] ∷ []) ≡ Nothing
  swapped = refl

  @0 wrong-head : C.invoke certified walk
    (boolean True ∷ numeral 1 ∷ prepend (numeral 0) (list []) ∷ []) ≡ Nothing
  wrong-head = refl

  @0 wrong-tail : C.invoke certified walk
    (boolean True ∷ numeral 1 ∷ prepend (boolean True) (boolean False) ∷ []) ≡ Nothing
  wrong-tail = refl

  -- Check a variable at the actual recursive argument boundary. A
  -- natural in the flag position must fail before matrix lookup.
  @0 wrong-parameter : C.B.arguments
    (D.add {x = "t"} (Just L) (D.add {x = "h"} (Just B) (D.add {x = "n"} (Just N) D.none)))
    walk Zero (Suc (Suc (Suc Zero)))
    (TVar (⟨ "n" ⟩ (inThere (inThere inHere))) ∷ TVar (⟨ "h" ⟩ (inThere inHere)) ∷
      TVar (⟨ "t" ⟩ inHere) ∷ []) ≡ Nothing
  wrong-parameter = refl

@0 eventually : ∀ b n bs → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (call b n bs) ≡ Just (total b n bs)
eventually b n bs = H.cost (snd (total b n bs)) , λ fl le → H.complete (snd (total b n bs)) le
