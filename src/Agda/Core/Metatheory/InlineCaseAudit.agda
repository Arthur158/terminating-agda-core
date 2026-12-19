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

module Agda.Core.Metatheory.InlineCaseAudit where


-- toggle b zero = b
-- toggle b (s n) = toggle (case b of off → on, on → off) n
-- The first domain computes to Bit by a let reduction.
private
  set0 = RSTyp RLZero
  bit = REl set0 (RData 0 [] [])
  computed = REl set0 (RLet (RData 0 [] []) (RVar 0))
  nat = REl set0 (RData 1 [] [])
  ty = REl set0 (RPi QOmega computed (REl set0 (RPi QOmega nat bit)))
  flipBit = RCase 0 (RVar 2)
    (RBBranch 0 (RDataCon 0 1 []) ∷ RBBranch 1 (RDataCon 0 0 []) ∷ []) bit
  body = RCase 1 (RAnn (RVar 0) nat)
    (RBBranch 0 (RVar 1) ∷ RBBranch 1 (RApp (RApp (RDef 0) flipBit) (RVar 0)) ∷ []) bit
  rs = MkRawSignature
    (MkRawDefEntry "toggle" QOmega ty (RFunctionDef (RLam (RLam body))) ∷ [])
    (MkRawDataEntry "Bit" set0 [] []
       (MkRawConEntry "off" [] [] ∷ MkRawConEntry "on" [] [] ∷ []) ∷
     MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []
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


  @0 toggle : NameIn defScope
  toggle = ⟨ "toggle" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 B N : NameData
  B = ⟨ "Bit" ⟩ (Zero ⟨ IsZero refl ⟩)
  N = ⟨ "N" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 off on : NameDataCon B
  off = ⟨ "off" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  on = ⟨ "on" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
module @0 D = C.B.D

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked toggle B N off on z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run

  @0 certified : C.Total
  certified = extract (maybe (Left "mixed group not recognized") Right C.certify) tt

  @0 boolean : Bool → Term mempty
  boolean False = TDataCon {d = B} off TSNil
  boolean True = TDataCon {d = B} on TSNil

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 bit-ok : ∀ b → D.Tree (Just B) (boolean b) 0
  bit-ok False = D.node EvCDataCon D.nil
  bit-ok True = D.node EvCDataCon D.nil

  @0 nat-ok : ∀ n → D.Tree (Just N) (numeral n) n
  nat-ok zero = D.node EvCDataCon D.nil
  nat-ok (suc n) = D.node EvCDataCon (D.cons (nat-ok n) D.nil)

  @0 computed-domain : D.slot toggle Zero ≡ Just B
  computed-domain = refl

  @0 total : ∀ b n → FI.Data (TApp (TApp (TDef toggle) (boolean b)) (numeral n))
  total b n = certified toggle (boolean b ∷ numeral n ∷ [])
    (C.B.cons (0 , bit-ok b) (C.B.cons (n , nat-ok n) C.B.nil))

  @0 chooseBit : Term mempty → Term mempty → Term mempty
  chooseBit scr other = TCase {x = "return"} B (sing []) scr
    (BsCons (BBranch (sing off) (sing []) (boolean True))
      (BsCons (BBranch (sing on) (sing []) other) BsNil))
    (El (STyp TLZero) (TData B TSNil TSNil))

  @0 nested : Term mempty
  nested = chooseBit (chooseBit (boolean False) (boolean False)) (boolean False)

  @0 automatic : FI.Data (TApp (TApp (TDef toggle) nested) (numeral 2))
  automatic = extract (maybe (Left "nested case not recognized") Right
    (C.invoke certified toggle (nested ∷ numeral 2 ∷ []))) tt

  -- The second arm is skipped at run time, but must still be checked.
  @0 bad-arm : D.inspect D.none (Just B) (chooseBit (boolean False) (numeral 0)) ≡ Nothing
  bad-arm = refl

  @0 bad-scrutinee : D.inspect D.none (Just B) (chooseBit (numeral 0) (boolean True)) ≡ Nothing
  bad-scrutinee = refl

  @0 beta-type : Type mempty
  beta-type = El (STyp TLZero) (TApp (TLam "A" (TVar (⟨ "A" ⟩ inHere))) (TData B TSNil TSNil))

  @0 beta-head : D.Head beta-type B
  beta-head = D.tag-sound beta-type refl

  @0 blocked : D.tag (El (STyp TLZero) (TVar {α = mempty ▸ "A"} (⟨ "A" ⟩ inHere))) ≡ Nothing
  blocked = refl

@0 eventually : ∀ b n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (TApp (TApp (TDef toggle) (boolean b)) (numeral n)) ≡ Just (total b n)
eventually b n = H.cost (snd (total b n)) , λ fl le → H.complete (snd (total b n)) le
