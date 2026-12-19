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
import Agda.Core.Metatheory.ResultTermination as U
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.NestedCallAudit where


-- nest x zero = x
-- nest x (s n) = nest (s (nest x n)) n
-- The first argument grows. Each call separately consumes the predecessor
-- in position two. Using index 1 instead of 0 retains the whole successor.
private
  @0 scope : Scope Name
  scope = (mempty ▸ "x") ▸ "n"

  set0 = RSTyp RLZero
  nat = REl set0 (RData 1 [] [])
  ty = REl set0 (RPi QOmega nat (REl set0 (RPi QOmega nat nat)))
  again : RawTerm → Nat → RawTerm
  again x i = RApp (RApp (RDef 0) x) (RVar i)
  body : Nat → Nat → RawTerm
  body i j = RCase 1 (RVar 0)
    (RBBranch 0 (RVar 1) ∷
     RBBranch 1 (again (RDataCon 1 1 (again (RVar 2) i ∷ [])) j) ∷ []) nat
  program : Nat → Nat → RawSignature
  program i j = MkRawSignature
    (MkRawDefEntry "nest" QOmega ty (RFunctionDef (RLam (RLam (body i j)))) ∷ [])
    (MkRawDataEntry "Bit" set0 [] []
       (MkRawConEntry "off" [] [] ∷ MkRawConEntry "on" [] [] ∷ []) ∷
     MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []
  rs = program 0 0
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


  @0 nest : NameIn defScope
  nest = ⟨ "nest" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 B N : NameData
  B = ⟨ "Bit" ⟩ (Zero ⟨ IsZero refl ⟩)
  N = ⟨ "N" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
module @0 D = C.D
module @0 I = C.In nest

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked nest B N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    I.inspect I.children I.arms I.arguments C.closed C.closed-args C.closed-fields

  @0 certified : C.Total
  certified = extract (maybe (Left "nested recursion not recognized") Right C.certify) tt

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 nat-ok : ∀ n → D.Tree (Just N) (numeral n) n
  nat-ok zero = D.node EvCDataCon D.nil
  nat-ok (suc n) = D.node EvCDataCon (D.cons (nat-ok n) D.nil)

  @0 call : Nat → Nat → Term mempty
  call x n = TApp (TApp (TDef nest) (numeral x)) (numeral n)

  @0 result-family : C.family nest ≡ Just N
  result-family = refl

  @0 total : ∀ x n → D.Value (Just N) (call x n)
  total x n = certified nest (numeral x ∷ numeral n ∷ [])
    (C.B.cons (x , nat-ok x) (C.B.cons (n , nat-ok n) C.B.nil))

  @0 automatic : D.Value (Just N) (call 2 3)
  automatic = extract (maybe (Left "closed input failed") Right
    (C.invoke certified nest (numeral 2 ∷ numeral 3 ∷ []))) tt

  @0 wrapped : Term mempty
  wrapped = TDataCon {d = N} s (TSCons (call 1 2) TSNil)

  @0 composed : D.Value (Just N) (TApp (TApp (TDef nest) wrapped) (call 0 1))
  composed = extract (maybe (Left "nested input failed") Right
    (C.invoke certified nest (wrapped ∷ call 0 1 ∷ []))) tt

  @0 wrong-family : C.closed certified (fuel 24) (Just B) (call 0 1) ≡ Nothing
  wrong-family = refl

  @0 short-inner : C.invoke certified nest
    (TApp (TDef nest) (numeral 1) ∷ numeral 0 ∷ []) ≡ Nothing
  short-inner = refl

  @0 finite-only : C.W.Total
  finite-only = C.forget certified

  -- Hold the arguments, frame and exact graph edge fixed while
  -- changing only the requested result datatype.
  @0 tags : D.Env scope
  tags = D.add (Just N) (D.add (Just N) D.none)

  @0 rows : SizeEnv scope
  rows = SEExtend (OUn ∷ OLt ∷ []) (SEExtend (OLe ∷ OUn ∷ []) SEEmpty)

  @0 inner : Term scope
  inner = TApp (TApp (TDef nest) (TVar (⟨ "x" ⟩ (inThere inHere)))) (TVar (⟨ "n" ⟩ inHere))

  @0 good-result : I.Plan tags rows [] (Just N) inner
  good-result = extract (maybe (Left "inner edge missing") Right
    (I.inspect (fuel 24) U.argument tags rows [] (Just N) inner)) tt

  @0 bad-result : I.inspect (fuel 24) U.argument tags rows [] (Just B) inner ≡ Nothing
  bad-result = refl

  @0 inner-edge : edgeInBool (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
    ((OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OLe ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ [])) C.W.C.graph ≡ True
  inner-edge = refl

  @0 outer-edge : edgeInBool (MkCallEdge 0 (Suc (Suc (Suc Zero))) 0
    ((OLe ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OUn ∷ []) ∷ (OUn ∷ OUn ∷ OLt ∷ []) ∷ [])) C.W.C.graph ≡ True
  outer-edge = refl

@0 eventual : ∀ x n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (call x n) ≡ Just (fst (total x n) , D.finite (snd (total x n)))
eventual x n = H.cost (D.finite (snd (total x n))) , λ fl le → H.complete (D.finite (snd (total x n))) le

private
  open module @0 BadInner = SC.Scoped (program 1 0) using ()
  open module @0 BadOuter = SC.Scoped (program 0 1) using ()

opaque
  unfolding ScopeThings RScope BadInner.ScopeCheckThings BadOuter.ScopeCheckThings
  @0 inner-loop : BadInner.checkRawSignature (fuel 24) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  inner-loop = refl

  @0 outer-loop : BadOuter.checkRawSignature (fuel 24) ≡
    Left "termination check failed: non-terminating recursive call cycle detected"
  outer-loop = refl
