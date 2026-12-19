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
import Agda.Core.Metatheory.CheckedCalls as CC
import Agda.Core.Metatheory.ResultTermination as U
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.LetCallAudit where


-- walk x zero = x
-- walk x (s n) = let y = walk x n in walk (s y) n
-- Inside the let body the predecessor moves from index 0 to index 1.
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 1 [] [])
  ty = REl set0 (RPi QOmega nat (REl set0 (RPi QOmega nat nat)))
  again : RawTerm → Nat → RawTerm
  again x i = RApp (RApp (RDef 0) x) (RVar i)
  body : Nat → Nat → RawTerm
  body i j = RCase 1 (RVar 0)
    (RBBranch 0 (RVar 1) ∷
     RBBranch 1 (RLet (again (RVar 2) i) (again (RDataCon 1 1 (RVar 0 ∷ [])) (suc j))) ∷ []) nat
  program : Nat → Nat → RawSignature
  program i j = MkRawSignature
    (MkRawDefEntry "walk" QOmega ty (RFunctionDef (RLam (RLam (body i j)))) ∷ [])
    (MkRawDataEntry "Bit" set0 [] []
       (MkRawConEntry "off" [] [] ∷ MkRawConEntry "on" [] [] ∷ []) ∷
     MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []

rs : RawSignature
rs = program 0 0

private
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

  @0 B N : NameData
  B = ⟨ "Bit" ⟩ (Zero ⟨ IsZero refl ⟩)
  N = ⟨ "N" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 z s : NameDataCon N
  z = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  s = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = M.Whole {{sig}} (fuel 24) checked accepted
module @0 D = C.D
module @0 I = C.In walk

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked walk B N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    I.inspect I.children I.arms I.arguments C.closed C.closed-args C.closed-fields

  @0 certified : C.Total
  certified = extract (maybe (Left "walked recursion not recognized") Right C.certify) tt

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = N} z TSNil
  numeral (suc n) = TDataCon {d = N} s (TSCons (numeral n) TSNil)

  @0 nat-ok : ∀ n → D.Tree (Just N) (numeral n) n
  nat-ok zero = D.node EvCDataCon D.nil
  nat-ok (suc n) = D.node EvCDataCon (D.cons (nat-ok n) D.nil)

  @0 call : Nat → Nat → Term mempty
  call x n = TApp (TApp (TDef walk) (numeral x)) (numeral n)

  @0 result-family : C.family walk ≡ Just N
  result-family = refl

  @0 total : ∀ x n → D.Value (Just N) (call x n)
  total x n = certified walk (numeral x ∷ numeral n ∷ [])
    (C.B.cons (x , nat-ok x) (C.B.cons (n , nat-ok n) C.B.nil))

  @0 automatic : D.Value (Just N) (call 2 3)
  automatic = extract (maybe (Left "closed input failed") Right
    (C.invoke certified walk (numeral 2 ∷ numeral 3 ∷ []))) tt


  @0 external : Term mempty
  external = TLet "y" (call 1 2)
    (TApp (TApp (TDef walk) (TVar (⟨ "y" ⟩ inHere))) (TVar (⟨ "y" ⟩ inHere)))

  @0 reuse : D.Value (Just N) external
  reuse = extract (maybe (Left "closed let rejected") Right
    (C.closed certified (fuel 24) (Just N) external)) tt

  @0 bad-result : C.closed certified (fuel 24) (Just B) external ≡ Nothing
  bad-result = refl

  @0 unused-partial : C.closed certified (fuel 24) (Just N)
    (TLet "y" (TApp (TDef walk) (numeral 0)) (weakenTerm subEmpty (numeral 0))) ≡ Nothing
  unused-partial = refl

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

-- Exercise the ordinary head check on walk x n in the predecessor branch.
-- Only the two variables go through the argument recognizer.
module @0 Bridge = CC.FromCheck rs {{sig}} (fuel 24) checked accepted walk

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked walk N
    lookupSizeEnv D.lookupTag D.infer D.inspect TS.run I.inspect I.arguments
  private
    @0 scope : Scope Name
    scope = [] ▸ "x" ▸ "n"
    @0 sizes : SizeEnv scope
    sizes = SEExtend (OUn ∷ OLt ∷ []) (SEExtend (OLe ∷ OUn ∷ []) SEEmpty)
    @0 tags : D.Env scope
    tags = D.add (Just N) (D.add (Just N) D.none)
    @0 x n : Term scope
    x = TVar (⟨ "x" ⟩ inThere inHere)
    n = TVar (⟨ "n" ⟩ inHere)

  @0 checked-inner : I.Plan tags sizes [] (Just N) (TApp (TApp (TDef walk) x) n)
  checked-inner = Bridge.plan (fuel 12) (fuel 24) M.argument {tags}
    sizes [] (TApp (TApp (TDef walk) x) n) walk (x ∷ n ∷ []) refl _ refl refl
    (extract (maybe (Left "variables rejected") Right
      (I.arguments (fuel 12) tags sizes [] walk Zero I.ar (x ∷ n ∷ []))) tt)
