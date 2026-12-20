{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
import Agda.Core.Metatheory.OpenResultCalls as Open
import Agda.Core.Metatheory.ResultTermination as R
import Agda.Core.Metatheory.TypedSubstitution as TS

module Agda.Core.Metatheory.OpenResultAudit where

-- last n [] = n
-- last n (m ∷ ms) = last m ms
-- lengthAcc n [] = n
-- lengthAcc n (m ∷ ms) = lengthAcc (s n) ms
private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  ns = REl set0 (RData 1 [] [])
  ty = REl set0 (RPi QOmega nat (REl set0 (RPi QOmega ns nat)))
  body = RCase 1 (RVar 0)
    (RBBranch 0 (RVar 1) ∷ RBBranch 1 (RApp (RApp (RDef 0) (RVar 1)) (RVar 0)) ∷ []) nat

  count-body = RCase 1 (RVar 0)
    (RBBranch 0 (RVar 1) ∷ RBBranch 1
      (RApp (RApp (RDef 1) (RDataCon 0 1 (RVar 3 ∷ []))) (RVar 0)) ∷ []) nat

audit-raw : RawSignature
audit-raw = MkRawSignature
    (MkRawDefEntry "last" QOmega ty (RFunctionDef (RLam (RLam body))) ∷
     MkRawDefEntry "lengthAcc" QOmega ty (RFunctionDef (RLam (RLam count-body))) ∷ [])
    (MkRawDataEntry "N" set0 [] []
       (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷
     MkRawDataEntry "List" set0 [] []
       (MkRawConEntry "nil" [] [] ∷
        MkRawConEntry "cons" ((QOmega , nat) ∷ (QOmega , ns) ∷ []) [] ∷ []) ∷ []) []

private
  open SC.Scoped audit-raw
  instance
    @0 ig : Globals
    ig = buildGlobals audit-raw
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 accepted : checkRawSignature (fuel 24) ≡ Right (sig , checked)
  accepted = refl

  @0 last-name : NameIn defScope
  last-name = ⟨ "last" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 count-name : NameIn defScope
  count-name = ⟨ "lengthAcc" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 N L : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  L = ⟨ "List" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

  @0 nil more : NameDataCon L
  nil = ⟨ "nil" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  more = ⟨ "cons" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)

module @0 C = R.Whole audit-raw {{sig}} (fuel 24) checked accepted
module @0 D = C.D
module @0 I = C.In last-name
module @0 J = C.In count-name

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked last-name count-name N L
    extScope extendSizeEnvR lookupSizeEnv rScopeVars D.lookupTag D.push D.infer D.inspect
    D.check-fields D.check-arms TS.run I.inspect I.children I.arms I.arguments J.inspect J.children J.arms J.arguments

  @0 total : C.Total
  total = extract (maybe (Left "list recursion certificate missing") Right C.certify) tt

module @0 S = Open.Whole.Search audit-raw {{sig}} (fuel 24) checked accepted total

@0 scope : Scope Name
scope = (mempty ▸ "n") ▸ "xs"

@0 tags : D.Env scope
tags = D.add (Just L) (D.add (Just N) D.none)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig last-name N L more nil
    D.lookupTag D.push D.infer D.inspect D.check-fields D.check-arms TS.run
    S.inspect S.arguments S.fields S.arms extScope

  @0 count items : Term scope
  count = TVar (⟨ "n" ⟩ (inThere inHere))
  items = TVar (⟨ "xs" ⟩ inHere)

  @0 invoke : ∀ {@0 α} → Term α → Term α → Term α
  invoke n xs = TApp (TApp (TDef last-name) n) xs

  @0 cons : Term scope → Term scope → Term scope
  cons h t = TDataCon {d = L} more (TSCons h (TSCons t TSNil))

  @0 nested : Term scope
  nested = invoke count (cons (invoke count items) items)

  @0 plan : D.Expr tags (Just N) nested
  plan = extract (maybe (Left "open nested call") Right (S.inspect (fuel 5) tags (Just N) nested)) tt

  @0 swapped : S.inspect (fuel 5) tags (Just N) (invoke items count) ≡ Nothing
  swapped = refl

  @0 partial-call : S.inspect (fuel 5) tags (Just N) (TApp (TDef last-name) count) ≡ Nothing
  partial-call = refl

  @0 excess : S.inspect (fuel 5) tags (Just N) (TApp nested count) ≡ Nothing
  excess = refl

  @0 bad-field : S.inspect (fuel 5) tags (Just N) (invoke count (cons items items)) ≡ Nothing
  bad-field = refl

  @0 bad-result : S.inspect (fuel 5) tags (Just L) nested ≡ Nothing
  bad-result = refl

  @0 case-call : Term scope
  case-call = TCase {x = "i"} L (sing []) items
    (BsCons (BBranch (sing nil) (sing []) count)
      (BsCons (BBranch (sing more) (sing (Erased "f" ∷ Erased "f" ∷ []))
        (invoke (TVar (⟨ "f" ⟩ (inThere inHere))) (TVar (⟨ "f" ⟩ inHere)))) BsNil))
    (El levelSort (TData N TSNil TSNil))

  @0 in-branch : D.Expr tags (Just N) case-call
  in-branch = extract (maybe (Left "case call") Right (S.inspect (fuel 5) tags (Just N) case-call)) tt

  @0 reuse : Term scope
  reuse = TLet "k" nested (invoke (TVar (⟨ "k" ⟩ inHere)) (TVar (⟨ "xs" ⟩ (inThere inHere))))

  @0 in-let : D.Expr tags (Just N) reuse
  in-let = extract (maybe (Left "let call") Right (S.inspect (fuel 6) tags (Just N) reuse)) tt

  @0 inputs : ∀ n xs → D.Value (Just N) n → D.Value (Just L) xs →
    D.Inputs tags ((SNil ▹ "n" ↦ n) ▹ "xs" ↦ xs)
  inputs n xs p q (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = q
  inputs n xs p q (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) = p

@0 all-inputs : ∀ n xs → D.Value (Just N) n → D.Value (Just L) xs →
  D.Value (Just N) (substTerm ((SNil ▹ "n" ↦ n) ▹ "xs" ↦ xs) nested)
all-inputs n xs p q = plan ((SNil ▹ "n" ↦ n) ▹ "xs" ↦ xs) (inputs n xs p q)
