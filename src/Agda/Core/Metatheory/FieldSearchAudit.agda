{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; ok)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.TreeFieldSearch
open import Agda.Core.Metatheory.ConsumerTrace using (observe; sound)
import Agda.Core.Metatheory.NumericFieldArguments as A
import Agda.Core.Metatheory.BranchingRankAudit as T
import Agda.Core.Metatheory.ComputedFieldAudit as C

module Agda.Core.Metatheory.FieldSearchAudit where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.grow
    T.run T.runTree T.limit T.lim T.N T.Tree T.z T.s T.numeral T.leaf-tree T.leafC
    A.literal A.N.extend A.N.empty A.N.enter
    T.root analyze node T.stepC C.dispatch C.options C.tag C.constant C.motive C.alias

  @0 wrap : Term mempty → Term mempty
  wrap f = TLet "g" f (TVar (⟨ "g" ⟩ inHere))

  @0 nested : Nat → Term mempty
  nested k = wrap (C.dispatch (C.tag 1) C.constant
    (C.dispatch (C.tag k) C.constant C.alias))

  @0 answer : Nat → Term mempty → Nat → Maybe Nat
  answer d f n with certify (fuel 48) (fuel 8) d f n
  ... | Nothing = Nothing
  ... | Just (_ , h , _) = Just (h n)

  @0 short : answer 3 (nested 0) 7 ≡ Just 0
  short = refl

  @0 long : answer 4 (nested 1) 7 ≡ Just 7
  long = refl

  @0 too-shallow : Find.infer (fuel 8) 3 (nested 1) ≡ Nothing
  too-shallow = refl

  @0 too-little-fuel : Find.infer (fuel 1) 4 (nested 1) ≡ Nothing
  too-little-fuel = refl

  @0 malformed : Term mempty
  malformed = C.dispatch (C.tag 0) T.grow TLZero

  @0 reachable : Find.Found (fuel 8) 1 malformed
  reachable = _ , refl

  @0 rejected : certify (fuel 48) (fuel 8) 1 malformed 7 ≡ Nothing
  rejected = refl

  -- A beta redex with an annotated identity function.
  @0 identity-field : Term mempty
  identity-field = TAnn (TLam "g" (TVar (⟨ "g" ⟩ inHere)))
    (El levelSort (TPi QOmega "g" C.motive C.motive))

  @0 applied : answer 5 (TApp identity-field (nested 1)) 3 ≡ Just 3
  applied = refl

  @0 renamed : Term mempty
  renamed = TLam "other" (weakenTerm (subBindDrop subRefl) T.leaf-tree)

  @0 annotated : answer 1 (TAnn renamed C.motive) 5 ≡ Just 0
  annotated = refl

  -- A typable function whose body would need reasoning under a binder.
  @0 eta : Term mempty
  eta = TLam "n" (TApp (weakenTerm (subBindDrop subRefl) T.grow)
    (TVar (⟨ "n" ⟩ inHere)))

  @0 typable : ok (runTCM (checkType CtxEmpty (T.run (T.limit eta) 3) levelType)
    (MkTCEnv (sing sig) (fuel 48)))
  typable = tt

  @0 expanded : answer 0 eta 3 ≡ Just 3
  expanded = refl

  @0 plus-two : Term mempty
  plus-two = TLam "n" (node (node (TApp (weakenTerm (subBindDrop subRefl) T.grow)
    (TVar (⟨ "n" ⟩ inHere)))))

  @0 shifted : answer 2 (wrap (C.dispatch (C.tag 1) renamed plus-two)) 3 ≡ Just 5
  shifted = refl

  @0 fixed : answer 0 (TLam "n" (node (node (weakenTerm (subBindDrop subRefl) T.leaf-tree)))) 3 ≡ Just 2
  fixed = refl

  @0 ignored : Term mempty
  ignored = TLam "n" (weakenTerm (subBindDrop subRefl) (TApp T.grow (T.numeral 1)))

  @0 valid : ok (runTCM (checkType CtxEmpty (T.run (T.limit ignored) 3) levelType)
    (MkTCEnv (sing sig) (fuel 48)))
  valid = tt

  @0 constant-one : answer 0 ignored 3 ≡ Just 1
  constant-one = refl

  @0 arg : Term (mempty ▸ "n")
  arg = TVar (⟨ "n" ⟩ inHere)

  @0 field-of : Term (mempty ▸ "n") → Term mempty
  field-of a = TLam "n" (TApp (weakenTerm (subBindDrop subRefl) T.grow) a)

  @0 succ-term : ∀ {@0 α} → Term α → Term α
  succ-term a = TDataCon {d = T.N} T.s (TSCons a TSNil)

  @0 delayed : Term mempty
  delayed = field-of (succ-term (TLet "k" (TAnn (succ-term arg)
    (El levelSort (TData T.N TSNil TSNil))) (TVar (⟨ "k" ⟩ inHere))))

  @0 suspended : answer 0 delayed 3 ≡ Just 5
  suspended = refl

  @0 predecessor : Term (mempty ▸ "n") → Term (mempty ▸ "n")
  predecessor a = TCase {x = "i"} T.N (sing []) a
    (BsCons (BBranch (sing T.z) (sing []) (TDataCon {d = T.N} T.z TSNil))
      (BsCons (BBranch (sing T.s) (sing (Erased "f" ∷ [])) (TVar (⟨ "f" ⟩ inHere))) BsNil))
    (El levelSort (TData T.N TSNil TSNil))

  @0 drop-two : Term mempty
  drop-two = field-of (predecessor (predecessor arg))

  @0 saturates : answer 0 drop-two 1 ≡ Just 0
  saturates = refl

  @0 peels : answer 0 drop-two 5 ≡ Just 3
  peels = refl

  @0 unsupported : Find.infer (fuel 8) 5 (field-of TLZero) ≡ Nothing
  unsupported = refl

  -- The search computes one certificate for the function. Its evaluation
  -- theorem is uniform in the selector, including both boundary cases.
  @0 found : Find.Found (fuel 0) 0 drop-two
  found = _ , refl

  @0 shrink : Nat → Nat
  shrink zero = zero
  shrink (suc zero) = zero
  shrink (suc (suc n)) = n

  @0 all-inputs : ∀ n → T.Exact (T.run (T.limit drop-two) n) (shrink n)
  all-inputs zero = sound (observe (snd (fst found)) zero)
  all-inputs (suc zero) = sound (observe (snd (fst found)) 1)
  -- Rewind inspects the final predecessor constructor to replay its head.
  all-inputs (suc (suc zero)) = sound (observe (snd (fst found)) 2)
  all-inputs (suc (suc (suc n))) = sound (observe (snd (fst found)) (suc (suc (suc n))))
