{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.BranchingRankAudit using
  (audit-globals; sig; N; z; s; numeral; grow; root)
open import Agda.Core.Metatheory.CoreMetatheory using (SatMat; VecVal)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon; EvalC)
open import Agda.Core.Metatheory.SpineReplay using (backward)
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.SpineAudit as Spine
open import Agda.Core.Metatheory.ArgumentAudit using (local; n; y; env; θ)

module Agda.Core.Metatheory.ConstructorRankAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

  @0 ε : Scope Name
  ε = mempty

  @0 one : Index
  one = Suc Zero

  @0 caller : VecVal
  caller _ = 2

module @0 B = H.Replay caller [] 0 one
module @0 Auto = B.Auto (fuel 3)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral grow root
    local n y env θ rScopeVars extendSizeEnvR extScope lookupSizeEnv
    Spine.plain Spine.annotated Spine.check Spine.example Spine.nat Spine.first

  @0 tree : ∀ k → H.Finite (numeral k) k
  tree zero = H.node EvCDataCon H.nil
  tree (suc k) = H.node EvCDataCon (H.cons (tree k) H.nil)

  @0 too-shallow : H.scan (fuel 2) (numeral 2) ≡ Nothing
  too-shallow = refl

  @0 exact : H.scan (fuel 3) (numeral 2) ≡ Just (2 , tree 2)
  exact = refl

  @0 higher-order : H.scan (fuel 6) root ≡ Nothing
  higher-order = refl

  @0 valid : H.O.Env caller env θ
  valid = H.O.extend
    (H.O.extend (H.O.extend H.O.empty (H.O.input Zero one (H.bare (tree 2) [])))
      (H.O.subterm {a = 2} (unitRow Zero one) (≤ℕ-refl , tt)
        (fst (H.smaller EvCDataCon (tree 2)))))
    (H.O.subterm {a = 1} (descRow (unitRow Zero one)) (≤ℕ-refl , tt)
      (fst (H.smaller EvCDataCon (tree 1))))

  @0 plain : EvalC (substTerm θ Spine.plain) (numeral 2)
  plain = backward (B.R.F.Exit.equivalent
    (Auto.replay (extract (Spine.check Spine.plain) tt) θ valid
      ((tt , tt , tt) , tt , tt))) EvCDataCon

  @0 annotated : EvalC (substTerm θ Spine.annotated) (numeral 2)
  annotated = backward (B.R.F.Exit.equivalent
    (Auto.replay (extract (Spine.check Spine.annotated) tt) θ valid
      ((tt , tt , tt) , (tt , λ xs b → H.transfer Agda.Core.Metatheory.SpineReplay.annotation xs b) ,
        tt , tt))) EvCDataCon


  -- Split 2 twice, then match the remaining zero. The first three
  -- arguments reconstruct 0, 1 and 2. The last grows beyond the input.
  @0 context : Scope Name
  context = ε ▸ "n" ▸ "f" ▸ "f"

  @0 original : NameIn context
  original = ⟨ "n" ⟩ (Suc (Suc Zero) ⟨ IsSuc (IsSuc (IsZero refl)) ⟩)

  @0 succ′ : Term context → Term context
  succ′ t = TDataCon {d = N} s (TSCons t TSNil)

  @0 args : List (Term context)
  args = let a = TDataCon {d = N} z TSNil
         in a ∷ succ′ a ∷ succ′ (succ′ a) ∷ succ′ (TVar original) ∷ []

  @0 row : Order → SizeRow
  row o = OUn ∷ o ∷ []

  @0 expected : CallMat
  expected = (OLe ∷ OUn ∷ []) ∷ row OLt ∷ row OLt ∷ row OLe ∷ row OUn ∷ row OUn ∷ []

  @0 result : Maybe (Σ[ w ∈ VecVal ] SatMat expected w caller)
  result =
    let f0 = H.At.parameter one SEEmpty [] SNil caller (H.empty caller) {x = "n"} Zero (numeral 2) (tree 2)
        f1 = H.At.split one _ _ _ caller f0 N s (sing (Erased "f" ∷ []))
          (TSCons (numeral 1) TSNil) (⟨ "n" ⟩ inHere) EvCDataCon (H.cons (tree 1) H.nil)
        f2 = H.At.split one _ _ _ caller f1 N s (sing (Erased "f" ∷ []))
          (TSCons (numeral 0) TSNil) (⟨ "f" ⟩ inHere) EvCDataCon (H.cons (tree 0) H.nil)
        f3 = H.At.split one _ _ _ caller f2 N z (sing []) TSNil
          (⟨ "f" ⟩ inHere) EvCDataCon H.nil
    in H.At.certify one _ _ _ caller f3 (fuel 4) OLe 2 ≤ℕ-refl (Suc (Suc (Suc (Suc one)))) args

  @0 heights : Maybe (Σ[ w ∈ VecVal ] SatMat expected w caller) → List Nat
  heights Nothing = []
  heights (Just (w , _)) = map w (one ∷ Suc one ∷ Suc (Suc one) ∷ Suc (Suc (Suc one)) ∷ [])

  @0 computed : heights result ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
  computed = refl

  -- The structural route works even without a fuel allocation. It
  -- rejects a global call, including one that happens to terminate.
  @0 two : Term mempty
  two = TLet "a" (numeral 1)
    (TApp (TLam "b" (TDataCon {d = N} s (TSCons (TVar (⟨ "b" ⟩ inHere)) TSNil)))
      (TVar (⟨ "a" ⟩ inHere)))

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig N z s numeral grow two FI.extend
  @0 fragment-proof : FI.Fragment two
  fragment-proof = FI.local-bind (FI.con (FI.cons (FI.con FI.nil) FI.nil))
    (FI.app (FI.var (⟨ "a" ⟩ inHere)) (FI.con (FI.cons (FI.var (⟨ "b" ⟩ inHere)) FI.nil)))

  @0 recognized : FI.inspect two ≡ Just fragment-proof
  recognized = refl

  @0 computed-depth : fst (FI.close SNil FI.empty two fragment-proof) ≡ 2
  computed-depth = refl

  @0 global-call : FI.inspect (TApp grow (numeral 1)) ≡ Nothing
  global-call = refl
