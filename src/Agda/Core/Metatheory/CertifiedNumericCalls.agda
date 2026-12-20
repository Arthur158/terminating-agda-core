{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Metatheory.FiniteCases using (module Family)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvCAppBeta; EvCDefSome; EvCLam; EvCDataCon; EvCCaseBranch)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
import Agda.Core.Metatheory.DeriveCallTable as Derive
import Agda.Core.Metatheory.ReachableIndices as RI

module Agda.Core.Metatheory.CertifiedNumericCalls where

private
  set0 = RSTyp RLZero
  nat = REl set0 (RData 0 [] [])
  arr = REl set0 (RPi QOmega nat nat)

-- Index 0 selects the predecessor. Index 1 keeps the original argument.
program : Nat → RawSignature
program i = MkRawSignature
    (MkRawDefEntry "double" QOmega arr
       (RFunctionDef (RLam (RCase 0 (RVar 0)
         (RBBranch 0 (RDataCon 0 0 []) ∷
          RBBranch 1 (RDataCon 0 1 (RDataCon 0 1 (RApp (RDef 0) (RVar i) ∷ []) ∷ [])) ∷ []) nat))) ∷
     MkRawDefEntry "identity" QOmega arr (RFunctionDef (RLam (RVar 0))) ∷ [])
    (MkRawDataEntry "N" set0 [] []
      (MkRawConEntry "z" [] [] ∷ MkRawConEntry "s" ((QOmega , nat) ∷ []) [] ∷ []) ∷ []) []

private
  rs = program 0
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings RI.Computational RI.read-index
  instance
    @0 sig : Signature
    sig = extract scopeCheckSignature tt

  @0 checked : WfFullSignature sig
  checked = snd (extract (checkRawSignature (fuel 24)) tt)

  @0 naturals : NameData
  naturals = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)

  @0 double-name identity-name : NameIn defScope
  double-name = ⟨ "double" ⟩ (Zero ⟨ IsZero refl ⟩)
  identity-name = ⟨ "identity" ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)

module @0 N = Family naturals

@0 twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))

opaque
  unfolding ScopeThings RScope ScopeCheckThings naturals sig double-name identity-name

  -- The induction follows the input witness, so the predecessor may
  -- itself be a suspended application of a registered definition.
  @0 exact-double : ∀ {u n} → N.Tree u n → N.Tree (TApp (TDef double-name) u) (twice n)
  exact-double (N.node {⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)} e N.nil) =
    N.node (EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch e refl EvCDataCon)) N.nil
  exact-double (N.node {⟨ _ ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} e (N.cons p N.nil)) =
    N.node (EvCAppBeta (EvCDefSome refl EvCLam) (EvCCaseBranch e refl EvCDataCon))
      (N.cons (N.node EvCDataCon (N.cons (exact-double p) N.nil)) N.nil)

@0 registry : N.Table
registry f with decNamesIn f double-name
... | False ⟨ _ ⟩ = Nothing
... | True ⟨ refl ⟩ = Just (λ u → λ where (n , p) → twice n , exact-double p)

module @0 Calls = N.WithCalls registry

opaque
  unfolding ScopeThings RScope ScopeCheckThings naturals sig double-name identity-name
    exact-double N.enter N.empty N.extend

  @0 numeral : Nat → Term mempty
  numeral zero = TDataCon {d = naturals} (⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  numeral (suc n) = TDataCon {d = naturals}
    (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) (TSCons (numeral n) TSNil)

  @0 literal : ∀ n → N.Tree (numeral n) n
  literal zero = N.node EvCDataCon N.nil
  literal (suc n) = N.node EvCDataCon (N.cons (literal n) N.nil)

  @0 doubled : ∀ {@0 α} → Term α → Term α
  doubled a = TApp (TDef double-name) a

  @0 nested : Term (mempty ▸ "n")
  nested = doubled (TDataCon {d = naturals}
    (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩))
    (TSCons (doubled (TVar (⟨ "n" ⟩ inHere))) TSNil))

  @0 recognized : Σ[ p ∈ Calls.Expr nested ] Calls.inspect nested ≡ Just p
  recognized = _ , refl

  @0 evaluate-nested : ∀ n → N.Value (substTerm (SNil ▹ "n" ↦ numeral n) nested)
  evaluate-nested n = Calls.close (SNil ▹ "n" ↦ numeral n) (N.extend {θ = SNil} {x = "n"} N.empty
    (n , literal n)) nested (fst recognized)

  @0 nested-depth : ∀ n → fst (evaluate-nested n) ≡ twice (suc (twice n))
  nested-depth n = refl

  @0 has-type : Term mempty → Set
  has-type t = ok (runTCM (checkType CtxEmpty t (El levelSort (TData naturals TSNil TSNil)))
    (MkTCEnv (sing sig) (fuel 32)))

  @0 typed : has-type (substTerm (SNil ▹ "n" ↦ numeral 3) nested)
  typed = tt

  @0 fourteen : fst (evaluate-nested 3) ≡ 14
  fourteen = refl

  @0 no-table : N.inspect nested ≡ Nothing
  no-table = refl

  @0 omitted : Term mempty
  omitted = doubled (TApp (TDef identity-name) (numeral 3))

  @0 valid : has-type omitted
  valid = tt

  @0 no-entry : Calls.inspect omitted ≡ Nothing
  no-entry = refl

module @0 Build = Derive naturals
module @0 Auto = N.WithCalls (Build.advance registry)
module @0 Unseeded = N.WithCalls (Build.stages 2 (λ _ → Nothing))

opaque
  unfolding ScopeThings RScope ScopeCheckThings naturals sig double-name identity-name
    exact-double N.empty N.extend omitted doubled numeral

  -- A single round reads the stored identity body and discharges the
  -- previously missing inner call without an extra hand-written proof.
  @0 recovered : Σ[ p ∈ Auto.Expr omitted ] Auto.inspect omitted ≡ Just p
  recovered = _ , refl

  @0 six : fst (Auto.close SNil N.empty omitted (fst recovered)) ≡ 6
  six = refl

  -- Without its separate induction proof, double stays unavailable.
  @0 no-circular-entry : Unseeded.inspect (doubled (numeral 3)) ≡ Nothing
  no-circular-entry = refl
