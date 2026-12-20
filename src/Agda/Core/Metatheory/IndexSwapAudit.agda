{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)

import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.IndexOutcome as I
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier using (RSCons; RSNil; checkIsCtxVar; swapVarTerm; swapVarListGo; swapVars; swapHighest; swapTwoLast)
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
module Agda.Core.Metatheory.IndexSwapAudit where

private
  rs = MkRawSignature []
    (MkRawDataEntry "N" (RSTyp RLZero) [] []
       (MkRawConEntry "base" [] [] ∷
        MkRawConEntry "next" ((QOmega , REl (RSTyp RLZero) (RData 0 [] [])) ∷ []) [] ∷ []) ∷ []) []
  open SC.Scoped rs
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope
  checked : ok (checkRawSignature (fuel 24))
  checked = tt

  instance
    @0 sig : Signature
    sig = fst (extract (checkRawSignature (fuel 24)) checked)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig extScope subExtScope subToSubst
    telescopeDrop shrinkFromCut shrinkContext idShrinkSubst checkIsCtxVar
    swapVarTerm swapVarListGo swapVars swapHighest swapTwoLast swapTopSubst swapPosSubst

  @0 N : NameData
  N = ⟨ "N" ⟩ (Zero ⟨ IsZero refl ⟩)
  @0 base next : NameDataCon N
  base = ⟨ "base" ⟩ (Zero ⟨ IsZeroR refl ⟩)
  next = ⟨ "next" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)
  @0 natTy : ∀ {α} → Type α
  natTy = El levelSort (TData N TSNil TSNil)
  @0 s : ∀ {α} → Term α → Term α
  s m = TDataCon {d = N} next (TSCons {x = "f"} m TSNil)

  -- The older variable a cannot be replaced by next b while b is
  -- outside its scope. The algorithm must move b across a first.
  @0 Γ : Context (mempty ▸ "a" ▸ "b")
  Γ = CtxExtend (CtxExtend CtxEmpty "a" natTy) "b" natTy
  @0 Θ : Context (mempty ▸ "b" ▸ "a")
  Θ = CtxExtend (CtxExtend CtxEmpty "b" natTy) "a" natTy
  @0 Δ : Context (mempty ▸ "b")
  Δ = CtxExtend CtxEmpty "b" natTy
  @0 a b : Term (mempty ▸ "a" ▸ "b")
  a = TVar (⟨ "a" ⟩ (inThere inHere))
  b = TVar (⟨ "b" ⟩ inHere)
  @0 kept : Term (mempty ▸ "b")
  kept = TVar (⟨ "b" ⟩ inHere)
  @0 images : (mempty ▸ "a" ▸ "b") ⇒ (mempty ▸ "b")
  images = SCons (SCons SNil (s kept)) kept
  @0 equation : ∀ {α} → Term α → Term α → TelescopicEq α ("i" ◂ mempty)
  equation m n = TelEq ("i" ↦ m ◂ TSNil) ("i" ↦ n ◂ TSNil) (ExtendTel QOmega "i" natTy EmptyTel)

  @0 lhs : V.Refine Γ (equation a (s b)) Δ images
  lhs = V.swap-left {y = "a"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere}
    {Θ = Θ} {ss = RSCons SPTop Θ (SwapTop {ax' = natTy} refl) RSNil}
    (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
    ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl refl
    (V.cut-left {y = "a"} {xp = inHere} {iv = IsVarHere} {v₀ = s kept}
      (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl V.done)

  @0 rhs : V.Refine Γ (equation (s b) a) Δ images
  rhs = V.swap-right {y = "a"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere}
    {Θ = Θ} {ss = RSCons SPTop Θ (SwapTop {ax' = natTy} refl) RSNil}
    (V.con {d = N} {c = next}) ReducesTo-refl-DataCon
    (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl refl refl refl
    (V.cut-right {y = "a"} {xp = inHere} {iv = IsVarHere} {v₀ = s kept}
      (V.con {d = N} {c = next}) ReducesTo-refl-DataCon
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl refl refl V.done)

  @0 left-runs : Above (V.Result (sing sig) Γ (equation a (s b)) Δ images)
  left-runs = V.solve {rs = sing sig} lhs
  @0 right-runs : Above (V.Result (sing sig) Γ (equation (s b) a) Δ images)
  right-runs = V.solve {rs = sing sig} rhs

  -- When both sides are variables, remove the later one without a swap.
  @0 older : Context (mempty ▸ "a")
  older = CtxExtend CtxEmpty "a" natTy
  @0 original : Term (mempty ▸ "a")
  original = TVar (⟨ "a" ⟩ inHere)
  @0 alias : (mempty ▸ "a" ▸ "b") ⇒ (mempty ▸ "a")
  alias = SCons (SCons SNil original) original
  @0 pair-runs : Above (V.Result (sing sig) Γ (equation a b) older alias)
  pair-runs = V.solve {rs = sing sig}
    (V.cut-right {y = "b"} {xp = inHere} {iv = IsVarHere} {v₀ = original}
      (V.later-right {z = "a"} {yp = inThere inHere} (λ ()) refl)
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-Data refl refl refl V.done)

  -- One worker decision moves b past z, then past a underneath z.
  -- Keeping z in the result detects reversed permutation composition.
  @0 start : Context (mempty ▸ "a" ▸ "z" ▸ "b")
  start = CtxExtend (CtxExtend older "z" natTy) "b" natTy
  @0 middle : Context (mempty ▸ "a" ▸ "b" ▸ "z")
  middle = CtxExtend Γ "z" natTy
  @0 moved : Context (mempty ▸ "b" ▸ "a" ▸ "z")
  moved = CtxExtend Θ "z" natTy
  @0 final : Context (mempty ▸ "b" ▸ "z")
  final = CtxExtend Δ "z" natTy
  @0 first lastVar : Term (mempty ▸ "a" ▸ "z" ▸ "b")
  first = TVar (⟨ "a" ⟩ (inThere (inThere inHere)))
  lastVar = TVar (⟨ "b" ⟩ inHere)
  @0 b′ : Term (mempty ▸ "b" ▸ "z")
  b′ = TVar (⟨ "b" ⟩ (inThere inHere))
  @0 two-images : (mempty ▸ "a" ▸ "z" ▸ "b") ⇒ (mempty ▸ "b" ▸ "z")
  two-images = SCons (SCons (SCons SNil (s b′)) (TVar (⟨ "z" ⟩ inHere))) b′

  @0 two-runs : Above (V.Result (sing sig) start (equation first (s lastVar)) final two-images)
  two-runs = V.solve {rs = sing sig}
    (V.swap-left {y = "a"} {xp = inThere (inThere inHere)} {iv = IsVarThereExt (IsVarThereExt IsVarHere)}
      {Θ = moved} {ss = RSCons SPTop middle (SwapTop {ax' = natTy} refl)
        (RSCons (SPBind SPTop) moved (SwapExt (SwapTop {ax' = natTy} refl)) RSNil)}
      (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl refl
      (V.cut-left {y = "a"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere} {v₀ = s kept}
        (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
        ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl V.done))

  -- A nested constructor occurrence is sufficient for a stop.
  @0 nested : I.Conflict (sing sig) older (equation original (s (s original)))
  nested = V.refute {rs = sing sig}
    (V.cycle-left {y = "a"} {xp = inHere} {iv = IsVarHere}
      (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-DataCon ReducesTo-refl-Data refl
      (SubCycle next (BasicCycle next DirectInTermS) DirectInTermS))

  -- Replay the same two swaps with a residual a = b. The cut a ↦ next b
  -- exposes next b = b. The stop must include both swaps and the cut.
  @0 delayed : TelescopicEq (mempty ▸ "a" ▸ "z" ▸ "b") ("i" ◂ "j" ◂ mempty)
  delayed = TelEq ("i" ↦ first ◂ ("j" ↦ first ◂ TSNil))
    ("i" ↦ s lastVar ◂ ("j" ↦ lastVar ◂ TSNil))
    (ExtendTel QOmega "i" natTy (ExtendTel QOmega "j" natTy EmptyTel))

  @0 delayed-stop : I.Conflict (sing sig) start delayed
  delayed-stop = V.refute {rs = sing sig}
    (V.swap-left {y = "a"} {xp = inThere (inThere inHere)} {iv = IsVarThereExt (IsVarThereExt IsVarHere)}
      {Θ = moved} {ss = RSCons SPTop middle (SwapTop {ax' = natTy} refl)
        (RSCons (SPBind SPTop) moved (SwapExt (SwapTop {ax' = natTy} refl)) RSNil)}
      (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
      ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl refl
      (V.cut-left {y = "a"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere} {v₀ = s kept}
        (V.con {d = N} {c = next}) (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩))
        ReducesTo-refl-DataCon ReducesTo-refl-Data refl refl refl
        (V.cycle-right {y = "b"} {xp = inThere inHere} {iv = IsVarThereExt IsVarHere}
          ReducesTo-refl-DataCon (⟨ sing sig ⟩ (fuel 3 ⟨ refl ⟩)) ReducesTo-refl-Data refl
          (BasicCycle next DirectInTermS))))
