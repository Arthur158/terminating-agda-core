{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.LetCallAudit using (rs; sig; walk; accepted; checked; N; z; s)
open import Agda.Core.Metatheory.AuditSupport using (fuel)
import Agda.Core.Metatheory.CallRuns as CR

module Agda.Core.Metatheory.CallRunAudit where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
module @0 F = CR.FromRaw rs {{sig}} (fuel 24) checked accepted walk
module @0 A = F.A

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig walk N z s
    extScope extendSizeEnvR lookupSizeEnv rScopeVars
  private
    @0 base : Scope Name
    base = [] ▸ "x" ▸ "x"
    @0 locals : Scope Name
    locals = base ◂▸ dataFieldScope {d = N} s
    @0 sizes : SizeEnv base
    sizes = SEExtend (unitRow (Suc Zero) F.I.ar) (SEExtend (unitRow Zero F.I.ar) SEEmpty)
    @0 i : NameIn base
    i = ⟨ "x" ⟩ inHere
    @0 row : SizeRow
    row = lookupSizeEnv sizes i
    @0 δ : SizeEnv locals
    δ = extendSizeEnvR (singDataFieldScope {d = N} s) (descRow row) sizes
    @0 ps : List (PatEq locals)
    ps = branchPatEqs N s (singDataFieldScope {d = N} s) (Just i) []
    @0 x n inner : Term locals
    x = TVar (⟨ "x" ⟩ inThere (inThere inHere))
    n = TVar (⟨ "f" ⟩ inHere)
    inner = TApp (TApp (TDef walk) x) n
    @0 outer : Term (locals ▸ "x")
    outer = TApp (TApp (TDef walk) (TDataCon {d = N} s (TSCons (TVar (⟨ "x" ⟩ inHere)) TSNil)))
      (TVar (⟨ "f" ⟩ inThere inHere))

  -- The only checker success used here is the original raw acceptance.
  @0 calls : A.TermRun (fuel 22) OUn δ ps inner ×
    A.TermRun (fuel 22) OLe (SEExtend (termSizeRow F.I.ar δ ps inner) δ)
      (weakenPatEqs (subBindDrop subRefl) ps) outer
  calls =
    let root = F.start _ refl
        p = A.binder Zero SEEmpty _ root
        q = A.binder (Suc Zero) _ _ p
        r = A.case-body (Suc (Suc Zero)) sizes N (singDataIxScope N) i _ _ q
        bs = A.branches (fuel 23) OLe sizes [] N (singDataIxScope N) i _ _ r
        tail = snd (A.branch {d = N} (fuel 23) OLe sizes [] row (Just i) z (singDataFieldScope {d = N} z) _ _ bs)
        arm = fst (A.branch {d = N} (fuel 23) OLe sizes [] row (Just i) s (singDataFieldScope {d = N} s)
          (TLet "x" inner outer) BsNil tail)
    in A.binding (fuel 22) OLe δ ps inner outer arm

  @0 inner-plan : ∀ (tags : F.B.C.D.Env locals) →
    F.I.Args tags δ ps walk Zero F.I.ar (x ∷ n ∷ []) →
    F.I.Plan tags δ ps (F.B.C.family walk) inner
  inner-plan tags = F.binary (fuel 21) F.B.M.argument {tags} δ ps walk x n _ refl (fst calls)

  private
    @0 δ′ : SizeEnv (locals ▸ "x")
    δ′ = SEExtend (termSizeRow F.I.ar δ ps inner) δ
    @0 ps′ : List (PatEq (locals ▸ "x"))
    ps′ = weakenPatEqs (subBindDrop subRefl) ps
    @0 y′ n′ : Term (locals ▸ "x")
    y′ = TDataCon {d = N} s (TSCons (TVar (⟨ "x" ⟩ inHere)) TSNil)
    n′ = TVar (⟨ "f" ⟩ inThere inHere)

  @0 outer-plan : ∀ (tags : F.B.C.D.Env (locals ▸ "x")) →
    F.I.Args tags δ′ ps′ walk Zero F.I.ar (y′ ∷ n′ ∷ []) →
    F.I.Plan tags δ′ ps′ (F.B.C.family walk) outer
  outer-plan tags = F.binary (fuel 21) F.B.M.direct {tags} δ′ ps′ walk y′ n′ _ refl (snd calls)
