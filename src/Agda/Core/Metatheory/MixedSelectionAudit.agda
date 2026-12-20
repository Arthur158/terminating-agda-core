{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon; EvalC; EvalC-det)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; backward)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.FoldUpdate as U
import Agda.Core.Metatheory.ListFoldPreservation as LF
import Agda.Core.Metatheory.FoldPipeline as FP
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.MixedFoldAudit

module Agda.Core.Metatheory.MixedSelectionAudit where

private
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig checked rev inc select-name N L
    extScope subExtScope G.AllNameCon extendSizeEnvR lookupSizeEnv rScopeVars
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 selector : C.Automatic.Result select-name
  selector = extract (maybe (Left "last") Right (C.Automatic.infer select-name)) tt

module @0 Last = F.F.Link rev select-name producer selector

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc select-name N L
    extScope subExtScope G.AllNameCon producer selector z
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 layout : Last.Alignment
  layout = extract (maybe (Left "list alignment") Right Last.align) tt

  @0 seed : SR.Preserved z Last.B.A
  seed =
    let t = TyDataCon {d = N} {c = ⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)} {pars = TSNil} TyNil
    in SR.certified (TyData {d = N} TyNil TyNil) t _ EvCDataCon t

  @0 select : ∀ n m → Last.B.change n m ≡ m
  select n m = refl

  @0 typed-head : (m : Term ε) → Maybe (Last.B.E m)
  typed-head m@(TDataCon _ _) with runTCM (checkType CtxEmpty m Last.B.A) (MkTCEnv (sing sig) (fuel 24))
  ... | Right t = Just (SR.certified (SR.Preserved.formation seed) t m EvCDataCon t)
  ... | Left _ = Nothing
  typed-head _ = Nothing

module @0 Replay = Last.Replay layout

@0 Heads : List (Term ε) → Set
Heads [] = ⊤
Heads (m ∷ ms) = Last.B.E m × Heads ms

@0 inspect : (xs : List (Term ε)) → Maybe (Heads xs)
inspect [] = Just tt
inspect (m ∷ ms) = do
  h ← typed-head m
  hs ← inspect ms
  Just (h , hs)

@0 attach : ∀ {xs k} (ts : P.Items xs k) → Heads (P.heads ts) → Last.Q.Items xs k
attach {xs} (P.stop t ev) _ =
  Last.Q.stop (Replay.source t) (transport (EvalC xs) (Last.Alignment.empty layout) ev)
attach {xs} (P.cell {m = m} {ms} t ev _ tail) (h , rest) =
  Last.Q.cell {m = m} {ms} (Replay.source t)
    (transport (EvalC xs) (Last.Alignment.pair layout m ms) ev) h (attach tail rest)

@0 run : ∀ {xs} (r : B.Result xs) {vs} → B.Result.terms r ≡ vs →
  Maybe (SR.Preserved (C.call select-name z xs) Last.B.A)
run r {vs} eq = do
  hs ← inspect vs
  let ts = P.Finite.items (B.Result.finite r)
      heads = transport Heads (sym (trans (B.Result.exact r) eq)) hs
  Just (Last.Q.preserve seed (attach ts heads))

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev inc select-name N L
    extScope subExtScope G.AllNameCon producer second selector z next typed-head
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 accepted-selection : SR.Preserved (C.call select-name z sample) Last.B.A
  accepted-selection = extract (maybe (Left "mixed selection") Right (run checked-sample order)) tt
