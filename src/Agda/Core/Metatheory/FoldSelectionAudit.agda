{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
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
open import Agda.Core.Metatheory.FoldCompositionAudit

open import Agda.Core.Metatheory.FoldLengthAudit using (numeral; number; z; initial; element)

module Agda.Core.Metatheory.FoldSelectionAudit where

private
  open SC.Scoped raw
  instance
    @0 ig : Globals
    ig = buildGlobals raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector number
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 layout : Last.Alignment
  layout = extract (maybe (Left "different list layout") Right Last.align) tt

  @0 seed : SR.Preserved (numeral zero) Last.B.A
  seed = z

  -- A typing derivation for m is already available. Supply an actual
  -- evaluation and check its result at the same type.
  @0 ask : Fuel → ∀ m → Last.A.E m → Maybe (Last.B.E m)
  ask fl m t = do
    v , ev ← SR.evaluate fl m
    Right h ← Just (runTCM (checkType CtxEmpty v number) (MkTCEnv (sing sig) (fuel 24)))
      where Left _ → Nothing
    Just (SR.certified (SR.Preserved.formation seed) t v ev h)

module @0 Base = FP.Checked.Base raw {{sig}} (fuel 24) checked accepted rev producer law
module @0 Scan = Base.Scan Base.only initial element
module @0 Replay = Last.Replay layout

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector numeral number ask
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty
    element law initial

  @0 sample : Term ε
  sample = C.call rev P.empty
    (P.pair (C.call count (numeral 1) P.empty) (P.pair (numeral 2) P.empty))

  @0 recovered : Base.Result sample
  recovered = extract (maybe (Left "reversal") Right (Scan.recover sample)) tt

  @0 two : Base.Result.size recovered ≡ 2
  two = refl

  @0 insufficient : ∀ m (h : Last.A.E m) → ask (fuel 0) m h ≡ Nothing
  insufficient m h = refl

  @0 observed : Base.Result.terms recovered ≡
    (numeral 2 ∷ C.call count (numeral 1) P.empty ∷ [])
  observed = refl

-- Stage evaluation on the observed head terms separately from the
-- producer's proof. Evidence is indexed by the exact terms, in order.
@0 Heads : List (Term ε) → Set
Heads [] = ⊤
Heads (m ∷ ms) = Last.B.E m × Heads ms

@0 attach : ∀ {xs k} (ts : P.Items xs k) → Heads (P.heads ts) → Last.Q.Items xs k
attach {xs} (P.stop t ev) _ =
  Last.Q.stop (Replay.source t) (transport (EvalC xs) (Last.Alignment.empty layout) ev)
attach {xs} (P.cell {m = m} {ms} t ev _ tail) (h , rest) =
  Last.Q.cell {m = m} {ms} (Replay.source t)
    (transport (EvalC xs) (Last.Alignment.pair layout m ms) ev) h (attach tail rest)

@0 inspect : Fuel → (ms : List (Term ε)) → Maybe (Heads ms)
inspect fl [] = Just tt
inspect fl (m ∷ ms) = do
  t ← Agda.Core.Metatheory.FoldLengthAudit.element m
  h ← ask fl m t
  hs ← inspect fl ms
  Just (h , hs)

@0 upgrade : ∀ {xs} (r : Base.Result xs) → Heads (Base.Result.terms r) →
  Last.Q.Items xs (Base.Result.size r)
upgrade r hs = attach (P.Finite.items (Base.Result.finite r))
  (transport Heads (sym (Base.Result.exact r)) hs)

-- A cheap syntax pass avoids unfolding the typing and graph proofs
-- during evaluation. Its output is used only after an exact comparison.
mutual
  @0 preview : Term ε → List (Term ε)
  preview (TApp (TApp (TDef _) n) xs) = P.reverse-onto (preview xs) (preview n)
  preview (TDataCon _ us) = preview-fields us
  preview _ = []

  @0 preview-fields : ∀ {@0 r} → TermS ε r → List (Term ε)
  preview-fields (TSCons m (TSCons ms TSNil)) = m ∷ preview ms
  preview-fields _ = []

@0 same : (xs ys : List (Term ε)) → Maybe (xs ≡ ys)
same [] [] = Just refl
same (x ∷ xs) (y ∷ ys) = do
  Erased e ← synEqTerm x y
  es ← same xs ys
  Just (cong₂ _∷_ e es)
same _ _ = Nothing

@0 run : Fuel → (xs : Term ε) → Maybe (SR.Preserved (C.call last-name (numeral zero) xs) Last.B.A)
run fl xs = do
  r ← Scan.recover xs
  hs ← inspect fl (preview xs)
  eq ← same (preview xs) (Base.Result.terms r)
  Just (Last.Q.preserve seed (upgrade r (transport Heads eq hs)))

@0 values : List (Term ε)
values = preview sample

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector numeral number ask
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty
    element law initial recovered sample

  @0 matches : Base.Result.terms recovered ≡ values
  matches = refl

  @0 too-short : inspect (fuel 1) values ≡ Nothing
  too-short = refl

  @0 succeeds : maybe False (λ _ → True) (run (fuel 16) sample) ≡ True
  succeeds = refl

  @0 stopped : run (fuel 1) sample ≡ Nothing
  stopped = refl

  @0 validated : Heads values
  validated = extract (maybe (Left "head evaluation") Right (inspect (fuel 16) values)) tt

@0 upgraded : Last.Q.Items sample (Base.Result.size recovered)
upgraded = upgrade recovered (transport Heads (sym matches) validated)

@0 accepted-call : SR.Preserved (C.call last-name (numeral zero) sample) Last.B.A
accepted-call = Last.Q.preserve seed upgraded

@0 attach-heads : ∀ {xs k} (ts : P.Items xs k) (hs : Heads (P.heads ts)) →
  Last.Q.heads (attach ts hs) ≡ P.heads ts
attach-heads (P.stop _ _) _ = refl
attach-heads (P.cell {m = m} _ _ _ ts) (_ , hs) = cong (m ∷_) (attach-heads ts hs)

@0 pick : Term ε → List (Term ε) → Term ε
pick n [] = n
pick n (m ∷ ms) = pick m ms

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector numeral number
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty

  @0 selects : ∀ n m → Last.B.change n m ≡ m
  selects n m = refl

  @0 computed-one : EvalC (C.call count (numeral 1) P.empty) (numeral 1)
  computed-one = backward (Q.done (numeral 1) P.empty EvCDataCon) EvCDataCon

@0 selection : ∀ {xs k} (ts : Last.Q.Items xs k) n →
  Last.Q.fold ts n ≡ pick n (Last.Q.heads ts)
selection (Last.Q.stop _ _) n = refl
selection (Last.Q.cell {m = m} _ _ _ ts) n =
  trans (cong (Last.Q.fold ts) (selects n m)) (selection ts m)

@0 correct : SR.Preserved.valueC accepted-call ≡ numeral 1
correct =
  let hs = transport Heads (sym (Base.Result.exact recovered)) (transport Heads (sym matches) validated)
      order = trans (attach-heads (P.Finite.items (Base.Result.finite recovered)) hs) (trans (Base.Result.exact recovered) observed)
      eq = trans (selection upgraded (numeral 0)) (cong (pick (numeral 0)) order)
      sim = Last.Q.simulate upgraded (numeral 0)
  in EvalC-det (SR.Preserved.runs accepted-call) (backward (compose sim (equal eq)) computed-one)

-- Eliminate the successful search abstractly. This avoids normalizing
-- the entire dependent certificate during the success check.
@0 obtain : ∀ {A : Set} (r : Maybe A) → maybe False (λ _ → True) r ≡ True → A
obtain Nothing ()
obtain (Just p) _ = p

@0 automatic : SR.Preserved (C.call last-name (numeral zero) sample) Last.B.A
automatic = obtain (run (fuel 16) sample) succeeds

@0 automatic-correct : SR.Preserved.valueC automatic ≡ numeral 1
automatic-correct = trans (EvalC-det (SR.Preserved.runs automatic)
  (SR.Preserved.runs accepted-call)) correct
