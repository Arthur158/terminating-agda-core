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
open import Agda.Core.Metatheory.FoldCompositionAudit

open import Agda.Core.Metatheory.FoldLengthAudit using (numeral; number; z; module Search)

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

module @0 Replay = Last.Replay layout

@0 run : Fuel → (xs : Term ε) → Maybe (SR.Preserved (C.call last-name (numeral zero) xs) Last.B.A)
run fl xs = do
  k , acc ← Search.S.recover xs
  ts ← Replay.enrich (ask fl) (P.Finite.items acc)
  Just (Last.Q.preserve seed ts)

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector numeral number ask
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty
    Agda.Core.Metatheory.FoldLengthAudit.element law

  @0 sample : Term ε
  sample = C.call rev P.empty
    (P.pair (C.call count (numeral 1) P.empty) (P.pair (numeral 2) P.empty))

  @0 recovered : Search.S.Result sample
  recovered = extract (maybe (Left "reversal") Right (Search.S.recover sample)) tt

  @0 two : fst recovered ≡ 2
  two = refl

  @0 insufficient : ∀ m (h : Last.A.E m) → ask (fuel 0) m h ≡ Nothing
  insufficient m h = refl

  @0 observed : P.heads (P.Finite.items (snd recovered)) ≡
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

@0 values : List (Term ε)
values = numeral 2 ∷ C.call count (numeral 1) P.empty ∷ []

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToRScope sig rev count last-name N L
    extScope subExtScope G.AllNameCon producer consumer selector numeral number ask
    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile
    LF.Checked.cell-layout LF.Checked.empty-layout LF.Checked.read-cell LF.Checked.read-empty
    Agda.Core.Metatheory.FoldLengthAudit.element

  @0 too-short : inspect (fuel 1) values ≡ Nothing
  too-short = refl

  @0 validated : Heads values
  validated = extract (maybe (Left "head evaluation") Right (inspect (fuel 16) values)) tt

@0 upgraded : Last.Q.Items sample (fst recovered)
upgraded = attach (P.Finite.items (snd recovered)) (transport Heads (sym observed) validated)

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
  let hs = transport Heads (sym observed) validated
      order = trans (attach-heads (P.Finite.items (snd recovered)) hs) observed
      eq = trans (selection upgraded (numeral 0)) (cong (pick (numeral 0)) order)
      sim = Last.Q.simulate upgraded (numeral 0)
  in EvalC-det (SR.Preserved.runs accepted-call) (backward (compose sim (equal eq)) computed-one)
