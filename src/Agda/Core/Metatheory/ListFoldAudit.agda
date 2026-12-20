{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.OpenResultAudit using
  (audit-raw; sig; checked; accepted; last-name; count-name; N; L; nil; more; module C; total)
open import Agda.Core.Metatheory.RecursivePreservationAudit using
  (num; list; empty; pair; Items; stop; cell; motive)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCAnn; EvCData; EvCDataCon)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; backward)
open import Agda.Core.Metatheory.RecursivePreservationAudit using (module D; module X; none; indices)
open import Agda.Core.Metatheory.RecursiveInputAudit using (numeral; encode; number; elements; recover; numeral-eval; certificate; reference)
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.RecursiveInputAudit using (with-inputs; module P; computed; malformed; one)
open import Agda.Core.Metatheory.RecursivePreservationAudit using (z)
import Agda.Core.Metatheory.TypedSubstitution as TS
open import Agda.Core.Metatheory.ConversionConfluence using (subId-nil)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id; substType-SNil-id; ctxSubst-empty; ctxSubst-cons-let)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (weaken-instConIndTel; weaken-dataConstructorType)
import Agda.Core.Metatheory.TypedTreeReplay as T
import Agda.Core.Metatheory.CheckedReduction as SR

import Agda.Core.Metatheory.FoldUpdate as U
import Agda.Core.Metatheory.ListFoldPreservation as LF

module Agda.Core.Metatheory.ListFoldAudit where

private
  instance
    @0 ig : Globals
    ig = buildGlobals audit-raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

-- Accumulator expressions may select the seed, select the head or
-- wrap any such expression in an arbitrary number of successors.
data Update : Set where
  seed item : Update
  inc : Update → Update

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    N L nil more extScope subExtScope G.AllNameCon num list

  @0 next : ∀ {@0 α} → Term α → Term α
  next t = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) (TSCons t TSNil)

  @0 code : Update → Term U.γ
  code seed = U.seed
  code item = U.item
  code (inc op) = next (code op)

  @0 change : ∀ {@0 α} → Update → Term α → Term α → Term α
  change op = U.apply (code op)

  @0 call : ∀ {@0 α} → NameIn defScope → Term α → Term α → Term α
  call f n xs = TApp (TApp (TDef f) n) xs

  module @0 Layout (f : NameIn defScope) =
    LF.Checked audit-raw {{sig}} (fuel 24) checked accepted f
      using (empty-layout; cell-layout; read-empty; read-cell; module Synthesis; module Automatic; module Scheme; module Standard; module Auto; module Discover)

  @0 empty-scope : dataFieldScope nil ≡ mempty
  empty-scope = refl
  @0 cell-scope : dataFieldScope more ≡ ("f" ◂ "f" ◂ mempty)
  cell-scope = refl

  module @0 Recognize (f : NameIn defScope) =
    Layout.Standard f num list L nil more (Layout.empty-layout f empty-scope)
      (Layout.cell-layout f cell-scope) motive Update change

module @0 Synth (f : NameIn defScope) = Layout.Synthesis f num (λ m → SR.Preserved m num)
  SR.Preserved.original (Just (λ p → p))

module @0 TypedOnly (f : NameIn defScope) = Layout.Synthesis f num (λ m → CtxEmpty ⊢ m ∶ num)
  (λ p → p) Nothing

@0 Matches : NameIn defScope → Update → Set
Matches f op = Recognize.Match f op × Synth.Update.Keeps f num (code op)

-- A unary constructor suggests inc. The recognizer independently
-- compares the reconstructed call with the stored recursive arm.
opaque
  unfolding ScopeThings RScope
  mutual
    @0 read-update : ∀ {@0 α} → Term α → Term α → Term α → Maybe Update
    read-update n m v@(TVar _) with synEqTerm v m
    ... | Just _ = Just item
    ... | Nothing with synEqTerm v n
    ...   | Just _ = Just seed
    ...   | Nothing = Nothing
    read-update n m (TDataCon _ us) = read-fields n m us
    read-update _ _ _ = Nothing

    @0 read-fields : ∀ {@0 α} {@0 r : RScope Name} → Term α → Term α → TermS α r → Maybe Update
    read-fields n m (TSCons v TSNil) = inc <$> read-update n m v
    read-fields _ _ _ = Nothing

module @0 Auto (f : NameIn defScope) = Layout.Auto f Update change

@0 scan : ∀ f → Maybe (Auto.Result f)
scan f = Auto.Scan.run f read-update

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked
    last-name count-name N L nil more extScope subExtScope G.AllNameCon
    num list Layout.empty-layout Layout.cell-layout empty-scope cell-scope next code change motive extendSizeEnvR lookupSizeEnv rScopeVars
    read-update read-fields Layout.read-empty Layout.read-cell

    U.Check.var U.Check.no-pars U.Check.check U.Check.fields U.Check.Evidence.compile

  -- The generic reader supplies preservation. The separate numeric reader
  -- retains the mathematical model used by table-correct.
  @0 inferred : ∀ f → Layout.Automatic.Result f
  inferred f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    extract (maybe (Left "last update") Right (Layout.Automatic.infer f)) tt
  inferred f@(⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    extract (maybe (Left "count update") Right (Layout.Automatic.infer f)) tt

  -- Both functions consume lists but return numbers. Neither is a list producer.
  @0 no-output : ∀ f → Layout.Automatic.output f (inferred f) ≡ Nothing
  no-output (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
  no-output (⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) = refl

  @0 missing-evaluation : TypedOnly.infer last-name ≡ Nothing
  missing-evaluation = refl

  @0 last-demand : ∀ m → Layout.Scheme.E (Layout.Automatic.scheme last-name (inferred last-name)) m ≡ SR.Preserved m num
  last-demand m = refl

  @0 count-demand : ∀ m → Layout.Scheme.E (Layout.Automatic.scheme count-name (inferred count-name)) m ≡ (CtxEmpty ⊢ m ∶ num)
  count-demand m = refl

  @0 table : ∀ f → Σ[ op ∈ Update ] Matches f op
  table f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let r = extract (maybe (Left "last not recognized") Right (scan f)) tt
    in Auto.Result.operation f r , Layout.Discover.Found.match (Auto.Result.evidence r) ,
       Layout.Scheme.advance (Layout.Automatic.scheme f (inferred f))
  table f@(⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    let r = extract (maybe (Left "lengthAcc not recognized") Right (scan f)) tt
    in Auto.Result.operation f r , Layout.Discover.Found.match (Auto.Result.evidence r) ,
       (λ p q → Layout.Scheme.advance (Layout.Automatic.scheme f (inferred f)) p (SR.Preserved.original q))

  @0 last-ok : Matches last-name item
  last-ok = snd (table last-name)

  @0 length-ok : Matches count-name (inc seed)
  length-ok = snd (table count-name)

  @0 last-strict : fst (Recognize.Match.edge (fst last-ok)) ≡ OLt
  last-strict = refl

  @0 growing-seed : fst (Recognize.Match.edge (fst length-ok)) ≡ OUn
  growing-seed = refl

  @0 wrong-body : Matches count-name item → ⊥
  wrong-body (Recognize.hit _ _ refl _ () _ , _)

  @0 rejects-guess : Auto.Scan.run count-name (λ _ _ _ → Just item) ≡ Nothing
  rejects-guess = refl

module Fold (f : NameIn defScope) (op : Update) (@0 hit : Matches f op) where
  module @0 Ck = LF.Checked audit-raw {{sig}} (fuel 24) checked accepted f
    using (Scheme; module Run; unchanged)
  open Ck public using (unchanged)

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
      N L nil more extScope subExtScope G.AllNameCon change
    @0 shape : Ck.Scheme
    shape = Recognize.build f (fst hit) (λ m → SR.Preserved m num) (U.stable (code op)) (snd hit)

  module @0 B = Ck.Run shape using (Items; stop; cell; done; descend; preserve)
  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
      N L nil more extScope subExtScope G.AllNameCon num list empty pair call Layout.cell-layout Layout.empty-layout empty-scope cell-scope shape

    @0 adapt : ∀ {xs k} → Items xs k → B.Items xs k
    adapt (stop p ev) = B.stop p ev
    adapt (cell p ev h ts) = B.cell p ev h (adapt ts)

    @0 done : ∀ n xs → EvalC xs empty → Same (call f n xs) n
    done = B.done

    @0 descend : ∀ n xs m ms → EvalC xs (pair m ms) →
      Same (call f n xs) (call f (change op n m) ms)
    descend = B.descend

    @0 preserve : ∀ {k n xs} → SR.Preserved n num → Items xs k →
      SR.Preserved (call f n xs) num
    preserve p ts = B.preserve p (adapt ts)

module @0 Last = Fold last-name item last-ok
module @0 Count = Fold count-name (inc seed) length-ok

-- A mathematical model that does not mention evaluation or typing.
apply-update : Update → Nat → Nat → Nat
apply-update seed n m = n
apply-update item n m = m
apply-update (inc op) n m = suc (apply-update op n m)

model : Update → Nat → List Nat → Nat
model op n [] = n
model op n (m ∷ ms) = model op (apply-update op n m) ms

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    N L nil more extScope subExtScope G.AllNameCon next code change numeral
  @0 encode-change : ∀ op n m →
    change op (numeral n) (numeral m) ≡ numeral (apply-update op n m)
  encode-change seed n m = refl
  encode-change item n m = refl
  encode-change (inc op) n m = cong next (encode-change op n m)

module Results (f : NameIn defScope) (op : Update) (@0 hit : Matches f op) where
  module @0 F = Fold f op hit using (preserve; done; descend)

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
      N L nil more extScope subExtScope G.AllNameCon num list pair empty encode none indices

    -- The denotation of the selected branch is checked for all literal
    -- inputs independently of the accessibility induction.
    @0 simulation : ∀ n ns →
      Same (call f (numeral n) (encode ns)) (numeral (model op n ns))
    simulation n [] = F.done (numeral n) empty EvCDataCon
    simulation n (m ∷ ms) =
      compose (F.descend (numeral n) (encode (m ∷ ms)) (numeral m) (encode ms) (EvCAnn EvCDataCon))
        (compose (equal (cong (λ u → call f u (encode ms)) (encode-change op n m)))
          (simulation (apply-update op n m) ms))

    @0 indexed : ∀ n ns → X.Indexed (call f (numeral n) (encode ns)) num none indices
    indexed n ns =
      let (_ , a) , h , p = number n
          (_ , b) , hs , ps = elements ns
          start = T.kept a (TyData {d = N} TyNil TyNil) (T.derive a h p)
          spine = snd (recover b (T.derive b hs ps))
          tree = D.rewind (simulation n ns) (fst (number (model op n ns)))
      in X.connect tree (F.preserve start spine) EvCData

  @0 correct : ∀ n ns → SR.Preserved.valueC (certificate (indexed n ns)) ≡
    numeral (model op n ns)
  correct n ns = EvalC-det (SR.Preserved.runs (certificate (indexed n ns)))
    (backward (simulation n ns) (numeral-eval (model op n ns)))

module @0 LastResult = Results last-name item last-ok
module @0 CountResult = Results count-name (inc seed) length-ok

@0 last-reference : ∀ n ns → model item n ns ≡ reference n ns
last-reference n [] = refl
last-reference n (m ∷ ms) = last-reference m ms

-- Iterating successor on the seed once per list cell.
@0 add-length : Nat → List Nat → Nat
add-length n [] = n
add-length n (_ ∷ ms) = suc (add-length n ms)

@0 shift : ∀ n ns → add-length (suc n) ns ≡ suc (add-length n ns)
shift n [] = refl
shift n (_ ∷ ms) = cong suc (shift n ms)

@0 count-reference : ∀ n ns → model (inc seed) n ns ≡ add-length n ns
count-reference n [] = refl
count-reference n (_ ∷ ms) = trans (count-reference (suc n) ms) (shift n ms)

@0 count-correct : ∀ n ns →
  SR.Preserved.valueC (certificate (CountResult.indexed n ns)) ≡ numeral (add-length n ns)
count-correct n ns = trans (CountResult.correct n ns) (cong numeral (count-reference n ns))

@0 last-correct : ∀ n ns →
  SR.Preserved.valueC (certificate (LastResult.indexed n ns)) ≡ numeral (reference n ns)
last-correct n ns = trans (LastResult.correct n ns) (cong numeral (last-reference n ns))

-- No choice of update or graph row is required at the call site.
@0 certified : ∀ f n ns → X.Indexed (call f (numeral n) (encode ns)) num none indices
certified f = Results.indexed f (fst (table f)) (snd (table f))

@0 table-correct : ∀ f n ns →
  SR.Preserved.valueC (certificate (certified f n ns)) ≡ numeral (model (fst (table f)) n ns)
table-correct f = Results.correct f (fst (table f)) (snd (table f))

-- For computed inputs, use the whole-signature tree certificate instead
-- of evaluating the mathematical model on a list of literals.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name count-name N L call TS.run

  @0 finite : ∀ f {n xs} → D.Value (Just N) n → D.Value (Just L) xs →
    D.Value (Just N) (call f n xs)
  finite f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) {n} {xs} a b =
    total f (n ∷ xs ∷ []) (C.B.cons a (C.B.cons b C.B.nil))
  finite f@(⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) {n} {xs} a b =
    total f (n ∷ xs ∷ []) (C.B.cons a (C.B.cons b C.B.nil))

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig N num none indices

  @0 conclude : ∀ f {n xs h j} (a : D.Tree (Just N) n h) (b : D.Tree (Just L) xs j) →
    T.Valid a num → T.Valid b list → X.Indexed (call f n xs) num none indices
  conclude f {h = h} {j} a b p q =
    let seed-ok = T.kept a (TyData {d = N} TyNil TyNil) p
        rest = snd (recover b q)
        kept = Fold.preserve f (fst (table f)) (snd (table f)) seed-ok rest
    in X.connect (finite f (h , a) (j , b)) kept EvCData

@0 check : Fuel → (f : NameIn defScope) (n xs : Term ε) →
  TCM (X.Indexed (call f n xs) num none indices)
check k f n xs = with-inputs k n xs (conclude f)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name count-name N L nil more extScope subExtScope G.AllNameCon num list empty pair z TS.run
    C.closed C.closed-fields C.closed-args P.wfFullSig-defs P.lookupWfDefTab checked
    computed malformed one
    substTerm-SNil-id substType-SNil-id ctxSubst-empty ctxSubst-cons-let subId-nil
    weaken-instConIndTel weaken-dataConstructorType

  @0 accepts : ∀ f → X.Indexed (call f z computed) num none indices
  accepts f = extract (runTCM (check (fuel 12) f z computed) (MkTCEnv (sing sig) (fuel 32))) tt

  @0 rejects : ∀ f → ok (runTCM (check (fuel 12) f z malformed) (MkTCEnv (sing sig) (fuel 32))) → ⊥
  rejects f ()
