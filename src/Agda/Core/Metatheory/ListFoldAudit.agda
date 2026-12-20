{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract; ok)
open import Agda.Core.Metatheory.OpenResultAudit using
  (audit-raw; sig; checked; accepted; last-name; count-name; N; L; nil; more; module C; total)
open import Agda.Core.Metatheory.RecursivePreservationAudit using
  (num; list; empty; pair; Items; stop; cell; Inputs; args; sizes; graph; scope; base; scr; close; motive)
open import Agda.Core.Metatheory.CoreMetatheory using (SatOrd)
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; no-chain)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl; z≤n; s≤s)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCAnn; EvCData; EvCDataCon)
open import Agda.Core.Metatheory.SpineReplay using (Same; compose; equal; open-case; backward)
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
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.RecursivePreservation as RP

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
    N L nil more extScope subExtScope G.AllNameCon num list close

  @0 next : ∀ {@0 α} → Term α → Term α
  next t = TDataCon {d = N} (⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) (TSCons t TSNil)

  @0 change : ∀ {@0 α} → Update → Term α → Term α → Term α
  change seed n m = n
  change item n m = m
  change (inc op) n m = next (change op n m)

  @0 advance : ∀ op {n m} → SR.Preserved n num → SR.Preserved m num →
    SR.Preserved (change op n m) num
  advance seed p q = p
  advance item p q = q
  advance (inc op) p q =
    let t = TyDataCon {d = N} {c = ⟨ "s" ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)} {pars = TSNil}
              (TyCons (SR.Preserved.original (advance op p q)) TyNil)
    in SR.certified (TyData {d = N} TyNil TyNil) t _ EvCDataCon t

  @0 update : Update → Term (scope ◂▸ dataFieldScope more)
  update op = change op (TVar (⟨ "x" ⟩ (inThere (inThere (inThere inHere)))))
    (TVar (⟨ "f" ⟩ (inThere inHere)))

  @0 fields : Term ε → Term ε → TermS ε (dataFieldScope more)
  fields m ms = TSCons m (TSCons ms TSNil)

  @0 instantiate : ∀ op n xs m ms →
    substTerm (extSubst (close n xs) (fields m ms)) (update op) ≡ change op n m
  instantiate seed n xs m ms = refl
  instantiate item n xs m ms = refl
  instantiate (inc op) n xs m ms = cong next (instantiate op n xs m ms)

  @0 call : ∀ {@0 α} → NameIn defScope → Term α → Term α → Term α
  call f n xs = TApp (TApp (TDef f) n) xs

  @0 again : NameIn defScope → Update → Term (scope ◂▸ dataFieldScope more)
  again f op = call f (update op) (TVar (⟨ "f" ⟩ inHere))

  @0 arms : NameIn defScope → Update → Branches scope L (AllNameCon L)
  arms f op = BsCons (BBranch (sing nil) (sing (dataFieldScope {d = L} nil)) base)
    (BsCons (BBranch (sing more) (sing (dataFieldScope {d = L} more)) (again f op)) BsNil)

  @0 body : NameIn defScope → Update → Term scope
  body f op = TCase {x = "x"} L (sing (dataIxScope L)) scr (arms f op) motive

-- The changing argument has coordinate zero. Its comparison to the
-- previous list can be strict (head) or unknown (successor).
@0 matrix : Order → CallMat
matrix o = (OLe ∷ OUn ∷ OUn ∷ []) ∷
           (OUn ∷ OUn ∷ o ∷ []) ∷
           (OUn ∷ OUn ∷ OLt ∷ []) ∷ []

record Matches (f : NameIn defScope) (op : Update) : Set where
  constructor matches
  field
    declaration : getType {α = ε} sig f ≡ getType sig last-name
    definition : getBody sig f ≡ Just (TLam "x" (TLam "x" (body f op)))
    order : Order
    present : edgeInBool (MkCallEdge (nameInNat f) (Suc (Suc (Suc Zero)))
      (nameInNat f) (matrix order)) graph ≡ True

-- Read a candidate from the recursive argument. An arbitrary unary
-- constructor may suggest inc. Only the exact stored body equality in
-- Matches can authorize the resulting interpretation.
opaque
  unfolding ScopeThings RScope
  mutual
    @0 read-update : ∀ {@0 α} → Term α → Maybe Update
    read-update (TVar i) with nameInNat i
    ... | 1 = Just item
    ... | 3 = Just seed
    ... | _ = Nothing
    read-update (TDataCon _ us) = read-fields us
    read-update _ = Nothing

    @0 read-fields : ∀ {@0 α} {@0 r : RScope Name} → TermS α r → Maybe Update
    read-fields (TSCons v TSNil) = inc <$> read-update v
    read-fields _ = Nothing

  @0 read-arms : ∀ {@0 α} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Maybe Update
  read-arms (BsCons _ (BsCons (BBranch _ _ (TApp (TApp (TDef _) v) _)) BsNil)) =
    read-update v
  read-arms _ = Nothing

  @0 candidate : NameIn defScope → Maybe Update
  candidate f with getBody sig f
  ... | Just (TLam _ (TLam _ (TCase _ _ _ bs _))) = read-arms bs
  ... | _ = Nothing

-- Search the stored graph for the accumulator comparison. The guard
-- and the strict tail entry must match exactly for every candidate.
@0 find-edge : ∀ f op → getType {α = ε} sig f ≡ getType sig last-name →
  getBody sig f ≡ Just (TLam "x" (TLam "x" (body f op))) → Maybe (Matches f op)
find-edge f op ty def = search (OLt ∷ OLe ∷ OUn ∷ [])
  where
  @0 search : List Order → Maybe (Matches f op)
  search [] = Nothing
  search (o ∷ os) with edgeInBool (MkCallEdge (nameInNat f) (Suc (Suc (Suc Zero)))
    (nameInNat f) (matrix o)) graph in eq
  ... | True = Just (matches ty def o eq)
  ... | False = search os

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked
    last-name count-name N L nil more extScope subExtScope G.AllNameCon
    body arms again call update next change base scr motive extendSizeEnvR lookupSizeEnv rScopeVars
    candidate read-arms read-update read-fields

  -- Exhaustive for the checked table. Reduction checks the declaration,
  -- both lambdas, the motive, both branches and the recursive target.
  @0 table : ∀ f → Σ[ op ∈ Update ] (candidate f ≡ Just op × Matches f op)
  table f@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
    let op = extract (maybe (Left "unknown update") Right (candidate f)) tt
    in op , refl , extract (maybe (Left "last edge missing") Right (find-edge f op refl refl)) tt
  table f@(⟨ _ ⟩ (Suc Zero ⟨ IsSuc (IsZero refl) ⟩)) =
    let op = extract (maybe (Left "unknown update") Right (candidate f)) tt
    in op , refl , extract (maybe (Left "lengthAcc edge missing") Right (find-edge f op refl refl)) tt

  @0 last-ok : Matches last-name item
  last-ok = snd (snd (table last-name))

  @0 length-ok : Matches count-name (inc seed)
  length-ok = snd (snd (table count-name))

  @0 last-strict : Matches.order last-ok ≡ OLt
  last-strict = refl

  @0 growing-seed : Matches.order length-ok ≡ OUn
  growing-seed = refl

  @0 wrong-body : Matches count-name item → ⊥
  wrong-body (matches _ () _ _)

@0 below : ∀ o k → SatOrd o zero (suc k)
below OUn k = tt
below OLe k = z≤n
below OLt k = s≤s z≤n

module Fold (f : NameIn defScope) (op : Update) (@0 hit : Matches f op) where
  module @0 R = ST.Run audit-raw {{sig}} natural (λ (_ : Nat) → nameInNat f) sizes
  open module @0 Info = Matches hit

  @0 edge : ∀ k → R.G.Related graph (suc k) k
  edge k = R.G.realize (Suc (Suc (Suc Zero))) (matrix order) present
    ((z≤n , tt , tt , tt) , (tt , tt , below order k , tt) , (tt , tt , ≤ℕ-refl , tt) , tt)

  @0 access : ∀ k → Access (R.G.Related graph) k
  access = R.from-raw (fuel 24) checked accepted (R.G.Related graph) (λ _ _ h → h)

  @0 unchanged : ∀ k → R.G.Related graph k k → ⊥
  unchanged k e = no-chain (λ _ → k) (access k) (λ _ → e)

  @0 start : ∀ k → Inputs k → Term ε
  start _ (args n xs _ _) = call f n xs
  module @0 Rec = RP.Calls (R.G.Related graph) Inputs start (λ _ _ → num)

  opaque
    unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
      last-name N L nil more extScope subExtScope G.AllNameCon num list empty pair
      body arms again call fields close base scr motive

    @0 typed : ∀ {n xs} → SR.Preserved n num → CtxEmpty ⊢ xs ∶ list →
      CtxEmpty ⊢ call f n xs ∶ num
    typed p q =
      let fun = transport (λ A → CtxEmpty ⊢ TDef f ∶ A) declaration TyDef
      in TyApp (TyApp fun (SR.Preserved.original p)) q

    @0 done : ∀ n xs → EvalC xs empty → Same (call f n xs) n
    done n xs ev = compose (RP.binary {f = f} (body f op) definition n xs)
      (open-case {x = "x"} {d = L} {r = sing (dataIxScope L)} {m = motive}
        {bs = arms f op} (close n xs) scr nil {fields = TSNil} {body = base} ev refl)

    @0 descend : ∀ n xs m ms → EvalC xs (pair m ms) →
      Same (call f n xs) (call f (change op n m) ms)
    descend n xs m ms ev = compose (RP.binary {f = f} (body f op) definition n xs)
      (compose (open-case {x = "x"} {d = L} {r = sing (dataIxScope L)} {m = motive}
        {bs = arms f op} (close n xs) scr more {fields = fields m ms} {body = again f op} ev refl)
        (equal (cong (λ u → call f u ms) (instantiate op n xs m ms))))

  -- The recursive hypothesis is obtained only along a stored edge.
  @0 step : Rec.Step
  step zero rec (args n xs p (stop q ev)) = RP.rewind (done n xs ev) (typed p q) p
  step (suc k) rec (args n xs p (cell {m = m} {ms} q ev h tail)) =
    RP.rewind (descend n xs m ms ev) (typed p q)
      (rec k (edge k) (args (change op n m) ms (advance op p h) tail))

  @0 preserve : ∀ {k n xs} → SR.Preserved n num → Items xs k →
    SR.Preserved (call f n xs) num
  preserve {k} {n} {xs} p ts = Rec.prove access step k (args n xs p ts)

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
    N L nil more extScope subExtScope G.AllNameCon next change numeral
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
certified f = Results.indexed f (fst (table f)) (snd (snd (table f)))

@0 table-correct : ∀ f n ns →
  SR.Preserved.valueC (certificate (certified f n ns)) ≡ numeral (model (fst (table f)) n ns)
table-correct f = Results.correct f (fst (table f)) (snd (snd (table f)))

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
        kept = Fold.preserve f (fst (table f)) (snd (snd (table f))) seed-ok rest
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
