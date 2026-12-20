{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.Typing
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.OpenResultAudit using
  (audit-raw; sig; checked; accepted; last-name; invoke; N; L; nil; more)
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; no-chain)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl; z≤n; s≤s)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det; EvCCaseBranch; EvCAnn; EvCDataCon; EvCData)
open import Agda.Core.Metatheory.SpineReplay using (Same; backward)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
open import Agda.Core.Rules.Conversion using (CTypeRefl)
import Agda.Core.Metatheory.CheckedReduction as SR
import Agda.Core.Metatheory.IntrinsicCases as IC
import Agda.Core.Metatheory.IndexedResults as IR
import Agda.Core.Metatheory.OpenResultAudit as O
import Agda.Core.Metatheory.TypedSubstitution as TS
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.RecursivePreservation as RP

module Agda.Core.Metatheory.RecursivePreservationAudit where

private
  instance
    @0 ig : Globals
    ig = buildGlobals audit-raw
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

@0 sizes : Nat → Index → Nat
sizes k (Suc (Suc Zero)) = k
sizes k _ = 0

module @0 R = ST.Run audit-raw {{sig}} natural (λ (_ : Nat) → nameInNat last-name) sizes

@0 graph : List CallEdge
graph = R.graph (R.certificate checked)

@0 matrix : CallMat
matrix = (OLe ∷ OUn ∷ OUn ∷ []) ∷
         (OUn ∷ OUn ∷ OLt ∷ []) ∷
         (OUn ∷ OUn ∷ OLt ∷ []) ∷ []

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked
    last-name extScope extendSizeEnvR lookupSizeEnv rScopeVars
  @0 edge : ∀ k → R.G.Related graph (suc k) k
  edge k = R.G.realize (Suc (Suc (Suc Zero))) matrix refl
    ((z≤n , tt , tt , tt) , (tt , tt , s≤s z≤n , tt) , (tt , tt , ≤ℕ-refl , tt) , tt)


opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon
  @0 num list : Type ε
  num = El levelSort (TData N TSNil TSNil)
  list = El levelSort (TData L TSNil TSNil)

  @0 empty : Term ε
  empty = TDataCon {d = L} nil TSNil
  @0 pair : Term ε → Term ε → Term ε
  pair m ms = TDataCon {d = L} more (TSCons m (TSCons ms TSNil))

-- Only inputs carry evidence. A list cell can itself be a computation.
-- Length measures the spine independently of the size of its elements.
data Items : Term ε → Nat → Set where
  stop : ∀ {xs} → CtxEmpty ⊢ xs ∶ list → EvalC xs empty → Items xs zero
  cell : ∀ {xs m ms k} → CtxEmpty ⊢ xs ∶ list → EvalC xs (pair m ms) →
    SR.Preserved m num → Items ms k → Items xs (suc k)

@0 typed : ∀ {xs k} → Items xs k → CtxEmpty ⊢ xs ∶ list
typed (stop p _) = p
typed (cell p _ _ _) = p

record Inputs (k : Nat) : Set where
  constructor args
  field
    seed xs : Term ε
    initial : SR.Preserved seed num
    spine : Items xs k

@0 call : ∀ k → Inputs k → Term ε
call k (args n xs _ _) = invoke n xs

module @0 Rec = RP.Calls (R.G.Related graph) Inputs call (λ _ _ → num)

@0 scope : Scope Name
scope = (ε ▸ "x") ▸ "x"

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair
  @0 ctx : Context scope
  ctx = CtxExtend (CtxExtend CtxEmpty "x" num) "x" (El levelSort (TData L TSNil TSNil))

  @0 scr : Term scope
  scr = TVar (⟨ "x" ⟩ inHere)

  @0 base : Term (scope ◂▸ dataFieldScope nil)
  base = TVar (⟨ "x" ⟩ (inThere inHere))

  @0 again : Term (scope ◂▸ dataFieldScope more)
  again = invoke (TVar (⟨ "f" ⟩ (inThere inHere))) (TVar (⟨ "f" ⟩ inHere))

  @0 arms : Branches scope L (AllNameCon L)
  arms = BsCons (BBranch (sing nil) (sing (dataFieldScope {d = L} nil)) base)
    (BsCons (BBranch (sing more) (sing (dataFieldScope {d = L} more)) again) BsNil)

  @0 motive : Type (scope ◂▸ dataIxScope L ▸ "x")
  motive = El levelSort (TData N TSNil TSNil)

  @0 body : Term scope
  body = TCase {x = "x"} L (sing (dataIxScope L)) scr arms motive

  @0 close : Term ε → Term ε → Subst scope ε
  close n xs = (SNil ▹ "x" ↦ n) ▹ "x" ↦ xs

  @0 unfolds : ∀ n xs → Same (invoke n xs) (substTerm (close n xs) body)
  unfolds = RP.binary {f = last-name} body refl

  @0 application : ∀ n xs → CtxEmpty ⊢ n ∶ num → CtxEmpty ⊢ xs ∶ list →
    CtxEmpty ⊢ invoke n xs ∶ num
  application n xs p q = TyApp (TyApp (TyDef {f = last-name}) p) q

  @0 case-typed : ∀ n xs → CtxEmpty ⊢ n ∶ num → CtxEmpty ⊢ xs ∶ list →
    CtxEmpty ⊢ substTerm (close n xs) body ∶ num
  case-typed n xs p q = TyCase {d = L} {pars = TSNil} {ixs = TSNil} refl
    (TyData {d = N} TyNil TyNil)
    (TyBsCons (TyBBranch nil n p)
      (TyBsCons (TyBBranch more _ (TyApp (TyApp (TyDef {f = last-name}) TyTVar) TyTVar)) TyBsNil)) q

  -- No structural recursion on the input list. The only induction
  -- hypothesis comes from a related state of the stored graph.
  @0 step : Rec.Step
  step zero rec (args n xs p (stop q ev)) =
    RP.rewind (unfolds n xs) (application n xs (SR.Preserved.original p) q)
      (B.resume refl ev CTypeRefl
        (case-typed n xs (SR.Preserved.original p) q , TyData {d = N} TyNil TyNil) p)
    where
    module @0 B = IC.Selected ctx nil TSNil scr TSNil "x" motive arms base (close n xs) TSNil using (resume)
  step (suc k) rec (args n xs p (cell {m = m} {ms} q ev h tail)) =
    RP.rewind (unfolds n xs) (application n xs (SR.Preserved.original p) q)
      (B.resume refl ev CTypeRefl
        (case-typed n xs (SR.Preserved.original p) q , TyData {d = N} TyNil TyNil)
        (rec k (edge k) (args m ms h tail)))
    where
    module @0 B = IC.Selected ctx more TSNil scr TSNil "x" motive arms again (close n xs)
      (TSCons m (TSCons ms TSNil)) using (resume)

@0 access : ∀ k → Access (R.G.Related graph) k
access = R.from-raw (fuel 24) checked accepted (R.G.Related graph) (λ _ _ h → h)

@0 last-preserved : ∀ {k n xs} → SR.Preserved n num → Items xs k →
  SR.Preserved (invoke n xs) num
last-preserved {k} {n} {xs} p ts = Rec.prove access step k (args n xs p ts)

-- The same certificate rules out an unchanged recursive invocation.
@0 unchanged : ∀ k → R.G.Related graph k k → ⊥
unchanged k e = no-chain (λ _ → k) (access k) (λ _ → e)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair

  @0 z : Term ε
  z = TDataCon {d = N} (⟨ "z" ⟩ (Zero ⟨ IsZeroR refl ⟩)) TSNil
  @0 seed-ok : SR.Preserved z num
  seed-ok = SR.certified (TyData {d = N} TyNil TyNil)
    (TyDataCon {pars = TSNil} TyNil) z EvCDataCon (TyDataCon {pars = TSNil} TyNil)

  @0 copies : Nat → Term ε → Term ε
  copies zero m = empty
  copies (suc k) m = TAnn (pair m (copies k m)) list

  @0 concrete : ∀ k {m} → SR.Preserved m num → Items (copies k m) k
  concrete zero _ = stop (TyDataCon {pars = TSNil} TyNil) EvCDataCon
  concrete (suc k) p =
    let tail = concrete k p
    in cell (TyAnn TyLZero (TyData {d = L} TyNil TyNil)
      (TyDataCon {pars = TSNil} (TyCons (SR.Preserved.original p) (TyCons (typed tail) TyNil))))
      (EvCAnn EvCDataCon) p tail

  @0 all-lengths : ∀ k {m} → SR.Preserved m num →
    SR.Preserved (invoke z (copies k m)) num
  all-lengths k p = last-preserved seed-ok (concrete k p)

  @0 nested : ∀ k j → SR.Preserved (invoke z (copies k (invoke z (copies j z)))) num
  nested k j = all-lengths k (all-lengths j seed-ok)

-- Join two independent proofs. The existing interpreter supplies the
-- full tree and graph induction above supplies typing of its head.
module @0 X = IR.Checked.At audit-raw {{sig}} (fuel 24) checked accepted N using (Indexed; connect)
module @0 D = O.D

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair
    z copies TS.run

  @0 none : TermS ε (dataParScope N)
  none = TSNil
  @0 indices : TermS ε (dataIxScope N)
  indices = TSNil

  @0 finite-last : ∀ {n xs} → D.Value (Just N) n → D.Value (Just L) xs →
    D.Value (Just N) (invoke n xs)
  finite-last {n} {xs} a b = O.total last-name (n ∷ xs ∷ [])
    (O.C.B.cons a (O.C.B.cons b O.C.B.nil))

  @0 indexed-last : ∀ {k n xs} → SR.Preserved n num → Items xs k →
    D.Value (Just N) n → D.Value (Just L) xs →
    X.Indexed (invoke n xs) num none indices
  indexed-last p ts a b = X.connect (finite-last a b) (last-preserved p ts) EvCData

  @0 finite-copies : ∀ k {m} → D.Value (Just N) m → D.Value (Just L) (copies k m)
  finite-copies zero _ = 0 , D.node EvCDataCon D.nil
  finite-copies (suc k) (n , v) with finite-copies k (n , v)
  ... | j , tail = _ , D.node (EvCAnn EvCDataCon) (D.cons v (D.cons tail D.nil))

  @0 indexed-nested : ∀ k j →
    X.Indexed (invoke z (copies k (invoke z (copies j z)))) num none indices
  indexed-nested k j =
    let f : D.Value (Just N) z
        f = 0 , D.node EvCDataCon D.nil
    in indexed-last seed-ok (concrete k (all-lengths j seed-ok)) f
         (finite-copies k (finite-last f (finite-copies j f)))

-- A separate specification checks which value is returned. Its recursion
-- on the input evidence is independent of the graph proof of preservation.
@0 selected : ∀ {k xs n} → Items xs k → SR.Preserved n num → Term ε
selected (stop _ _) p = SR.Preserved.valueC p
selected (cell _ _ h tail) p = selected tail h

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig
    last-name N L nil more invoke extScope subExtScope G.AllNameCon num list empty pair
    body arms base again scr close motive

  @0 evaluates : ∀ {k xs n} (ts : Items xs k) (p : SR.Preserved n num) →
    EvalC (invoke n xs) (selected ts p)
  evaluates {xs = xs} {n} (stop _ ev) p = backward (unfolds n xs)
    (EvCCaseBranch ev refl (transport (λ t → EvalC t (SR.Preserved.valueC p))
      (sym (substTerm-SNil-id n)) (SR.Preserved.runs p)))
  evaluates {xs = xs} {n} (cell _ ev h tail) p = backward (unfolds n xs)
    (EvCCaseBranch ev refl (evaluates tail h))

@0 exact-result : ∀ {k xs n} (ts : Items xs k) (p : SR.Preserved n num) →
  SR.Preserved.valueC (last-preserved p ts) ≡ selected ts p
exact-result ts p = EvalC-det (SR.Preserved.runs (last-preserved p ts)) (evaluates ts p)
