{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Termination
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.MatrixPowers using (Sized)
open import Agda.Core.Metatheory.MatrixProduct
open import Agda.Core.Metatheory.GraphWidths as W using (Locals; start; bind-row)

module Agda.Core.Metatheory.CollectionWidths
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

private variable
  @0 α : Scope Name
  @0 β : RScope Name
  @0 d : NameData
  @0 cs : RScope (NameDataCon d)
  ar : Index
  env : SizeEnv α

Graph = List CallEdge

@0 Good : Either String Graph → Set
Good (Left _) = ⊤
Good (Right g) = Sized g

-- Track successful results, leaving the collector's error path intact.
record Safe (f : Graph → Either String Graph) : Set where
  constructor safe
  field
    @0 run : ∀ g → Sized g → Good (f g)
open Safe public

infixr 5 _followedBy_
@0 _followedBy_ : ∀ {f k} → Safe f → Safe k → Safe (λ g → f g >>= k)
run (_followedBy_ {f} h k) g p with f g | run h g p
... | Left _ | _ = tt
... | Right gs | q = run k gs q

@0 unchanged : Safe Right
unchanged = safe λ _ p → p

@0 rows : Locals ar env → ∀ ps args → Columns ar (map (termSizeRow ar env ps) args)
rows ρ ps [] = empty
rows ρ ps (u ∷ us) = row (W.term ρ ps u) (rows ρ ps us)

@0 head-width : ∀ caller gd → Locals ar env → ∀ ps h args def g →
  Sized g → Sized (addHeadCall caller ar gd env ps h args def g)
head-width caller gd ρ ps h args AxiomDef g p = p
head-width {ar = ar} {env = env} caller gd ρ ps h args (FunctionDef b) g p =
  W.add (MkCallEdge caller (Suc ar) (nameInNat h) (buildCallMat gd ar (funArity b) env ps args))
    g (W.matrix ρ gd (funArity b) ps args) p

module Collect (fuel : Fuel) (caller : Nat) (n : Index) where
  private variable
    e : SizeEnv α
    r : SizeRow
    rs : CallMat

  @0 Keeps : (Graph → TCM Graph) → Set
  Keeps f = Safe (λ g → runTCM (f g) (MkTCEnv (sing sig) fuel))

  @0 scrutinee : ∀ fl → Locals n e → ∀ ps u →
    Keeps (λ g → maybe (collectTermCallsF {{fl = fl}} caller n OUn e ps u g)
                       (λ _ → return g) (scrutineeVar u))
  @0 terms : ∀ fl gd → Locals n e → ∀ ps t →
    Keeps (collectTermCallsF {{fl = fl}} caller n gd e ps t)
  @0 sorts : ∀ fl → Locals n e → ∀ ps s →
    Keeps (collectSortCallsF {{fl = fl}} caller n e ps s)
  @0 types : ∀ fl → Locals n e → ∀ ps a →
    Keeps (collectTypeCallsF {{fl = fl}} caller n e ps a)
  @0 fields : ∀ fl gd → Locals n e → ∀ ps (ts : TermS _ β) →
    Keeps (collectTermSCallsF {{fl = fl}} caller n gd e ps ts)
  @0 args : ∀ fl → Locals n e → ∀ ps us →
    Keeps (collectListCallsF {{fl = fl}} caller n e ps us)
  @0 app : ∀ fl gd → Locals n e → ∀ ps u v pair →
    Keeps (collectAppCallsF {{fl = fl}} caller n gd e ps u v pair)
  @0 branches : ∀ fl gd → Locals n e → ∀ ps → Width n r → ∀ i (bs : Branches _ d cs) →
    Keeps (collectBranchesCallsF {{fl = fl}} caller n gd e ps r i bs)
  @0 delayed : ∀ fl gd → Locals n e → ∀ ps → Width n r → ∀ i → Columns n rs → ∀ (bs : Branches _ d cs) →
    Keeps (collectBranchesSpineCallsF {{fl = fl}} caller n gd e ps r i rs bs)
  @0 spine : ∀ fl gd → Locals n e → ∀ ps → Columns n rs → ∀ t →
    Keeps (collectSpineCallsF {{fl = fl}} caller n gd e ps rs t)

  sorts fl ρ ps (STyp t) = terms fl OUn ρ ps t
  sorts fl ρ ps (SProp t) = terms fl OUn ρ ps t
  sorts fl ρ ps (SSSet t) = terms fl OUn ρ ps t
  sorts fl ρ ps (SInf _) = unchanged
  sorts fl ρ ps (SPropInf _) = unchanged
  sorts fl ρ ps (SSSetInf _) = unchanged
  types fl ρ ps (El s u) = sorts fl ρ ps s followedBy terms fl OUn ρ ps u
  fields fl gd ρ ps TSNil = unchanged
  fields fl gd ρ ps (TSCons u us) = terms fl gd ρ ps u followedBy fields fl gd ρ ps us
  args fl ρ ps [] = unchanged
  args fl ρ ps (u ∷ us) = terms fl OUn ρ ps u followedBy args fl ρ ps us

  branches fl gd ρ ps w i BsNil = unchanged
  branches fl gd ρ ps w i (BsCons (BAbsurd _ _) bs) = branches fl gd ρ ps w i bs
  branches {d = d} fl gd ρ ps w i (BsCons (BBranch (sing c) sc rhs) bs) =
    terms fl gd (W.extend sc (W.descend w) ρ) (branchPatEqs d c sc i ps) rhs followedBy
    branches fl gd ρ ps w i bs

  delayed fl gd ρ ps w i ws BsNil = unchanged
  delayed fl gd ρ ps w i ws (BsCons (BAbsurd _ _) bs) = delayed fl gd ρ ps w i ws bs
  delayed {d = d} fl gd ρ ps w i ws (BsCons (BBranch (sing c) sc rhs) bs) =
    spine fl gd (W.extend sc (W.descend w) ρ) (branchPatEqs d c sc i ps) ws rhs followedBy
    delayed fl gd ρ ps w i ws bs

  app fl gd ρ ps u v (hd , us) with definitionHead hd
  ... | Just h = safe λ g p → run (args fl ρ ps us) _
    (head-width caller gd ρ ps h us (getDefinition sig h) g p)
  ... | Nothing with isSpineHead hd
  ...   | True = args fl ρ ps us followedBy spine fl gd ρ ps (rows ρ ps us) hd
  ...   | False = terms fl OUn ρ ps u followedBy terms fl OUn ρ ps v

  scrutinee fl ρ ps u with scrutineeVar u
  ... | Just _ = unchanged
  ... | Nothing = terms fl OUn ρ ps u

  spine None gd ρ ps ws t = safe λ _ _ → tt
  spine (More {{fl}}) gd ρ ps empty t = terms fl gd ρ ps t
  spine (More {{fl}}) gd ρ ps (row w ws) (TLam x t) =
    spine fl gd (bind-row {x = x} w ρ) (weakenPatEqs (subBindDrop subRefl) ps) ws t
  spine (More {{fl}}) gd ρ ps ws@(row _ _) (TAnn u a) =
    spine fl gd ρ ps ws u followedBy types fl ρ ps a
  spine (More {{fl}}) gd ρ ps ws@(row _ _) (TLet x u v) =
    terms fl OUn ρ ps u followedBy
    spine fl gd (bind-row {x = x} (W.term ρ ps u) ρ) (weakenPatEqs (subBindDrop subRefl) ps) ws v
  spine (More {{fl}}) gd ρ ps ws@(row _ _) (TCase {x} d sc u bs m) =
    scrutinee fl ρ ps u followedBy
    types fl (bind-row {x = x} (unknown-width n) (W.extend sc (unknown-width n) ρ))
      (weakenPatEqs (subBindDrop (subExtScope sc subRefl)) ps) m followedBy
    delayed fl gd ρ ps (W.term ρ ps u) (scrutineeVar u) ws bs
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TVar _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TDef _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TData _ _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TRec _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TDataCon _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TRecCon _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TApp _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TProj _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TPi _ _ _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TSort _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TLevel) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TLZero) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TLSuc _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TLMax _ _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TPrimTy _) = terms fl OUn ρ ps t
  spine (More {{fl}}) gd ρ ps (row _ _) t@(TLit _) = terms fl OUn ρ ps t

  terms None gd ρ ps t = safe λ _ _ → tt
  terms (More {{fl}}) gd ρ ps (TVar _) = unchanged
  terms (More {{fl}}) gd ρ ps (TDef h) = safe (head-width caller gd ρ ps h [] (getDefinition sig h))
  terms (More {{fl}}) gd ρ ps (TData _ us vs) = fields fl OUn ρ ps us followedBy fields fl OUn ρ ps vs
  terms (More {{fl}}) gd ρ ps (TRec _ us) = fields fl OUn ρ ps us
  terms (More {{fl}}) gd ρ ps (TDataCon _ us) = fields fl gd ρ ps us
  terms (More {{fl}}) gd ρ ps (TRecCon rn us) =
    fields fl (guardStep (recCoinductive (sigRecs sig rn)) gd) ρ ps us
  terms (More {{fl}}) gd ρ ps (TLam x t) =
    terms fl gd (bind-row {x = x} (unknown-width n) ρ) (weakenPatEqs (subBindDrop subRefl) ps) t
  terms (More {{fl}}) gd ρ ps (TApp u v) = app fl gd ρ ps u v (unAppSpine (TApp u v))
  terms (More {{fl}}) gd ρ ps (TProj u _) = terms fl OUn ρ ps u
  terms (More {{fl}}) gd ρ ps (TCase {x} d sc u bs m) =
    scrutinee fl ρ ps u followedBy
    types fl (bind-row {x = x} (unknown-width n) (W.extend sc (unknown-width n) ρ))
      (weakenPatEqs (subBindDrop (subExtScope sc subRefl)) ps) m followedBy
    branches fl gd ρ ps (W.term ρ ps u) (scrutineeVar u) bs
  terms (More {{fl}}) gd ρ ps (TPi _ x a b) =
    types fl ρ ps a followedBy
    types fl (bind-row {x = x} (unknown-width n) ρ) (weakenPatEqs (subBindDrop subRefl) ps) b
  terms (More {{fl}}) gd ρ ps (TSort s) = sorts fl ρ ps s
  terms (More {{fl}}) gd ρ ps TLevel = unchanged
  terms (More {{fl}}) gd ρ ps TLZero = unchanged
  terms (More {{fl}}) gd ρ ps (TLSuc u) = terms fl OUn ρ ps u
  terms (More {{fl}}) gd ρ ps (TLMax u v) = terms fl OUn ρ ps u followedBy terms fl OUn ρ ps v
  terms (More {{fl}}) gd ρ ps (TPrimTy _) = unchanged
  terms (More {{fl}}) gd ρ ps (TLit _) = unchanged
  terms (More {{fl}}) gd ρ ps (TLet x u v) =
    terms fl OUn ρ ps u followedBy
    terms fl gd (bind-row {x = x} (W.term ρ ps u) ρ) (weakenPatEqs (subBindDrop subRefl) ps) v
  terms (More {{fl}}) gd ρ ps (TAnn u a) = terms fl gd ρ ps u followedBy types fl ρ ps a

  @0 peel : ∀ fl cur → Locals n e → ∀ t →
    Keeps (collectPeelCallsF {{fl = fl}} caller n cur e t)
  peel fl cur ρ (TLam x body) = peel fl (Suc cur) (bind-row {x = x} (W.unit cur n) ρ) body
  peel fl cur ρ t@(TVar _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TDef _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TData _ _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TRec _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TDataCon _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TRecCon _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TApp _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TProj _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TPi _ _ _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TSort _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLevel) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLZero) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLSuc _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLMax _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TPrimTy _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLit _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TLet _ _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TAnn _ _) = terms fl OLe ρ [] t
  peel fl cur ρ t@(TCase _ _ _ _ _) = terms fl OLe ρ [] t

@0 definition : ∀ fuel f → Safe (λ g → runTCM (collectDefCalls f g) (MkTCEnv (sing sig) fuel))
definition fuel f with getDefinition sig f
... | AxiomDef = unchanged
... | FunctionDef body = Collect.peel fuel (nameInNat f) (funArity body) fuel Zero start body
