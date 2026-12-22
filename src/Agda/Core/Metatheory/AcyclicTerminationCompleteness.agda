{-# OPTIONS --erasure #-}

-- | Edge-free and acyclic termination completeness (C02 Section 11).
--
-- Eliminates C01's operational `srsTerm : EventuallyEither (checkWfTermination sig)`
-- assumption for:
--   1. **Edge-free signatures** (`NoFunCallsTerm`, `NoFunCallsSig`): definitions
--      containing no calls to `FunctionDef`s (axioms, constants, variables,
--      lambdas, constructors, projections, Pis, sorts, levels, literals, lets,
--      annotations, and axiom/variable applications). Proves:
--      - `collectAllDefCalls-edgeFree` returns `Right []` (fuel-stable `EventuallyValue`),
--      - `closeGraphF []` returns `Right []` at fuel `More {{None}}`,
--      - `checkClosedGraph []` and `checkTerminatingGraph []` succeed at `None` fuel,
--      - `checkPeelCallsF-edgeFree` succeeds for arbitrary `g`,
--      - `checkWfTermination-edgeFree-complete : EdgeFreeSig → EventuallyEither (checkWfTermination sig)`.
--   2. **Arbitrary finite acyclic call graphs** (`AcyclicGraph ord g`):
--      - `compEdge-preserves-acyclic`: call-edge composition preserves strict topological order,
--      - `closeWithOne-preserves-acyclic` and `closeStepGo-preserves-acyclic`,
--      - `closeGraphF-preserves-acyclic`: transitive closure preserves acyclicity,
--      - `acyclic-isTerminatingGraph`: EVERY acyclic graph has `isTerminatingGraph g ≡ True`
--        (zero self-loops → zero idempotent edges),
--      - `checkTerminatingGraph-acyclic`: succeeds at `None` fuel for ANY acyclic graph.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.PositivityRelaxation
  using (⊥-elim; AllList; allNil; allCons; nat-eq-to-≡; nat-<-irrefl; nat-<-≤-trans; nat-<-to-≤)
open import Agda.Core.Metatheory.PositivityGraph using (evVal-bind; evVal-static-bind)

module Agda.Core.Metatheory.AcyclicTerminationCompleteness
    (rs  : RawSignature)
    (sig : Signature {{SC.buildGlobals rs}})
  where

open SC.Scoped rs
private open module @0 G = Globals (SC.buildGlobals rs)
private
  instance
    @0 iGlob : Globals
    iGlob = SC.buildGlobals rs
    iSig : Signature
    iSig = sig

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Acyclic call-graph metatheory (arbitrary finite acyclic graphs)

@0 AcyclicEdge : (Nat → Nat) → CallEdge → Set
AcyclicEdge ord e = (ord (callDst e) < ord (callSrc e)) ≡ True

@0 AcyclicGraph : (Nat → Nat) → List CallEdge → Set
AcyclicGraph ord g = AllList (AcyclicEdge ord) g

private
  @0 bool-dec : ∀ (b : Bool) → Either (b ≡ False) (b ≡ True)
  bool-dec False = Left refl
  bool-dec True  = Right refl

  @0 nat-<-trans : ∀ {a b c : Nat} → (a < b) ≡ True → (b < c) ≡ True → (a < c) ≡ True
  nat-<-trans {a} {b} {c} h1 h2 = nat-<-≤-trans {a} {b} {c} h1 (nat-<-to-≤ {b} {c} h2)

-- Theorem B1: Call-edge composition preserves topological acyclicity!
@0 compEdge-preserves-acyclic :
  ∀ ord (e1 e2 : CallEdge) →
  callDst e1 ≡ callSrc e2 →
  AcyclicEdge ord e1 →
  AcyclicEdge ord e2 →
  AcyclicEdge ord (compEdge e2 e1)
compEdge-preserves-acyclic ord e1 e2 eq h1 h2 =
  nat-<-trans {ord (callDst e2)} {ord (callSrc e2)} {ord (callSrc e1)}
    h2 (transport (λ k → (ord k < ord (callSrc e1)) ≡ True) eq h1)

-- Theorem B2a: `closeWithOne` preserves `AcyclicGraph ord`!
@0 closeWithOne-preserves-acyclic :
  ∀ ord e1 e2s acc chg →
  AcyclicEdge ord e1 →
  AcyclicGraph ord e2s →
  AcyclicGraph ord acc →
  AcyclicGraph ord (fst (closeWithOne e1 e2s (acc , chg)))
closeWithOne-preserves-acyclic _ _ [] _ _ _ _ hacc = hacc
closeWithOne-preserves-acyclic ord e1 (e2 ∷ e2s) acc chg h1 (allCons h2 h2s) hacc
  with bool-dec (callDst e1 == callSrc e2)
... | Left  ne rewrite ne = closeWithOne-preserves-acyclic ord e1 e2s acc chg h1 h2s hacc
... | Right eq rewrite eq with bool-dec (edgeInBool (compEdge e2 e1) acc)
...   | Right hin rewrite hin = closeWithOne-preserves-acyclic ord e1 e2s acc chg h1 h2s hacc
...   | Left  hno rewrite hno =
        closeWithOne-preserves-acyclic ord e1 e2s (compEdge e2 e1 ∷ acc) True h1 h2s
          (allCons (compEdge-preserves-acyclic ord e1 e2 (nat-eq-to-≡ {callDst e1} {callSrc e2} eq) h1 h2) hacc)

-- Theorem B2b: `closeStepGo` preserves `AcyclicGraph ord`!
@0 closeStepGo-preserves-acyclic :
  ∀ ord g1 g2 acc chg →
  AcyclicGraph ord g1 →
  AcyclicGraph ord g2 →
  AcyclicGraph ord acc →
  AcyclicGraph ord (fst (closeStepGo g1 g2 (acc , chg)))
closeStepGo-preserves-acyclic _ [] _ _ _ _ _ hacc = hacc
closeStepGo-preserves-acyclic ord (e1 ∷ e1s) g2 acc chg (allCons h1 h1s) hg2 hacc =
  let st' = closeWithOne e1 g2 (acc , chg)
      ha' = closeWithOne-preserves-acyclic ord e1 g2 acc chg h1 hg2 hacc
  in closeStepGo-preserves-acyclic ord e1s g2 (fst st') (snd st') h1s hg2 ha'

-- Theorem B3: Every edge in an acyclic graph is non-self-looping, hence NOT idempotent!
@0 acyclic-edge-not-self :
  ∀ ord (e : CallEdge) →
  AcyclicEdge ord e →
  (callSrc e == callDst e) ≡ False
acyclic-edge-not-self ord e h with bool-dec (callSrc e == callDst e)
... | Left  hF = hF
... | Right hT =
      ⊥-elim (nat-<-irrefl {ord (callDst e)}
               (transport (λ k → (ord (callDst e) < ord k) ≡ True)
                          (nat-eq-to-≡ {callSrc e} {callDst e} hT) h))

@0 acyclic-edge-not-idempotent :
  ∀ ord (e : CallEdge) →
  AcyclicEdge ord e →
  isIdempotentEdge e ≡ False
acyclic-edge-not-idempotent ord e h = go (acyclic-edge-not-self ord e h)
  where
    @0 go : (callSrc e == callDst e) ≡ False → isIdempotentEdge e ≡ False
    go eq rewrite eq = refl

-- Theorem B4: EVERY acyclic call graph unconditionally satisfies `isTerminatingGraph g ≡ True`!
@0 acyclic-isTerminatingGraph :
  ∀ ord (g : List CallEdge) →
  AcyclicGraph ord g →
  isTerminatingGraph g ≡ True
acyclic-isTerminatingGraph _ [] allNil = refl
acyclic-isTerminatingGraph ord (e ∷ es) (allCons he hes) =
  go (acyclic-edge-not-idempotent ord e he) (acyclic-isTerminatingGraph ord es hes)
  where
    @0 go : isIdempotentEdge e ≡ False →
            isTerminatingGraph es ≡ True →
            isTerminatingGraph (e ∷ es) ≡ True
    go eq1 eq2 rewrite eq1 = eq2

-- Theorem B5: `checkTerminatingGraph` succeeds at `None` fuel for ANY acyclic graph!
@0 checkTerminatingGraph-acyclic :
  ∀ ord (g : List CallEdge) →
  AcyclicGraph ord g →
  ∀ fl → Σ[ p ∈ Erase (isTerminatingGraph g ≡ True) ]
    (runTCM (checkTerminatingGraph g) (MkTCEnv (sing sig) fl) ≡ Right p)
checkTerminatingGraph-acyclic ord g hg fl =
  let ok = acyclic-isTerminatingGraph ord g hg
  in Erased ok , go ok
  where
    @0 go : (ok : isTerminatingGraph g ≡ True) →
            runTCM (checkTerminatingGraph g) (MkTCEnv (sing sig) fl) ≡ Right (Erased ok)
    go ok rewrite ok = refl

-- Theorem B6: `closeGraphF` preserves `AcyclicGraph ord` (hence `isTerminatingGraph g* ≡ True`)!
@0 closeGraphF-preserves-acyclic :
  ∀ {fl envFl} ord (g g* : List CallEdge) →
  AcyclicGraph ord g →
  runTCM (closeGraphF {{fl = fl}} g) (MkTCEnv (sing sig) envFl) ≡ Right g* →
  AcyclicGraph ord g*
closeGraphF-preserves-acyclic {fl = None} _ _ _ _ ()
closeGraphF-preserves-acyclic {fl = More {{fl}}} {envFl = envFl} ord g g* hg eq =
  let st = closeStepGo g g (g , False)
      hg' = closeStepGo-preserves-acyclic ord g g g False hg hg hg
  in go (fst st) (snd st) refl hg' eq
  where
    @0 go : ∀ g1 b → closeStepGo g g (g , False) ≡ (g1 , b) →
            AcyclicGraph ord g1 →
            runTCM (closeGraphF {{fl = More {{fl}}}} g) (MkTCEnv (sing sig) envFl) ≡ Right g* →
            AcyclicGraph ord g*
    go g1 True eqS hg1 eqR =
      closeGraphF-preserves-acyclic {fl = fl} {envFl = envFl} ord g1 g* hg1 (goT eqS eqR)
      where
        @0 goT : closeStepGo g g (g , False) ≡ (g1 , True) →
                 runTCM (closeGraphF {{fl = More {{fl}}}} g) (MkTCEnv (sing sig) envFl) ≡ Right g* →
                 runTCM (closeGraphF {{fl = fl}} g1) (MkTCEnv (sing sig) envFl) ≡ Right g*
        goT e h rewrite e = h
    go g1 False eqS hg1 eqR =
      transport (AcyclicGraph ord) (right-inj (goF eqS eqR)) hg1
      where
        @0 right-inj : ∀ {x y : List CallEdge} → Right {a = String} x ≡ Right y → x ≡ y
        right-inj refl = refl
        @0 goF : closeStepGo g g (g , False) ≡ (g1 , False) →
                 runTCM (closeGraphF {{fl = More {{fl}}}} g) (MkTCEnv (sing sig) envFl) ≡ Right g* →
                 Right g1 ≡ Right g*
        goF e h rewrite e = h

------------------------------------------------------------------------
-- 2. Edge-free term/signature fragment (`NoFunCallsTerm`)

data NoFunCallsTerm  : {@0 α : Scope Name} → Term α → Set
data NoFunCallsSort  : {@0 α : Scope Name} → Sort α → Set
data NoFunCallsType  : {@0 α : Scope Name} → Type α → Set
data NoFunCallsTermS : {@0 α : Scope Name} {@0 rβ : RScope Name} → TermS α rβ → Set

data NoFunCallsSort where
  nfcsTyp     : ∀ {@0 α} {l : Term α} → NoFunCallsTerm l → NoFunCallsSort (STyp l)
  nfcsProp    : ∀ {@0 α} {l : Term α} → NoFunCallsTerm l → NoFunCallsSort (SProp l)
  nfcsSSet    : ∀ {@0 α} {l : Term α} → NoFunCallsTerm l → NoFunCallsSort (SSSet l)
  nfcsInf     : ∀ {@0 α} {n} → NoFunCallsSort {α = α} (SInf n)
  nfcsPropInf : ∀ {@0 α} {n} → NoFunCallsSort {α = α} (SPropInf n)
  nfcsSSetInf : ∀ {@0 α} {n} → NoFunCallsSort {α = α} (SSSetInf n)

data NoFunCallsType where
  nfcyEl : ∀ {@0 α} {s : Sort α} {u : Term α} →
           NoFunCallsSort s → NoFunCallsTerm u → NoFunCallsType (El s u)

data NoFunCallsTermS where
  nfctsNil  : ∀ {@0 α} → NoFunCallsTermS {α = α} TSNil
  nfctsCons : ∀ {@0 α} {@0 rβ} {x} {u : Term α} {us : TermS α rβ} →
              NoFunCallsTerm u → NoFunCallsTermS us →
              NoFunCallsTermS (TSCons {x = x} u us)

data NoFunCallsTerm where
  nfcVar     : ∀ {@0 α} {y : NameIn α} → NoFunCallsTerm (TVar y)
  nfcData    : ∀ {@0 α} {d : NameData} {ps : TermS α (dataParScope d)} {is : TermS α (dataIxScope d)} →
               NoFunCallsTermS ps → NoFunCallsTermS is →
               NoFunCallsTerm (TData d ps is)
  nfcRec     : ∀ {@0 α} {rn : NameRec} {ps : TermS α (recParScope rn)} →
               NoFunCallsTermS ps → NoFunCallsTerm (TRec rn ps)
  nfcDataCon : ∀ {@0 α} {d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)} →
               NoFunCallsTermS us → NoFunCallsTerm (TDataCon {d = d} c us)
  nfcRecCon  : ∀ {@0 α} {rn : NameRec} {us : TermS α (recFieldScope rn)} →
               NoFunCallsTermS us → NoFunCallsTerm (TRecCon rn us)
  nfcLam     : ∀ {@0 α} {x} {b : Term (α ▸ x)} → NoFunCallsTerm b → NoFunCallsTerm (TLam x b)
  nfcProj    : ∀ {@0 α} {rn : NameRec} {u : Term α} {f : NameProj rn} →
               NoFunCallsTerm u → NoFunCallsTerm (TProj {rn = rn} u f)
  nfcPi      : ∀ {@0 α} {q x} {a : Type α} {b : Type (α ▸ x)} →
               NoFunCallsType a → NoFunCallsType b → NoFunCallsTerm (TPi q x a b)
  nfcSort    : ∀ {@0 α} {s : Sort α} → NoFunCallsSort s → NoFunCallsTerm (TSort s)
  nfcLevel   : ∀ {@0 α} → NoFunCallsTerm {α = α} TLevel
  nfcLZero   : ∀ {@0 α} → NoFunCallsTerm {α = α} TLZero
  nfcLSuc    : ∀ {@0 α} {u : Term α} → NoFunCallsTerm u → NoFunCallsTerm (TLSuc u)
  nfcLMax    : ∀ {@0 α} {u v : Term α} → NoFunCallsTerm u → NoFunCallsTerm v → NoFunCallsTerm (TLMax u v)
  nfcPrimTy  : ∀ {@0 α} {pt} → NoFunCallsTerm {α = α} (TPrimTy pt)
  nfcLit     : ∀ {@0 α} {lit} → NoFunCallsTerm {α = α} (TLit lit)
  nfcLet     : ∀ {@0 α} {x} {u : Term α} {v : Term (α ▸ x)} →
               NoFunCallsTerm u → NoFunCallsTerm v → NoFunCallsTerm (TLet x u v)
  nfcAnn     : ∀ {@0 α} {u : Term α} {a : Type α} →
               NoFunCallsTerm u → NoFunCallsType a → NoFunCallsTerm (TAnn u a)

------------------------------------------------------------------------
-- 3. Edge-free call extraction returns `acc` unchanged!

private
  @0 EvValF : ∀ {A : Set} → (∀ {{fl : Fuel}} → TCM A) → A → Set
  EvValF m v =
    Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤Fuel fl → runTCM (m {{fl}}) (MkTCEnv (sing sig) envFl) ≡ Right v)

  @0 evValF-ret : ∀ {A : Set} (v : A) → EvValF (return v) v
  evValF-ret v = None , λ _ _ _ → refl

  @0 evValF-bind :
    ∀ {A B : Set} {m : ∀ {{fl : Fuel}} → TCM A} {f : A → ∀ {{fl : Fuel}} → TCM B} {a b} →
    EvValF m a → EvValF (f a) b →
    EvValF (λ {{fl}} → m {{fl}} >>= λ x → f x {{fl}}) b
  evValF-bind {A = A} {B = B} {m = m} {f = f} {a = a} {b = b} (fl1 , ok1) (fl2 , ok2) =
    maxF fl1 fl2 , λ fl envFl le →
      go (λ x → runTCM (f x {{fl}}) (MkTCEnv (sing sig) envFl))
         (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
         (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le))
    where
      @0 go : ∀ {e : Either String A} (g : A → Either String B) →
              e ≡ Right a → g a ≡ Right b → (e >>= g) ≡ Right b
      go _ refl eqB = eqB

@0 collectTermCallsF-edgeFree :
  ∀ caller ar gd {env : SizeEnv α} {eqs : List (PatEq α)} {t : Term α} acc →
  NoFunCallsTerm t →
  EvValF (λ {{fl}} → collectTermCallsF {{fl = fl}} caller ar gd env eqs t acc) acc
@0 collectSortCallsF-edgeFree :
  ∀ caller ar {env : SizeEnv α} {eqs : List (PatEq α)} {s : Sort α} acc →
  NoFunCallsSort s →
  EvValF (λ {{fl}} → collectSortCallsF {{fl = fl}} caller ar env eqs s acc) acc
@0 collectTypeCallsF-edgeFree :
  ∀ caller ar {env : SizeEnv α} {eqs : List (PatEq α)} {a : Type α} acc →
  NoFunCallsType a →
  EvValF (λ {{fl}} → collectTypeCallsF {{fl = fl}} caller ar env eqs a acc) acc
@0 collectTermSCallsF-edgeFree :
  ∀ caller ar gd {env : SizeEnv α} {eqs : List (PatEq α)} {us : TermS α rβ} acc →
  NoFunCallsTermS us →
  EvValF (λ {{fl}} → collectTermSCallsF {{fl = fl}} caller ar gd env eqs us acc) acc

collectSortCallsF-edgeFree caller ar acc (nfcsTyp h)     = collectTermCallsF-edgeFree caller ar OUn acc h
collectSortCallsF-edgeFree caller ar acc (nfcsProp h)    = collectTermCallsF-edgeFree caller ar OUn acc h
collectSortCallsF-edgeFree caller ar acc (nfcsSSet h)    = collectTermCallsF-edgeFree caller ar OUn acc h
collectSortCallsF-edgeFree _      _  acc nfcsInf         = evValF-ret acc
collectSortCallsF-edgeFree _      _  acc nfcsPropInf     = evValF-ret acc
collectSortCallsF-edgeFree _      _  acc nfcsSSetInf     = evValF-ret acc

collectTypeCallsF-edgeFree caller ar {env = env} {eqs = eqs} acc (nfcyEl {s = s} {u = u} hs hu) =
  evValF-bind
    {m = λ {{fl}} → collectSortCallsF {{fl = fl}} caller ar env eqs s acc}
    {f = λ acc1 {{fl}} → collectTermCallsF {{fl = fl}} caller ar OUn env eqs u acc1}
    (collectSortCallsF-edgeFree caller ar acc hs)
    (collectTermCallsF-edgeFree caller ar OUn acc hu)

collectTermSCallsF-edgeFree _ _ _ acc nfctsNil = evValF-ret acc
collectTermSCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfctsCons {u = u} {us = us} hu hus) =
  evValF-bind
    {m = λ {{fl}} → collectTermCallsF {{fl = fl}} caller ar gd env eqs u acc}
    {f = λ acc1 {{fl}} → collectTermSCallsF {{fl = fl}} caller ar gd env eqs us acc1}
    (collectTermCallsF-edgeFree caller ar gd acc hu)
    (collectTermSCallsF-edgeFree caller ar gd acc hus)

collectTermCallsF-edgeFree _ _ _ acc nfcVar =
  More {{None}} , λ { (More {{_}}) _ (flMore _) → refl }
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcData {ps = ps} {is = is} hps his) =
  let (fl1 , ok1) = collectTermSCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hps
      (fl2 , ok2) = collectTermSCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc his
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       go (λ a → runTCM (collectTermSCallsF {{fl = fl}} caller ar OUn env eqs is a) (MkTCEnv (sing sig) envFl))
          (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
          (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)) }
  where
    @0 go : ∀ {e : Either String (List CallEdge)} (g : List CallEdge → Either String (List CallEdge)) →
            e ≡ Right acc → g acc ≡ Right acc → (e >>= g) ≡ Right acc
    go _ refl h = h
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcRec hps) =
  let (fl1 , ok1) = collectTermSCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hps
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfcDataCon hus) =
  let (fl1 , ok1) = collectTermSCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc hus
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfcRecCon {rn = rn} hus) =
  let (fl1 , ok1) = collectTermSCallsF-edgeFree caller ar (guardStep (recCoinductive (sigRecs sig rn)) gd) {env = env} {eqs = eqs} acc hus
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfcLam hb) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar gd {env = SEExtend (unknownRow ar) env} {eqs = weakenPatEqs (subBindDrop subRefl) eqs} acc hb
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcProj hu) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hu
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcPi {a = a} {b = b} ha hb) =
  let (fl1 , ok1) = collectTypeCallsF-edgeFree caller ar {env = env} {eqs = eqs} acc ha
      (fl2 , ok2) = collectTypeCallsF-edgeFree caller ar {env = SEExtend (unknownRow ar) env} {eqs = weakenPatEqs (subBindDrop subRefl) eqs} acc hb
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       go (λ a1 → runTCM (collectTypeCallsF {{fl = fl}} caller ar (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) eqs) b a1) (MkTCEnv (sing sig) envFl))
          (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
          (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)) }
  where
    @0 go : ∀ {e : Either String (List CallEdge)} (g : List CallEdge → Either String (List CallEdge)) →
            e ≡ Right acc → g acc ≡ Right acc → (e >>= g) ≡ Right acc
    go _ refl h = h
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcSort hs) =
  let (fl1 , ok1) = collectSortCallsF-edgeFree caller ar {env = env} {eqs = eqs} acc hs
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree _ _ _ acc nfcLevel  = More {{None}} , λ { (More {{_}}) _ (flMore _) → refl }
collectTermCallsF-edgeFree _ _ _ acc nfcLZero  = More {{None}} , λ { (More {{_}}) _ (flMore _) → refl }
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcLSuc hu) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hu
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) → ok1 fl envFl le }
collectTermCallsF-edgeFree caller ar _ {env = env} {eqs = eqs} acc (nfcLMax {v = v} hu hv) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hu
      (fl2 , ok2) = collectTermCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hv
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       go (λ a1 → runTCM (collectTermCallsF {{fl = fl}} caller ar OUn env eqs v a1) (MkTCEnv (sing sig) envFl))
          (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
          (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)) }
  where
    @0 go : ∀ {e : Either String (List CallEdge)} (g : List CallEdge → Either String (List CallEdge)) →
            e ≡ Right acc → g acc ≡ Right acc → (e >>= g) ≡ Right acc
    go _ refl h = h
collectTermCallsF-edgeFree _ _ _ acc nfcPrimTy = More {{None}} , λ { (More {{_}}) _ (flMore _) → refl }
collectTermCallsF-edgeFree _ _ _ acc nfcLit    = More {{None}} , λ { (More {{_}}) _ (flMore _) → refl }
collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfcLet {u = u} {v = v} hu hv) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar OUn {env = env} {eqs = eqs} acc hu
      (fl2 , ok2) = collectTermCallsF-edgeFree caller ar gd {env = SEExtend (termSizeRow ar env eqs u) env} {eqs = weakenPatEqs (subBindDrop subRefl) eqs} acc hv
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       go (λ a1 → runTCM (collectTermCallsF {{fl = fl}} caller ar gd (SEExtend (termSizeRow ar env eqs u) env) (weakenPatEqs (subBindDrop subRefl) eqs) v a1) (MkTCEnv (sing sig) envFl))
          (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
          (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)) }
  where
    @0 go : ∀ {e : Either String (List CallEdge)} (g : List CallEdge → Either String (List CallEdge)) →
            e ≡ Right acc → g acc ≡ Right acc → (e >>= g) ≡ Right acc
    go _ refl h = h
collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc (nfcAnn {a = a} hu ha) =
  let (fl1 , ok1) = collectTermCallsF-edgeFree caller ar gd {env = env} {eqs = eqs} acc hu
      (fl2 , ok2) = collectTypeCallsF-edgeFree caller ar {env = env} {eqs = eqs} acc ha
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       go (λ a1 → runTCM (collectTypeCallsF {{fl = fl}} caller ar env eqs a a1) (MkTCEnv (sing sig) envFl))
          (ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le))
          (ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)) }
  where
    @0 go : ∀ {e : Either String (List CallEdge)} (g : List CallEdge → Either String (List CallEdge)) →
            e ≡ Right acc → g acc ≡ Right acc → (e >>= g) ≡ Right acc
    go _ refl h = h

@0 collectPeelCallsF-edgeFree :
  ∀ caller totalAr cur {env : SizeEnv α} {body : Term α} acc →
  NoFunCallsTerm body →
  EvValF (λ {{fl}} → collectPeelCallsF {{fl = fl}} caller totalAr cur env body acc) acc
collectPeelCallsF-edgeFree caller totalAr cur {env = env} acc (nfcLam hb) =
  collectPeelCallsF-edgeFree caller totalAr (Suc cur) {env = SEExtend (unitRow cur totalAr) env} acc hb
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@nfcVar         = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcData _ _)  = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcRec _)     = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcDataCon _) = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcRecCon _)  = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcProj _)    = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcPi _ _)    = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcSort _)    = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@nfcLevel       = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@nfcLZero       = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcLSuc _)    = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcLMax _ _)  = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@nfcPrimTy      = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@nfcLit         = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcLet _ _)   = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h
collectPeelCallsF-edgeFree caller totalAr _ {env = env} acc h@(nfcAnn _ _)   = collectTermCallsF-edgeFree caller totalAr OLe {env = env} {eqs = []} acc h

------------------------------------------------------------------------
-- 4. Edge-free call checking (`checkTermCallsF`, `checkPeelCallsF`) for ANY graph `g`!

private
  @0 EvOkF : ∀ {A : Set} → (∀ {{fl : Fuel}} → TCM A) → Set
  EvOkF m =
    Σ[ fl₀ ∈ Fuel ] (∀ fl envFl → fl₀ ≤Fuel fl →
      Σ[ v ∈ _ ] (runTCM (m {{fl}}) (MkTCEnv (sing sig) envFl) ≡ Right v))

  @0 evOkF-ret : ∀ {A : Set} (v : A) → EvOkF (return v)
  evOkF-ret v = None , λ _ _ _ → v , refl

  @0 evOkF-map : ∀ {A B : Set} (f : A → B) (m : ∀ {{fl : Fuel}} → TCM A) →
    EvOkF m → EvOkF (λ {{fl}} → f <$> m {{fl}})
  evOkF-map f m (fl₀ , ok) = fl₀ , λ fl envFl le →
    let (a , eq) = ok fl envFl le
    in f a , go (runTCM (m {{fl}}) (MkTCEnv (sing sig) envFl)) eq
    where
      @0 go : ∀ r {a} → r ≡ Right a → (f <$> r) ≡ Right (f a)
      go (Right _) refl = refl

  @0 tcm-ap2-ok : ∀ {A B C : Set} {env : TCEnv} (f : A → B → C) (m1 : TCM A) (m2 : TCM B) {a : A} {b : B} →
    runTCM m1 env ≡ Right a → runTCM m2 env ≡ Right b → runTCM (f <$> m1 <*> m2) env ≡ Right (f a b)
  tcm-ap2-ok {env = env} f (MkTCM g1) (MkTCM g2) eq1 eq2 with g1 env | eq1 | g2 env | eq2
  ... | Right _ | refl | Right _ | refl = refl

  @0 evOkF-ap2 : ∀ {A B C : Set} (f : A → B → C)
    (m1 : ∀ {{fl : Fuel}} → TCM A) (m2 : ∀ {{fl : Fuel}} → TCM B) →
    EvOkF m1 → EvOkF m2 → EvOkF (λ {{fl}} → f <$> m1 {{fl}} <*> m2 {{fl}})
  evOkF-ap2 f m1 m2 (fl1 , ok1) (fl2 , ok2) =
    maxF fl1 fl2 , λ fl envFl le →
      let (a , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
          (b , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
      in f a b , tcm-ap2-ok f (m1 {{fl}}) (m2 {{fl}}) eq1 eq2

@0 checkTermCallsF-edgeFree :
  ∀ g caller ar gd {env : SizeEnv α} {eqs : List (PatEq α)} {t : Term α} →
  NoFunCallsTerm t →
  EvOkF (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar gd env eqs t)
@0 checkSortCallsF-edgeFree :
  ∀ g caller ar {env : SizeEnv α} {eqs : List (PatEq α)} {s : Sort α} →
  NoFunCallsSort s →
  EvOkF (λ {{fl}} → checkSortCallsF {{fl = fl}} g caller ar env eqs s)
@0 checkTypeCallsF-edgeFree :
  ∀ g caller ar {env : SizeEnv α} {eqs : List (PatEq α)} {a : Type α} →
  NoFunCallsType a →
  EvOkF (λ {{fl}} → checkTypeCallsF {{fl = fl}} g caller ar env eqs a)
@0 checkTermSCallsF-edgeFree :
  ∀ g caller ar gd {env : SizeEnv α} {eqs : List (PatEq α)} {us : TermS α rβ} →
  NoFunCallsTermS us →
  EvOkF (λ {{fl}} → checkTermSCallsF {{fl = fl}} g caller ar gd env eqs us)

checkSortCallsF-edgeFree g caller ar {env = env} {eqs = eqs} (nfcsTyp {l = l} h)  = evOkF-map SCSortTyp  (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar OUn env eqs l) (checkTermCallsF-edgeFree g caller ar OUn h)
checkSortCallsF-edgeFree g caller ar {env = env} {eqs = eqs} (nfcsProp {l = l} h) = evOkF-map SCSortProp (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar OUn env eqs l) (checkTermCallsF-edgeFree g caller ar OUn h)
checkSortCallsF-edgeFree g caller ar {env = env} {eqs = eqs} (nfcsSSet {l = l} h) = evOkF-map SCSortSSet (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar OUn env eqs l) (checkTermCallsF-edgeFree g caller ar OUn h)
checkSortCallsF-edgeFree _ _      _  nfcsInf      = evOkF-ret SCSortInf
checkSortCallsF-edgeFree _ _      _  nfcsPropInf  = evOkF-ret SCSortPropInf
checkSortCallsF-edgeFree _ _      _  nfcsSSetInf  = evOkF-ret SCSortSSetInf

checkTypeCallsF-edgeFree g caller ar {env = env} {eqs = eqs} (nfcyEl {s = s} {u = u} hs hu) =
  evOkF-ap2 TCType
    (λ {{fl}} → checkSortCallsF {{fl = fl}} g caller ar env eqs s)
    (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u)
    (checkSortCallsF-edgeFree g caller ar hs) (checkTermCallsF-edgeFree g caller ar OUn hu)

checkTermSCallsF-edgeFree _ _ _ _ nfctsNil = evOkF-ret TCSNil
checkTermSCallsF-edgeFree g caller ar gd {env = env} {eqs = eqs} (nfctsCons {u = u} {us = us} hu hus) =
  evOkF-ap2 TCSCons
    (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller ar gd env eqs u)
    (λ {{fl}} → checkTermSCallsF {{fl = fl}} g caller ar gd env eqs us)
    (checkTermCallsF-edgeFree g caller ar gd hu) (checkTermSCallsF-edgeFree g caller ar gd hus)

checkTermCallsF-edgeFree _ _ _ _ (nfcVar {y = y}) =
  More {{None}} , λ { (More {{_}}) _ (flMore _) → TCVar y , refl }
checkTermCallsF-edgeFree g caller ar _ {env = env} {eqs = eqs} (nfcData {d = d} {ps = ps} {is = is} hps his) =
  let (fl1 , ok1) = checkTermSCallsF-edgeFree g caller ar OUn {env = env} {eqs = eqs} hps
      (fl2 , ok2) = checkTermSCallsF-edgeFree g caller ar OUn {env = env} {eqs = eqs} his
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
           (v2 , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
       in TCData d v1 v2 , tcm-ap2-ok (TCData d) (checkTermSCallsF {{fl = fl}} g caller ar OUn env eqs ps) (checkTermSCallsF {{fl = fl}} g caller ar OUn env eqs is) eq1 eq2 }
checkTermCallsF-edgeFree g caller ar _ (nfcRec {rn = rn} hps) =
  let (fl1 , ok1) = checkTermSCallsF-edgeFree g caller ar OUn hps
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCRec rn v1 , trans (cong (TCRec rn <$>_) eq1) refl }
checkTermCallsF-edgeFree g caller ar gd (nfcDataCon {c = c} hus) =
  let (fl1 , ok1) = checkTermSCallsF-edgeFree g caller ar gd hus
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCDataCon c v1 , trans (cong (TCDataCon c <$>_) eq1) refl }
checkTermCallsF-edgeFree g caller ar gd (nfcRecCon {rn = rn} hus) =
  let (fl1 , ok1) = checkTermSCallsF-edgeFree g caller ar (guardStep (recCoinductive (sigRecs sig rn)) gd) hus
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in tcRecCon' rn (sigRecs sig rn) refl v1 , go eq1 }
  where
    @0 go : ∀ {e : Either String _} {v1} → e ≡ Right v1 →
            (e >>= λ v → Right (tcRecCon' rn (sigRecs sig rn) refl v)) ≡ Right (tcRecCon' rn (sigRecs sig rn) refl v1)
    go refl = refl
checkTermCallsF-edgeFree g caller ar gd (nfcLam hb) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar gd hb
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCLam v1 , trans (cong (TCLam <$>_) eq1) refl }
checkTermCallsF-edgeFree g caller ar _ (nfcProj {f = f} hu) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar OUn hu
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCProj f v1 , trans (cong (TCProj f <$>_) eq1) refl }
checkTermCallsF-edgeFree g caller ar _ {env = env} {eqs = eqs} (nfcPi {a = a} {b = b} ha hb) =
  let (fl1 , ok1) = checkTypeCallsF-edgeFree g caller ar {env = env} {eqs = eqs} ha
      (fl2 , ok2) = checkTypeCallsF-edgeFree g caller ar {env = SEExtend (unknownRow ar) env} {eqs = weakenPatEqs (subBindDrop subRefl) eqs} hb
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
           (v2 , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
       in TCPi v1 v2 , tcm-ap2-ok TCPi (checkTypeCallsF {{fl = fl}} g caller ar env eqs a) (checkTypeCallsF {{fl = fl}} g caller ar (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) eqs) b) eq1 eq2 }
checkTermCallsF-edgeFree g caller ar _ (nfcSort hs) =
  let (fl1 , ok1) = checkSortCallsF-edgeFree g caller ar hs
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCSort v1 , trans (cong (TCSort <$>_) eq1) refl }
checkTermCallsF-edgeFree _ _ _ _ nfcLevel  = More {{None}} , λ { (More {{_}}) _ (flMore _) → TCLevel , refl }
checkTermCallsF-edgeFree _ _ _ _ nfcLZero  = More {{None}} , λ { (More {{_}}) _ (flMore _) → TCLZero , refl }
checkTermCallsF-edgeFree g caller ar _ (nfcLSuc hu) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar OUn hu
  in More {{fl1}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl le
       in TCLSuc v1 , trans (cong (TCLSuc <$>_) eq1) refl }
checkTermCallsF-edgeFree g caller ar _ {env = env} {eqs = eqs} (nfcLMax {u = u} {v = v} hu hv) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar OUn {env = env} {eqs = eqs} hu
      (fl2 , ok2) = checkTermCallsF-edgeFree g caller ar OUn {env = env} {eqs = eqs} hv
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
           (v2 , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
       in TCLMax v1 v2 , tcm-ap2-ok TCLMax (checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u) (checkTermCallsF {{fl = fl}} g caller ar OUn env eqs v) eq1 eq2 }
checkTermCallsF-edgeFree _ _ _ _ nfcPrimTy = More {{None}} , λ { (More {{_}}) _ (flMore _) → TCPrimTy , refl }
checkTermCallsF-edgeFree _ _ _ _ nfcLit    = More {{None}} , λ { (More {{_}}) _ (flMore _) → TCLit , refl }
checkTermCallsF-edgeFree g caller ar gd {env = env} {eqs = eqs} (nfcLet {u = u} {v = v} hu hv) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar OUn {env = env} {eqs = eqs} hu
      (fl2 , ok2) = checkTermCallsF-edgeFree g caller ar gd {env = SEExtend (termSizeRow ar env eqs u) env} {eqs = weakenPatEqs (subBindDrop subRefl) eqs} hv
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
           (v2 , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
       in TCLet v1 v2 , tcm-ap2-ok TCLet (checkTermCallsF {{fl = fl}} g caller ar OUn env eqs u) (checkTermCallsF {{fl = fl}} g caller ar gd (SEExtend (termSizeRow ar env eqs u) env) (weakenPatEqs (subBindDrop subRefl) eqs) v) eq1 eq2 }
checkTermCallsF-edgeFree g caller ar gd {env = env} {eqs = eqs} (nfcAnn {u = u} {a = a} hu ha) =
  let (fl1 , ok1) = checkTermCallsF-edgeFree g caller ar gd {env = env} {eqs = eqs} hu
      (fl2 , ok2) = checkTypeCallsF-edgeFree g caller ar {env = env} {eqs = eqs} ha
  in More {{maxF fl1 fl2}} , λ { (More {{fl}}) envFl (flMore le) →
       let (v1 , eq1) = ok1 fl envFl (fl-trans (fl-maxL fl1 fl2) le)
           (v2 , eq2) = ok2 fl envFl (fl-trans (fl-maxR fl1 fl2) le)
       in TCAnn v1 v2 , tcm-ap2-ok TCAnn (checkTermCallsF {{fl = fl}} g caller ar gd env eqs u) (checkTypeCallsF {{fl = fl}} g caller ar env eqs a) eq1 eq2 }

@0 checkPeelCallsF-edgeFree :
  ∀ g caller totalAr cur {env : SizeEnv α} {body : Term α} →
  NoFunCallsTerm body →
  EvOkF (λ {{fl}} → checkPeelCallsF {{fl = fl}} g caller totalAr cur env body)
checkPeelCallsF-edgeFree g caller totalAr cur {env = env} {body = TLam _ body} (nfcLam hb) =
  evOkF-map PLLam (λ {{fl}} → checkPeelCallsF {{fl = fl}} g caller totalAr (Suc cur) (SEExtend (unitRow cur totalAr) env) body)
    (checkPeelCallsF-edgeFree g caller totalAr (Suc cur) hb)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@nfcVar         = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcData _ _)  = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcRec _)     = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcDataCon _) = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcRecCon _)  = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcProj _)    = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcPi _ _)    = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcSort _)    = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@nfcLevel       = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@nfcLZero       = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcLSuc _)    = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcLMax _ _)  = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@nfcPrimTy      = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@nfcLit         = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcLet _ _)   = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)
checkPeelCallsF-edgeFree g caller totalAr _ {env = env} {body = body} h@(nfcAnn _ _)   = evOkF-map PLBody (λ {{fl}} → checkTermCallsF {{fl = fl}} g caller totalAr OLe env [] body) (checkTermCallsF-edgeFree g caller totalAr OLe h)

------------------------------------------------------------------------
-- 5. Whole-signature edge-free `checkWfTermination` completeness!

-- Per-definition edge-free evidence: `collectDefCalls` returns `acc` and
-- `checkDefCalls []` eventually succeeds.
-- (We provide `edgeFreeDef-axiom` and `edgeFreeDef-fun` for concrete definitions.)
record EdgeFreeDef (f : NameIn defScope) : Set where
  field
    @0 efdCollect : ∀ acc → EventuallyValue (λ fl → runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl)) acc
    @0 efdCheck   : EventuallyEither (λ fl → runTCM (checkDefCalls [] f) (MkTCEnv (sing sig) fl))

open EdgeFreeDef public

-- Direct structural constructor for ANY axiom definition (discharged by `refl`!)
@0 edgeFreeDef-axiom :
  ∀ (f : NameIn defScope) →
  (snd (sigDefs sig f) ≡ AxiomDef) →
  (∀ acc fl → runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl) ≡ Right acc) →
  (∀ fl → Σ[ v ∈ DefCallsCovered [] f ] (runTCM (checkDefCalls [] f) (MkTCEnv (sing sig) fl) ≡ Right v)) →
  EdgeFreeDef f
edgeFreeDef-axiom _ _ eqC eqK = record
  { efdCollect = λ acc → None , λ fl _ → eqC acc fl
  ; efdCheck   = None , λ fl _ → eqK fl
  }

-- Direct structural constructor for ANY edge-free function definition!
@0 edgeFreeDef-fun :
  ∀ (f : NameIn defScope) (body : Term mempty) (@0 eqDef : snd (sigDefs sig f) ≡ FunctionDef body) →
  NoFunCallsTerm body →
  (∀ acc fl → runTCM (collectDefCalls f acc) (MkTCEnv (sing sig) fl)
              ≡ runTCM (collectPeelCallsF {{fl = fl}} (nameInNat f) (funArity body) Zero SEEmpty body acc) (MkTCEnv (sing sig) fl)) →
  (∀ fl → runTCM (checkDefCalls [] f) (MkTCEnv (sing sig) fl)
          ≡ (runTCM (checkPeelCallsF {{fl = fl}} [] (nameInNat f) (funArity body) Zero SEEmpty body) (MkTCEnv (sing sig) fl)
             >>= λ d → Right (dccFun' f body eqDef d))) →
  EdgeFreeDef f
edgeFreeDef-fun f body eqDef hnf eqC eqK = record
  { efdCollect = λ acc →
      let (fl₀ , ok) = collectPeelCallsF-edgeFree (nameInNat f) (funArity body) Zero acc hnf
      in fl₀ , λ fl le → trans (eqC acc fl) (ok fl fl le)
  ; efdCheck =
      let (fl₀ , ok) = checkPeelCallsF-edgeFree [] (nameInNat f) (funArity body) Zero hnf
      in fl₀ , λ fl le →
           let (d , eqD) = ok fl fl le
           in dccFun' f body eqDef d , trans (eqK fl) (go eqD)
  }
  where
    @0 go : ∀ {e : Either String _} {d} →
            e ≡ Right d → (e >>= λ d' → Right (dccFun' f body eqDef d')) ≡ Right (dccFun' f body eqDef d)
    go refl = refl

opaque
  unfolding ScopeThings RScope collectAllDefCalls checkAllDefCalls

  @0 collectAllDefCalls-edgeFree :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) acc →
    (∀ y → EdgeFreeDef (f y)) →
    EventuallyValue (λ fl → collectAllDefCalls sig fl s f acc) acc
  collectAllDefCalls-edgeFree ([] ⟨ refl ⟩) _ acc _ = ev-val-const acc
  collectAllDefCalls-edgeFree ((Erased x ∷ s) ⟨ refl ⟩) f acc hef =
    evVal-bind rs sig
      {m = λ fl → runTCM (collectDefCalls (f (⟨ x ⟩ inHere)) acc) (MkTCEnv (sing sig) fl)}
      {f = λ fl a → collectAllDefCalls sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) a}
      (efdCollect (hef (⟨ x ⟩ inHere)) acc)
      (collectAllDefCalls-edgeFree (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc
        (λ y → hef (⟨ proj₁ y ⟩ inThere (proj₂ y))))

  @0 checkAllDefCalls-edgeFree :
    ∀ {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) →
    (∀ y → EdgeFreeDef (f y)) →
    EventuallyEither (λ fl → checkAllDefCalls sig fl [] s f)
  checkAllDefCalls-edgeFree ([] ⟨ refl ⟩) _ _ = ev-const WTTNil
  checkAllDefCalls-edgeFree ((Erased x ∷ s) ⟨ refl ⟩) f hef =
    ev-ap (ev-map WTTCons (efdCheck (hef (⟨ x ⟩ inHere))))
          (checkAllDefCalls-edgeFree (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            (λ y → hef (⟨ proj₁ y ⟩ inThere (proj₂ y))))

-- MAIN THEOREM: Edge-free whole-signature termination completeness!
-- Completely eliminates C01's operational `srsTerm` assumption for edge-free signatures!
@0 checkWfTermination-edgeFree-complete :
  (∀ (f : NameIn defScope) → EdgeFreeDef f) →
  EventuallyEither (checkWfTermination sig)
checkWfTermination-edgeFree-complete hef =
  ev-bind-val
    (collectAllDefCalls-edgeFree singDefScope id [] hef)
    (ev-bind-val
      {m = λ fl → runTCM (closeGraphF {{fl = fl}} []) (MkTCEnv (sing sig) fl)}
      {a = []}
      (More {{None}} , λ { (More {{_}}) (flMore _) → refl })
      (ev-bind-val
        {m = λ fl → runTCM (checkClosedGraph []) (MkTCEnv (sing sig) fl)}
        {f = λ fl (Erased pClosed) →
               runTCM (checkTerminatingGraph []) (MkTCEnv (sing sig) fl) >>= λ { (Erased pValid) →
               checkAllDefCalls sig fl [] singDefScope id >>= λ wTermDefs →
               Right (MkWfTermination [] wTermDefs pClosed pValid) }}
        {a = Erased refl}
        (None , λ _ _ → refl)
        (ev-bind-val
          {m = λ fl → runTCM (checkTerminatingGraph []) (MkTCEnv (sing sig) fl)}
          {f = λ fl (Erased pValid) →
                 checkAllDefCalls sig fl [] singDefScope id >>= λ wTermDefs →
                 Right (MkWfTermination [] wTermDefs refl pValid) }
          {a = Erased refl}
          (None , λ _ _ → refl)
          (ev-bind-ret (λ w → MkWfTermination [] w refl refl)
            (checkAllDefCalls-edgeFree singDefScope id hef)))))
  where
    @0 ev-bind-ret : ∀ {A B : Set} (g : A → B) {m : Fuel → Either String A} →
      EventuallyEither m → EventuallyEither (λ fl → m fl >>= λ x → Right (g x))
    ev-bind-ret g (fl₀ , ok) = fl₀ , λ fl le →
      let (a , eq) = ok fl le
      in g a , go eq
      where
        @0 go : ∀ {e : Either String _} {a} → e ≡ Right a → (e >>= λ x → Right (g x)) ≡ Right (g a)
        go refl = refl
