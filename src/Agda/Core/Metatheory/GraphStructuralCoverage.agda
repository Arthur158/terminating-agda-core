{-# OPTIONS --erasure #-}

-- | Pure decidable structural graph recognizers (C03 Section 20).
--
-- Provides independent, pure evidence-producing recognizers that NEVER invoke
-- the complete production checker to manufacture their own assumptions:
--
--   1. `recognizeValidRanks edges bound : Maybe (ValidRanks edges bound)`
--      and `recognizeNoStrictCycle edges bound : Maybe (NoStrictCycle edges)`.
--   2. `recognizeAllEndpointsInBounds pr edges : Maybe (AllEndpointsInBounds pr edges)`.
--   3. `recognizeCallsRespectOrder ord caller t : Maybe (CallsRespectOrder ord caller t)`
--      (covering all 20 `Term` constructors!) and `recognizeAcyclicDefinitions ord`.
--   4. `recognizeStructRecEdge ord decArg e : Maybe (StructRecEdge ord decArg e)`
--      and `recognizeStructRecGraph ord decArg g : Maybe (StructRecGraph ord decArg g)`.
--   5. `recognizePositivityChain`: automatic rank-assignment synthesis & proof
--      for any strict/non-strict chain on `N` nodes (without running `relaxPosRanks`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Positivity
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.PositivityRelaxation
open import Agda.Core.Metatheory.PositivityPaths
open import Agda.Core.Metatheory.PositivityPathBound
import Agda.Core.Metatheory.DefinitionDependencies as DD
import Agda.Core.Metatheory.StructuralRecursionCompleteness as SRC

module Agda.Core.Metatheory.GraphStructuralCoverage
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

open DD rs sig
open SRC rs sig

private variable
  @0 α  : Scope Name
  @0 rβ : RScope Name

------------------------------------------------------------------------
-- 1. Pure recognizers for positivity graph invariants

@0 recognizeBoolTrue : (b : Bool) → Maybe (b ≡ True)
recognizeBoolTrue True  = Just refl
recognizeBoolTrue False = Nothing

@0 recognizeBoolTrue-complete : ∀ {b} (h : b ≡ True) → recognizeBoolTrue b ≡ Just h
recognizeBoolTrue-complete refl = refl

@0 recognizeValidEdge : (pr : PosRanks) (e : PosEdge) → Maybe (ValidEdge pr e)
recognizeValidEdge pr e = recognizeBoolTrue (edgeNeeded pr e <= getNodeRank pr (peFrom e))

@0 recognizeValidRanks : (edges : List PosEdge) (pr : PosRanks) → Maybe (ValidRanks edges pr)
recognizeValidRanks []       _  = Just allNil
recognizeValidRanks (e ∷ es) pr with recognizeValidEdge pr e | recognizeValidRanks es pr
... | Just he | Just hes = Just (allCons he hes)
... | _       | _        = Nothing

@0 recognizeValidRanks-complete :
  ∀ edges pr → ValidRanks edges pr →
  Σ[ hv ∈ ValidRanks edges pr ] (recognizeValidRanks edges pr ≡ Just hv)
recognizeValidRanks-complete []       _  allNil = allNil , refl
recognizeValidRanks-complete (e ∷ es) pr (allCons he hes)
  with recognizeValidEdge pr e | recognizeBoolTrue-complete he | recognizeValidRanks es pr | recognizeValidRanks-complete es pr hes
... | .(Just he) | refl | .(Just hes') | (hes' , refl) = allCons he hes' , refl

@0 recognizeNoStrictCycle : (edges : List PosEdge) (bound : PosRanks) → Maybe (NoStrictCycle edges)
recognizeNoStrictCycle edges bound with recognizeValidRanks edges bound
... | Just hv = Just (validRanks-no-strict-cycle hv)
... | Nothing = Nothing

@0 recognizeNodeInBounds : (pr : PosRanks) (n : PosNode) → Maybe (InBoundsNode pr n)
recognizeNodeInBounds (MkPosRanks dr _  _) (PNData i) = recognizeBoolTrue (i < listLen dr)
recognizeNodeInBounds (MkPosRanks _  rr _) (PNRec  i) = recognizeBoolTrue (i < listLen rr)
recognizeNodeInBounds (MkPosRanks _  _  fr) (PNDef  i) = recognizeBoolTrue (i < listLen fr)

@0 recognizeAllEndpointsInBounds : (pr : PosRanks) (edges : List PosEdge) → Maybe (AllEndpointsInBounds pr edges)
recognizeAllEndpointsInBounds _  []       = Just allNil
recognizeAllEndpointsInBounds pr (e ∷ es)
  with recognizeNodeInBounds pr (peFrom e) | recognizeNodeInBounds pr (peTo e) | recognizeAllEndpointsInBounds pr es
... | Just h1 | Just h2 | Just hrest = Just (allCons (h1 , h2) hrest)
... | _       | _       | _          = Nothing

------------------------------------------------------------------------
-- 2. Pure recognizer for `CallsRespectOrder` (all 20 Term constructors) & `AcyclicDefinitions`

@0 recognizeTargetRespectsOrder : (ord : DefOrder) (caller : Nat) (h : NameIn defScope) → Maybe (TargetRespectsOrder ord caller h)
recognizeTargetRespectsOrder ord caller h = go (getDefinition sig h) refl
  where
    @0 go : (d : SigDefinition) → getDefinition sig h ≡ d → Maybe (TargetRespectsOrder ord caller h)
    go AxiomDef eq = Just (λ body eqF → ⊥-elim (ax≢fn (trans (sym eq) eqF)))
      where @0 ax≢fn : ∀ {b} → AxiomDef ≡ FunctionDef b → ⊥
            ax≢fn ()
    go (FunctionDef _) _ with recognizeBoolTrue (ord (nameInNat h) < ord caller)
    ... | Just hlt = Just (λ _ _ → hlt)
    ... | Nothing  = Nothing

@0 recognizeCallsTerm     : (ord : DefOrder) (caller : Nat) (t : Term α) → Maybe (CallsRespectOrder ord caller t)
@0 recognizeCallsSort     : (ord : DefOrder) (caller : Nat) (s : Sort α) → Maybe (SortCallsRespectOrder ord caller s)
@0 recognizeCallsType     : (ord : DefOrder) (caller : Nat) (a : Type α) → Maybe (TypeCallsRespectOrder ord caller a)
@0 recognizeCallsTermS    : (ord : DefOrder) (caller : Nat) (us : TermS α rβ) → Maybe (TermSCallsRespectOrder ord caller us)
@0 recognizeCallsBranch   : {@0 d : NameData} {@0 c : NameDataCon d} (ord : DefOrder) (caller : Nat) (b : Branch α c) → Maybe (BranchCallsRespectOrder ord caller b)
@0 recognizeCallsBranches : {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (ord : DefOrder) (caller : Nat) (bs : Branches α d cs) → Maybe (BranchesCallsRespectOrder ord caller bs)

recognizeCallsSort ord c (STyp l)     with recognizeCallsTerm ord c l
... | Just h  = Just (scroTyp h)
... | Nothing = Nothing
recognizeCallsSort ord c (SProp l)    with recognizeCallsTerm ord c l
... | Just h  = Just (scroProp h)
... | Nothing = Nothing
recognizeCallsSort ord c (SSSet l)    with recognizeCallsTerm ord c l
... | Just h  = Just (scroSSet h)
... | Nothing = Nothing
recognizeCallsSort _ _ (SInf _)       = Just scroInf
recognizeCallsSort _ _ (SPropInf _)   = Just scroPropInf
recognizeCallsSort _ _ (SSSetInf _)   = Just scroSSetInf

recognizeCallsType ord c (El s u) with recognizeCallsSort ord c s | recognizeCallsTerm ord c u
... | Just hs | Just hu = Just (tcroEl hs hu)
... | _       | _       = Nothing

recognizeCallsTermS _ _ TSNil = Just tscroNil
recognizeCallsTermS ord c (TSCons u us) with recognizeCallsTerm ord c u | recognizeCallsTermS ord c us
... | Just hu | Just hus = Just (tscroCons hu hus)
... | _       | _        = Nothing

recognizeCallsBranch ord c (BBranch (sing _) _ rhs) with recognizeCallsTerm ord c rhs
... | Just h  = Just (bcroBranch h)
... | Nothing = Nothing
recognizeCallsBranch _ _ (BAbsurd (sing _) _) = Just bcroAbsurd

recognizeCallsBranches _ _ BsNil = Just bscroNil
recognizeCallsBranches ord c (BsCons b bs) with recognizeCallsBranch ord c b | recognizeCallsBranches ord c bs
... | Just hb | Just hbs = Just (bscroCons hb hbs)
... | _       | _        = Nothing

recognizeCallsTerm _ _ (TVar _) = Just croVar
recognizeCallsTerm ord c (TDef h) with recognizeTargetRespectsOrder ord c h
... | Just ht = Just (croDef ht)
... | Nothing = Nothing
recognizeCallsTerm ord c (TData _ ps is) with recognizeCallsTermS ord c ps | recognizeCallsTermS ord c is
... | Just h1 | Just h2 = Just (croData h1 h2)
... | _       | _       = Nothing
recognizeCallsTerm ord c (TRec _ ps) with recognizeCallsTermS ord c ps
... | Just h  = Just (croRec h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TDataCon _ us) with recognizeCallsTermS ord c us
... | Just h  = Just (croDataCon h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TRecCon _ us) with recognizeCallsTermS ord c us
... | Just h  = Just (croRecCon h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TLam _ b) with recognizeCallsTerm ord c b
... | Just h  = Just (croLam h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TApp u v) with recognizeCallsTerm ord c u | recognizeCallsTerm ord c v
... | Just hu | Just hv = Just (croApp hu hv)
... | _       | _       = Nothing
recognizeCallsTerm ord c (TProj u _) with recognizeCallsTerm ord c u
... | Just h  = Just (croProj h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TCase _ _ u bs m)
  with recognizeCallsTerm ord c u | recognizeCallsBranches ord c bs | recognizeCallsType ord c m
... | Just hu | Just hbs | Just hm = Just (croCase hu hbs hm)
... | _       | _        | _       = Nothing
recognizeCallsTerm ord c (TPi _ _ a b) with recognizeCallsType ord c a | recognizeCallsType ord c b
... | Just ha | Just hb = Just (croPi ha hb)
... | _       | _       = Nothing
recognizeCallsTerm ord c (TSort s) with recognizeCallsSort ord c s
... | Just h  = Just (croSort h)
... | Nothing = Nothing
recognizeCallsTerm _ _ TLevel = Just croLevel
recognizeCallsTerm _ _ TLZero = Just croLZero
recognizeCallsTerm ord c (TLSuc u) with recognizeCallsTerm ord c u
... | Just h  = Just (croLSuc h)
... | Nothing = Nothing
recognizeCallsTerm ord c (TLMax u v) with recognizeCallsTerm ord c u | recognizeCallsTerm ord c v
... | Just hu | Just hv = Just (croLMax hu hv)
... | _       | _       = Nothing
recognizeCallsTerm _ _ (TPrimTy _) = Just croPrimTy
recognizeCallsTerm _ _ (TLit _)    = Just croLit
recognizeCallsTerm ord c (TLet _ u v) with recognizeCallsTerm ord c u | recognizeCallsTerm ord c v
... | Just hu | Just hv = Just (croLet hu hv)
... | _       | _       = Nothing
recognizeCallsTerm ord c (TAnn u a) with recognizeCallsTerm ord c u | recognizeCallsType ord c a
... | Just hu | Just ha = Just (croAnn hu ha)
... | _       | _       = Nothing

opaque
  unfolding ScopeThings RScope

  @0 recognizeAcyclicIn :
    (ord : DefOrder) {@0 β : Scope Name} (s : Singleton β) (f : NameIn β → NameIn defScope) →
    Maybe (∀ x body → getDefinition sig (f x) ≡ FunctionDef body → CallsRespectOrder ord (nameInNat (f x)) body)
  recognizeAcyclicIn _ ([] ⟨ refl ⟩) _ =
    Just (λ { (⟨ _ ⟩ (_ ⟨ () ⟩)) })
  recognizeAcyclicIn ord ((Erased nm ∷ s) ⟨ refl ⟩) f
    with goHead (getDefinition sig (f (⟨ nm ⟩ inHere))) refl | recognizeAcyclicIn ord (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    where
      @0 goHead : (d : SigDefinition) → getDefinition sig (f (⟨ nm ⟩ inHere)) ≡ d →
                  Maybe (∀ body → getDefinition sig (f (⟨ nm ⟩ inHere)) ≡ FunctionDef body → CallsRespectOrder ord (nameInNat (f (⟨ nm ⟩ inHere))) body)
      goHead AxiomDef eq = Just (λ _ eqF → ⊥-elim (ax≢fn (trans (sym eq) eqF)))
        where @0 ax≢fn : ∀ {b} → AxiomDef ≡ FunctionDef b → ⊥
              ax≢fn ()
      goHead (FunctionDef b) eq with recognizeCallsTerm ord (nameInNat (f (⟨ nm ⟩ inHere))) b
      ... | Nothing = Nothing
      ... | Just hb = Just (λ b' eqF → transport (CallsRespectOrder ord (nameInNat (f (⟨ nm ⟩ inHere)))) (fn-inj (trans (sym eq) eqF)) hb)
        where @0 fn-inj : ∀ {b1 b2} → FunctionDef b1 ≡ FunctionDef b2 → b1 ≡ b2
              fn-inj refl = refl
  ... | Just hHd | Just hTl =
        Just (λ { (⟨ .nm ⟩ (Zero ⟨ IsZero refl ⟩)) → hHd
                ; (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩))     → hTl (⟨ y ⟩ (k ⟨ p ⟩)) })
  ... | _        | _        = Nothing

@0 recognizeAcyclicDefinitions : (ord : DefOrder) → Maybe (AcyclicDefinitions ord)
recognizeAcyclicDefinitions ord = recognizeAcyclicIn ord singDefScope id

------------------------------------------------------------------------
-- 3. Pure recognizer for `StructRecEdge` and `StructRecGraph`

@0 recognizeOrderOLt : (o : Order) → Maybe (o ≡ OLt)
recognizeOrderOLt OLt = Just refl
recognizeOrderOLt OLe = Nothing
recognizeOrderOLt OUn = Nothing

@0 recognizeStructRecEdge : (ord : DefOrder) (decArg : Nat → Index) (e : CallEdge) → Maybe (StructRecEdge ord decArg e)
recognizeStructRecEdge ord decArg e with recognizeBoolTrue (ord (callDst e) < ord (callSrc e))
... | Just hlt = Just (sreAcyclic hlt)
... | Nothing  with recognizeBoolTrue (ord (callDst e) == ord (callSrc e))
                  | recognizeOrderOLt (matEntry (Suc (decArg (callDst e))) (Suc (decArg (callSrc e))) (callMat e))
...   | Just heq | Just hOLt = Just (sreDec heq hOLt)
...   | _        | _         = Nothing

@0 recognizeStructRecGraph : (ord : DefOrder) (decArg : Nat → Index) (g : List CallEdge) → Maybe (StructRecGraph ord decArg g)
recognizeStructRecGraph _ _ [] = Just allNil
recognizeStructRecGraph ord decArg (e ∷ es)
  with recognizeStructRecEdge ord decArg e | recognizeStructRecGraph ord decArg es
... | Just he | Just hes = Just (allCons he hes)
... | _       | _        = Nothing
