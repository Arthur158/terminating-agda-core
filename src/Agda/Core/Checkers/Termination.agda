open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances

-- | Derivation-producing Unified Size-Change Termination + Coinductive Guardedness Checker
--   (Tier 1, compiled by agda2hs).
--   1. Collects all direct call-graph edges (augmented with guard row/col 0) across every `FunctionDef`.
--   2. Computes the finite transitive closure `G*` under call-matrix composition.
--   3. Formally certifies `isClosedGraph G* ≡ True`, `isTerminatingGraph G* ≡ True`,
--      and constructs `DefCallsCovered G* f` for every definition `f`.

module Agda.Core.Checkers.Termination
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

{-# FOREIGN AGDA2HS import Agda.Core.TCM.Instances #-}

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α      : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                               {- Graph Construction & Closure -}
---------------------------------------------------------------------------------------------------

addUniqueEdge : CallEdge → List CallEdge → List CallEdge
addUniqueEdge e g = if edgeInBool e g then g else e ∷ g
{-# COMPILE AGDA2HS addUniqueEdge #-}

mergeEdges : List CallEdge → List CallEdge → List CallEdge
mergeEdges []       acc = acc
mergeEdges (e ∷ es) acc = mergeEdges es (addUniqueEdge e acc)
{-# COMPILE AGDA2HS mergeEdges #-}

-- Compose `e1` with every `e2 ∈ g2`, accumulating new edges into `(acc, changed)`.
closeWithOne : CallEdge → List CallEdge → List CallEdge × Bool → List CallEdge × Bool
closeWithOne _  []         st           = st
closeWithOne e1 (e2 ∷ e2s) (acc , chg) =
  if callDst e1 == callSrc e2
    then
      (let c = compEdge e2 e1
       in if edgeInBool c acc
            then closeWithOne e1 e2s (acc , chg)
            else closeWithOne e1 e2s ((c ∷ acc) , True))
    else closeWithOne e1 e2s (acc , chg)
{-# COMPILE AGDA2HS closeWithOne #-}

closeStepGo : List CallEdge → List CallEdge → List CallEdge × Bool → List CallEdge × Bool
closeStepGo []         _  st = st
closeStepGo (e1 ∷ e1s) g2 st = closeStepGo e1s g2 (closeWithOne e1 g2 st)
{-# COMPILE AGDA2HS closeStepGo #-}

closeGraphF : {{fl : Fuel}} → List CallEdge → TCM (List CallEdge)
closeGraphF {{None}} _ = tcError "termination checker out of fuel during call-graph closure"
closeGraphF {{More {{fl}}}} g =
  let (g' , chg) = closeStepGo g g (g , False)
  in if chg then closeGraphF {{fl}} g' else return g'
{-# COMPILE AGDA2HS closeGraphF #-}

isSpineHead : Term α → Bool
isSpineHead (TLam _ _)        = True
isSpineHead (TCase _ _ _ _ _) = True
isSpineHead (TAnn _ _)        = True
isSpineHead (TLet _ _ _)      = True
isSpineHead _                 = False
{-# COMPILE AGDA2HS isSpineHead #-}

---------------------------------------------------------------------------------------------------
                             {- Phase 1: Direct Call Extraction -}
---------------------------------------------------------------------------------------------------

-- Bare and applied calls use the same edge construction. Keep the
-- definition split explicit so its width invariant can be proved once.
addHeadCall : Nat → Index → Order → SizeEnv α → List (PatEq α) → NameIn defScope →
              List (Term α) → SigDefinition → List CallEdge → List CallEdge
addHeadCall caller ar gd env eqs h args (FunctionDef body) acc =
  addUniqueEdge (MkCallEdge caller (Suc ar) (nameInNat h)
    (buildCallMat gd ar (funArity body) env eqs args)) acc
addHeadCall _ _ _ _ _ _ _ AxiomDef acc = acc
{-# COMPILE AGDA2HS addHeadCall #-}

definitionHead : Term α → Maybe (NameIn defScope)
definitionHead (TDef h) = Just h
definitionHead _ = Nothing
{-# COMPILE AGDA2HS definitionHead #-}

scrutineeVar : Term α → Maybe (NameIn α)
scrutineeVar (TVar x) = Just x
scrutineeVar _ = Nothing
{-# COMPILE AGDA2HS scrutineeVar #-}

collectAppCallsF : {{fl : Fuel}} → Nat → Index → Order → SizeEnv α → List (PatEq α) →
                   Term α → Term α → Term α × List (Term α) → List CallEdge → TCM (List CallEdge)
collectTermCallsF          : {{fl : Fuel}} → Nat → Index → Order → SizeEnv α → List (PatEq α) → Term α → List CallEdge → TCM (List CallEdge)
collectSortCallsF          : {{fl : Fuel}} → Nat → Index → SizeEnv α → List (PatEq α) → Sort α → List CallEdge → TCM (List CallEdge)
collectTypeCallsF          : {{fl : Fuel}} → Nat → Index → SizeEnv α → List (PatEq α) → Type α → List CallEdge → TCM (List CallEdge)
collectTermSCallsF         : {{fl : Fuel}} → Nat → Index → Order → SizeEnv α → List (PatEq α) → TermS α rβ → List CallEdge → TCM (List CallEdge)
collectListCallsF          : {{fl : Fuel}} → Nat → Index → SizeEnv α → List (PatEq α) → List (Term α) → List CallEdge → TCM (List CallEdge)
collectBranchesCallsF      : {{fl : Fuel}} → {d : NameData} {@0 cs : RScope (NameDataCon d)} → Nat → Index → Order → SizeEnv α → List (PatEq α) → SizeRow → Maybe (NameIn α) → Branches α d cs → List CallEdge → TCM (List CallEdge)
collectSpineCallsF         : {{fl : Fuel}} → Nat → Index → Order → SizeEnv α → List (PatEq α) → List SizeRow → Term α → List CallEdge → TCM (List CallEdge)
collectBranchesSpineCallsF : {{fl : Fuel}} → {d : NameData} {@0 cs : RScope (NameDataCon d)} → Nat → Index → Order → SizeEnv α → List (PatEq α) → SizeRow → Maybe (NameIn α) → List SizeRow → Branches α d cs → List CallEdge → TCM (List CallEdge)

collectSortCallsF {{fl}} caller ar env eqs (STyp l)     acc = collectTermCallsF {{fl}} caller ar OUn env eqs l acc
collectSortCallsF {{fl}} caller ar env eqs (SProp l)    acc = collectTermCallsF {{fl}} caller ar OUn env eqs l acc
collectSortCallsF {{fl}} caller ar env eqs (SSSet l)    acc = collectTermCallsF {{fl}} caller ar OUn env eqs l acc
collectSortCallsF _      _   _   _   (SInf _)     acc = return acc
collectSortCallsF _      _   _   _   (SPropInf _) acc = return acc
collectSortCallsF _      _   _   _   (SSSetInf _) acc = return acc
{-# COMPILE AGDA2HS collectSortCallsF #-}

collectTypeCallsF {{fl}} caller ar env eqs (El s u) acc = do
  acc1 ← collectSortCallsF {{fl}} caller ar env eqs s acc
  collectTermCallsF {{fl}} caller ar OUn env eqs u acc1
{-# COMPILE AGDA2HS collectTypeCallsF #-}

collectTermSCallsF _      _   _  _   _   TSNil         acc = return acc
collectTermSCallsF {{fl}} caller ar gd env eqs (TSCons u us) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar gd env eqs u acc
  collectTermSCallsF {{fl}} caller ar gd env eqs us acc1
{-# COMPILE AGDA2HS collectTermSCallsF #-}

collectListCallsF _      _   _   _   []       acc = return acc
collectListCallsF {{fl}} caller ar env eqs (u ∷ us) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar OUn env eqs u acc
  collectListCallsF {{fl}} caller ar env eqs us acc1
{-# COMPILE AGDA2HS collectListCallsF #-}

collectBranchesCallsF _ _ _ _ _ _ _ BsNil acc = return acc
collectBranchesCallsF {{fl}} {d = d} caller ar gd env eqs srow msc (BsCons (BBranch (sing c) r rhs) rest) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar gd (extendSizeEnvR r (descRow srow) env) (branchPatEqs d c r msc eqs) rhs acc
  collectBranchesCallsF {{fl}} caller ar gd env eqs srow msc rest acc1
collectBranchesCallsF {{fl}} caller ar gd env eqs srow msc (BsCons (BAbsurd _ _) rest) acc =
  collectBranchesCallsF {{fl}} caller ar gd env eqs srow msc rest acc
{-# COMPILE AGDA2HS collectBranchesCallsF #-}

collectBranchesSpineCallsF _ _ _ _ _ _ _ _ BsNil acc = return acc
collectBranchesSpineCallsF {{fl}} {d = d} caller ar gd env eqs srow msc argRows (BsCons (BBranch (sing c) r rhs) rest) acc = do
  acc1 ← collectSpineCallsF {{fl}} caller ar gd (extendSizeEnvR r (descRow srow) env) (branchPatEqs d c r msc eqs) argRows rhs acc
  collectBranchesSpineCallsF {{fl}} caller ar gd env eqs srow msc argRows rest acc1
collectBranchesSpineCallsF {{fl}} caller ar gd env eqs srow msc argRows (BsCons (BAbsurd _ _) rest) acc =
  collectBranchesSpineCallsF {{fl}} caller ar gd env eqs srow msc argRows rest acc
{-# COMPILE AGDA2HS collectBranchesSpineCallsF #-}

collectSpineCallsF {{None}} _ _ _ _ _ _ _ _ = tcError "termination checker out of fuel during call extraction"
collectSpineCallsF {{More {{fl}}}} caller ar gd env eqs [] t acc =
  collectTermCallsF {{fl}} caller ar gd env eqs t acc
collectSpineCallsF {{More {{fl}}}} caller ar gd env eqs (r ∷ rs) (TLam _ body) acc =
  collectSpineCallsF {{fl}} caller ar gd (SEExtend r env) (weakenPatEqs (subBindDrop subRefl) eqs) rs body acc
collectSpineCallsF {{More {{fl}}}} caller ar gd env eqs (r ∷ rs) (TAnn u a) acc = do
  acc1 ← collectSpineCallsF {{fl}} caller ar gd env eqs (r ∷ rs) u acc
  collectTypeCallsF {{fl}} caller ar env eqs a acc1
collectSpineCallsF {{More {{fl}}}} caller ar gd env eqs (r ∷ rs) (TLet _ u v) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar OUn env eqs u acc
  collectSpineCallsF {{fl}} caller ar gd
    (SEExtend (termSizeRow ar env eqs u) env)
    (weakenPatEqs (subBindDrop subRefl) eqs)
    (r ∷ rs) v acc1
collectSpineCallsF {{More {{fl}}}} caller ar gd env eqs (r ∷ rs) (TCase d rx u bs m) acc = do
  let msc = scrutineeVar u
  acc1 ← maybe (collectTermCallsF {{fl}} caller ar OUn env eqs u acc) (λ _ → return acc) msc
  acc2 ← collectTypeCallsF {{fl}} caller ar
           (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
           (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs)
           m acc1
  collectBranchesSpineCallsF {{fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) msc (r ∷ rs) bs acc2
collectSpineCallsF {{More {{fl}}}} caller ar _ env eqs (_ ∷ _) t acc =
  collectTermCallsF {{fl}} caller ar OUn env eqs t acc
{-# COMPILE AGDA2HS collectSpineCallsF #-}

-- Decompose the spine once, including in the extracted checker.
collectAppCallsF {{fl}} caller ar gd env eqs u v (hd , args) acc =
  maybe
    (if isSpineHead hd
      then (do
        acc1 ← collectListCallsF {{fl}} caller ar env eqs args acc
        collectSpineCallsF {{fl}} caller ar gd env eqs (map (termSizeRow ar env eqs) args) hd acc1)
      else (do
        acc1 ← collectTermCallsF {{fl}} caller ar OUn env eqs u acc
        collectTermCallsF {{fl}} caller ar OUn env eqs v acc1))
    (λ h → do
      defn ⟨ _ ⟩ ← tcmGetDefinition h
      collectListCallsF {{fl}} caller ar env eqs args (addHeadCall caller ar gd env eqs h args defn acc))
    (definitionHead hd)
{-# COMPILE AGDA2HS collectAppCallsF #-}

collectTermCallsF {{None}} _ _ _ _ _ _ _ = tcError "termination checker out of fuel during call extraction"
collectTermCallsF {{More {{fl}}}} _ _ _ _ _ (TVar _) acc = return acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TDef h) acc = do
  defn ⟨ _ ⟩ ← tcmGetDefinition h
  return (addHeadCall caller ar gd env eqs h [] defn acc)
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TData _ ps is) acc = do
  acc1 ← collectTermSCallsF {{fl}} caller ar OUn env eqs ps acc
  collectTermSCallsF {{fl}} caller ar OUn env eqs is acc1
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TRec _ ps) acc =
  collectTermSCallsF {{fl}} caller ar OUn env eqs ps acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TDataCon _ us) acc =
  collectTermSCallsF {{fl}} caller ar gd env eqs us acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TRecCon rn us) acc = do
  rt ⟨ _ ⟩ ← tcmGetRecord rn
  collectTermSCallsF {{fl}} caller ar (guardStep (recCoinductive rt) gd) env eqs us acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TLam _ body) acc =
  collectTermCallsF {{fl}} caller ar gd (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) eqs) body acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TApp u v) acc =
  collectAppCallsF {{fl}} caller ar gd env eqs u v (unAppSpine (TApp u v)) acc
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TProj u _) acc =
  collectTermCallsF {{fl}} caller ar OUn env eqs u acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TCase d r u bs m) acc = do
  let msc = scrutineeVar u
  acc1 ← maybe (collectTermCallsF {{fl}} caller ar OUn env eqs u acc) (λ _ → return acc) msc
  acc2 ← collectTypeCallsF {{fl}} caller ar
           (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
           (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
           m acc1
  collectBranchesCallsF {{fl}} {d = d} caller ar gd env eqs (termSizeRow ar env eqs u) msc bs acc2
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TPi _ _ a b) acc = do
  acc1 ← collectTypeCallsF {{fl}} caller ar env eqs a acc
  collectTypeCallsF {{fl}} caller ar (SEExtend (unknownRow ar) env) (weakenPatEqs (subBindDrop subRefl) eqs) b acc1
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TSort s) acc =
  collectSortCallsF {{fl}} caller ar env eqs s acc
collectTermCallsF {{More {{fl}}}} _ _ _ _ _ TLevel acc = return acc
collectTermCallsF {{More {{fl}}}} _ _ _ _ _ TLZero acc = return acc
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TLSuc u) acc =
  collectTermCallsF {{fl}} caller ar OUn env eqs u acc
collectTermCallsF {{More {{fl}}}} caller ar _ env eqs (TLMax u v) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar OUn env eqs u acc
  collectTermCallsF {{fl}} caller ar OUn env eqs v acc1
collectTermCallsF {{More {{fl}}}} _ _ _ _ _ (TPrimTy _) acc = return acc
collectTermCallsF {{More {{fl}}}} _ _ _ _ _ (TLit _) acc = return acc
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TLet _ u v) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar OUn env eqs u acc
  collectTermCallsF {{fl}} caller ar gd
    (SEExtend (termSizeRow ar env eqs u) env)
    (weakenPatEqs (subBindDrop subRefl) eqs)
    v acc1
collectTermCallsF {{More {{fl}}}} caller ar gd env eqs (TAnn u a) acc = do
  acc1 ← collectTermCallsF {{fl}} caller ar gd env eqs u acc
  collectTypeCallsF {{fl}} caller ar env eqs a acc1
{-# COMPILE AGDA2HS collectTermCallsF #-}

collectPeelCallsF : {{fl : Fuel}} → Nat → Index → Index → SizeEnv α → Term α → List CallEdge → TCM (List CallEdge)
collectPeelCallsF {{fl}} caller totalAr cur env (TLam _ body) acc =
  collectPeelCallsF {{fl}} caller totalAr (Suc cur) (SEExtend (unitRow cur totalAr) env) body acc
collectPeelCallsF {{fl}} caller totalAr _   env body acc =
  collectTermCallsF {{fl}} caller totalAr OLe env [] body acc
{-# COMPILE AGDA2HS collectPeelCallsF #-}

collectDefCalls : NameIn defScope → List CallEdge → TCM (List CallEdge)
collectDefCalls f acc = do
  I {{fl}} ← tcmFuel
  defn ⟨ _ ⟩ ← tcmGetDefinition f
  collect fl defn
  where
    collect : Fuel → SigDefinition → TCM (List CallEdge)
    collect fl (FunctionDef body) = collectPeelCallsF {{fl}} (nameInNat f) (funArity body) Zero SEEmpty body acc
    collect _ AxiomDef = return acc
{-# COMPILE AGDA2HS collectDefCalls #-}

---------------------------------------------------------------------------------------------------
                        {- Phase 2: Certified Call-Coverage Proofs -}
---------------------------------------------------------------------------------------------------

checkTermCallsF     : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α)) (t : Term α)
                    → TCM (TermCallsCovered g caller ar gd env eqs t)
checkSortCallsF     : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (env : SizeEnv α) (eqs : List (PatEq α)) (s : Sort α)
                    → TCM (SortCallsCovered g caller ar env eqs s)
checkTypeCallsF     : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (env : SizeEnv α) (eqs : List (PatEq α)) (a : Type α)
                    → TCM (TypeCallsCovered g caller ar env eqs a)
checkTermSCallsF    : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α)) (us : TermS α rβ)
                    → TCM (TermSCallsCovered g caller ar gd env eqs us)
checkListCallsF     : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (env : SizeEnv α) (eqs : List (PatEq α)) (us : List (Term α))
                    → TCM (ListCallsCovered g caller ar env eqs us)
checkBranchesCallsF : {{fl : Fuel}} → {d : NameData} {@0 cs : RScope (NameDataCon d)} (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α)) (srow : SizeRow) (msc : Maybe (NameIn α))
                    → (bs : Branches α d cs)
                    → TCM (BranchesCallsCovered g caller ar gd env eqs srow msc bs)
checkSpineCallsF    : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                    → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α)) (argRows : List SizeRow) (t : Term α)
                    → TCM (SpineCallsCovered g caller ar gd env eqs argRows t)
checkBranchesSpineCallsF : {{fl : Fuel}} → {d : NameData} {@0 cs : RScope (NameDataCon d)} (g : List CallEdge) (caller : Nat) (ar : Index)
                         → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α)) (srow : SizeRow) (msc : Maybe (NameIn α))
                         → (argRows : List SizeRow) (bs : Branches α d cs)
                         → TCM (BranchesSpineCallsCovered g caller ar gd env eqs srow msc argRows bs)

checkSortCallsF {{fl}} g caller ar env eqs (STyp l) =
  SCSortTyp <$> checkTermCallsF {{fl}} g caller ar OUn env eqs l
checkSortCallsF {{fl}} g caller ar env eqs (SProp l) =
  SCSortProp <$> checkTermCallsF {{fl}} g caller ar OUn env eqs l
checkSortCallsF {{fl}} g caller ar env eqs (SSSet l) =
  SCSortSSet <$> checkTermCallsF {{fl}} g caller ar OUn env eqs l
checkSortCallsF _ _ _ _ _ (SInf _) = return SCSortInf
checkSortCallsF _ _ _ _ _ (SPropInf _) = return SCSortPropInf
checkSortCallsF _ _ _ _ _ (SSSetInf _) = return SCSortSSetInf
{-# COMPILE AGDA2HS checkSortCallsF #-}

checkTypeCallsF {{fl}} g caller ar env eqs (El s u) =
  TCType <$> checkSortCallsF {{fl}} g caller ar env eqs s
         <*> checkTermCallsF {{fl}} g caller ar OUn env eqs u
{-# COMPILE AGDA2HS checkTypeCallsF #-}

checkTermSCallsF _ _ _ _ _ _ TSNil = return TCSNil
checkTermSCallsF {{fl}} g caller ar gd env eqs (TSCons u us) =
  TCSCons <$> checkTermCallsF {{fl}} g caller ar gd env eqs u
          <*> checkTermSCallsF {{fl}} g caller ar gd env eqs us
{-# COMPILE AGDA2HS checkTermSCallsF #-}

checkListCallsF _ _ _ _ _ [] = return TCLNil
checkListCallsF {{fl}} g caller ar env eqs (u ∷ us) =
  TCLCons <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
          <*> checkListCallsF {{fl}} g caller ar env eqs us
{-# COMPILE AGDA2HS checkListCallsF #-}

checkBranchesCallsF _ _ _ _ _ _ _ _ BsNil = return TCBsNil
checkBranchesCallsF {{fl}} {d = d} g caller ar gd env eqs srow msc (BsCons (BBranch (sing c) r rhs) rest) =
  TCBsCons
    <$> (TCBBranch c r <$> checkTermCallsF {{fl}} g caller ar gd (extendSizeEnvR r (descRow srow) env) (branchPatEqs d c r msc eqs) rhs)
    <*> checkBranchesCallsF {{fl}} g caller ar gd env eqs srow msc rest
checkBranchesCallsF {{fl}} g caller ar gd env eqs srow msc (BsCons (BAbsurd (sing c) r) rest) =
  TCBsCons (TCBAbsurd c r) <$> checkBranchesCallsF {{fl}} g caller ar gd env eqs srow msc rest
{-# COMPILE AGDA2HS checkBranchesCallsF #-}

checkBranchesSpineCallsF _ _ _ _ _ _ _ _ _ BsNil = return SCSBsNil
checkBranchesSpineCallsF {{fl}} {d = d} g caller ar gd env eqs srow msc argRows (BsCons (BBranch (sing c) r rhs) rest) =
  SCSBsCons
    <$> (SCSBBranch c r <$> checkSpineCallsF {{fl}} g caller ar gd (extendSizeEnvR r (descRow srow) env) (branchPatEqs d c r msc eqs) argRows rhs)
    <*> checkBranchesSpineCallsF {{fl}} g caller ar gd env eqs srow msc argRows rest
checkBranchesSpineCallsF {{fl}} g caller ar gd env eqs srow msc argRows (BsCons (BAbsurd (sing c) r) rest) =
  SCSBsCons (SCSBAbsurd c r) <$> checkBranchesSpineCallsF {{fl}} g caller ar gd env eqs srow msc argRows rest
{-# COMPILE AGDA2HS checkBranchesSpineCallsF #-}

checkSpineCallsF {{None}} _ _ _ _ _ _ _ _ = tcError "termination checker out of fuel during proof construction"
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs [] t =
  SCSDone <$> checkTermCallsF {{fl}} g caller ar gd env eqs t
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs (r ∷ rs) (TLam _ body) =
  SCSLam <$> checkSpineCallsF {{fl}} g caller ar gd
               (SEExtend r env)
               (weakenPatEqs (subBindDrop subRefl) eqs)
               rs body
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs (r ∷ rs) (TAnn u a) =
  SCSAnn <$> checkSpineCallsF {{fl}} g caller ar gd env eqs (r ∷ rs) u
         <*> checkTypeCallsF {{fl}} g caller ar env eqs a
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs (r ∷ rs) (TLet _ u v) =
  SCSLet <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
         <*> checkSpineCallsF {{fl}} g caller ar gd
               (SEExtend (termSizeRow ar env eqs u) env)
               (weakenPatEqs (subBindDrop subRefl) eqs)
               (r ∷ rs) v
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs (r ∷ rs) (TCase d rx (TVar v) bs m) =
  SCSCaseVar d rx v
    <$> checkTypeCallsF {{fl}} g caller ar
          (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
          (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs)
          m
    <*> checkBranchesSpineCallsF {{fl}} g caller ar gd env eqs (lookupSizeEnv env v) (Just v) (r ∷ rs) bs
checkSpineCallsF {{More {{fl}}}} g caller ar gd env eqs (r ∷ rs) (TCase d rx u bs m) =
  SCSCaseTerm d rx
    <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
    <*> checkTypeCallsF {{fl}} g caller ar
          (SEExtend (unknownRow ar) (extendSizeEnvR rx (unknownRow ar) env))
          (weakenPatEqs (subBindDrop (subExtScope rx subRefl)) eqs)
          m
    <*> checkBranchesSpineCallsF {{fl}} g caller ar gd env eqs (termSizeRow ar env eqs u) Nothing (r ∷ rs) bs
checkSpineCallsF {{More {{fl}}}} g caller ar _ env eqs (_ ∷ _) t =
  SCSDrop <$> checkTermCallsF {{fl}} g caller ar OUn env eqs t
{-# COMPILE AGDA2HS checkSpineCallsF #-}

checkDefHeadCallFBody : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                      → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α))
                      → (@0 t : Term α) (h : NameIn defScope) (args : List (Term α))
                      → @0 unAppSpine t ≡ (TDef h , args)
                      → (defn : SigDefinition) → @0 getDefinition sig h ≡ defn
                      → TCM (TermCallsCovered g caller ar gd env eqs t)
checkDefHeadCallFBody {{fl}} g caller ar gd env eqs t h args ueq (FunctionDef hBody) heq =
  let e = MkCallEdge caller (Suc ar) (nameInNat h) (buildCallMat gd ar (funArity hBody) env eqs args)
  in ifDec (((edgeInBool e g) == True) ⟨ isEquality (edgeInBool e g) True ⟩)
       (λ where {{ein}} → do
         dargs ← checkListCallsF {{fl}} g caller ar env eqs args
         return (tcFunCall' h hBody heq args ueq ein dargs))
       (tcError "call edge missing from termination call graph")
checkDefHeadCallFBody {{fl}} g caller ar gd env eqs t h args ueq AxiomDef heq = do
  dargs ← checkListCallsF {{fl}} g caller ar env eqs args
  return (tcAxiomCall' h heq args ueq dargs)
{-# COMPILE AGDA2HS checkDefHeadCallFBody #-}

checkDefHeadCallF : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
                  → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α))
                  → (@0 t : Term α) (h : NameIn defScope) (args : List (Term α))
                  → @0 unAppSpine t ≡ (TDef h , args)
                  → TCM (TermCallsCovered g caller ar gd env eqs t)
checkDefHeadCallF {{fl}} g caller ar gd env eqs t h args ueq = do
  defn ⟨ heq ⟩ ← tcmGetDefinition h
  checkDefHeadCallFBody {{fl}} g caller ar gd env eqs t h args ueq defn heq
{-# COMPILE AGDA2HS checkDefHeadCallF #-}

checkAppCallsF : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (ar : Index)
               → (gd : Order) (env : SizeEnv α) (eqs : List (PatEq α))
               → (u v : Term α) → (sp : Term α × List (Term α))
               → @0 unAppSpine (TApp u v) ≡ sp
               → TCM (TermCallsCovered g caller ar gd env eqs (TApp u v))
checkAppCallsF {{fl}} g caller ar gd env eqs u v (TDef h , args) ueq =
  checkDefHeadCallF {{fl}} g caller ar gd env eqs (TApp u v) h args ueq
checkAppCallsF {{fl}} g caller ar gd env eqs u v (h , args) ueq =
  if isSpineHead h
    then (do
      dargs ← checkListCallsF {{fl}} g caller ar env eqs args
      dh ← checkSpineCallsF {{fl}} g caller ar gd env eqs (map (termSizeRow ar env eqs) args) h
      return (tcSpine' h args ueq dargs dh))
    else
      TCApp <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
            <*> checkTermCallsF {{fl}} g caller ar OUn env eqs v
{-# COMPILE AGDA2HS checkAppCallsF #-}

inspectSpine : (t : Term α) → ∃ (Term α × List (Term α)) (λ p → unAppSpine t ≡ p)
inspectSpine t = unAppSpine t ⟨ refl ⟩
{-# COMPILE AGDA2HS inspectSpine #-}

checkTermCallsF {{None}} _ _ _ _ _ _ _ = tcError "termination checker out of fuel during proof construction"
checkTermCallsF {{More {{fl}}}} _ _ _ _ _ _ (TVar x) = return (TCVar x)
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TDef h) =
  checkDefHeadCallF {{fl}} g caller ar gd env eqs (TDef h) h [] refl
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TData d ps is) =
  TCData d <$> checkTermSCallsF {{fl}} g caller ar OUn env eqs ps
           <*> checkTermSCallsF {{fl}} g caller ar OUn env eqs is
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TRec rn ps) =
  TCRec rn <$> checkTermSCallsF {{fl}} g caller ar OUn env eqs ps
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TDataCon c us) =
  TCDataCon c <$> checkTermSCallsF {{fl}} g caller ar gd env eqs us
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TRecCon rn us) = do
  rt ⟨ req ⟩ ← tcmGetRecord rn
  dus ← checkTermSCallsF {{fl}} g caller ar (guardStep (recCoinductive rt) gd) env eqs us
  return (tcRecCon' rn rt req dus)
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TLam _ body) =
  TCLam <$> checkTermCallsF {{fl}} g caller ar gd
              (SEExtend (unknownRow ar) env)
              (weakenPatEqs (subBindDrop subRefl) eqs)
              body
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TApp u v) =
  let (sp ⟨ ueq ⟩) = inspectSpine (TApp u v)
  in checkAppCallsF {{fl}} g caller ar gd env eqs u v sp ueq
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TProj u f) =
  TCProj f <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TCase d r (TVar v) bs m) =
  TCCaseVar d r v
    <$> checkTypeCallsF {{fl}} g caller ar
          (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
          (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
          m
    <*> checkBranchesCallsF {{fl}} g caller ar gd env eqs (lookupSizeEnv env v) (Just v) bs
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TCase d r u bs m) =
  TCCaseTerm d r
    <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
    <*> checkTypeCallsF {{fl}} g caller ar
          (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) env))
          (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
          m
    <*> checkBranchesCallsF {{fl}} g caller ar gd env eqs (termSizeRow ar env eqs u) Nothing bs
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TPi _ _ a b) =
  TCPi <$> checkTypeCallsF {{fl}} g caller ar env eqs a
       <*> checkTypeCallsF {{fl}} g caller ar
             (SEExtend (unknownRow ar) env)
             (weakenPatEqs (subBindDrop subRefl) eqs)
             b
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TSort s) =
  TCSort <$> checkSortCallsF {{fl}} g caller ar env eqs s
checkTermCallsF {{More {{fl}}}} _ _ _ _ _ _ TLevel = return TCLevel
checkTermCallsF {{More {{fl}}}} _ _ _ _ _ _ TLZero = return TCLZero
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TLSuc u) =
  TCLSuc <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
checkTermCallsF {{More {{fl}}}} g caller ar _ env eqs (TLMax u v) =
  TCLMax <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
         <*> checkTermCallsF {{fl}} g caller ar OUn env eqs v
checkTermCallsF {{More {{fl}}}} _ _ _ _ _ _ (TPrimTy _) = return TCPrimTy
checkTermCallsF {{More {{fl}}}} _ _ _ _ _ _ (TLit _) = return TCLit
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TLet _ u v) =
  TCLet <$> checkTermCallsF {{fl}} g caller ar OUn env eqs u
        <*> checkTermCallsF {{fl}} g caller ar gd
              (SEExtend (termSizeRow ar env eqs u) env)
              (weakenPatEqs (subBindDrop subRefl) eqs)
              v
checkTermCallsF {{More {{fl}}}} g caller ar gd env eqs (TAnn u a) =
  TCAnn <$> checkTermCallsF {{fl}} g caller ar gd env eqs u
        <*> checkTypeCallsF {{fl}} g caller ar env eqs a
{-# COMPILE AGDA2HS checkTermCallsF #-}

checkPeelCallsF : {{fl : Fuel}} → (g : List CallEdge) (caller : Nat) (totalAr cur : Index)
                → (env : SizeEnv α) (body : Term α)
                → TCM (PeelCallsCovered g caller totalAr cur env body)
checkPeelCallsF {{fl}} g caller totalAr cur env (TLam _ body) =
  PLLam <$> checkPeelCallsF {{fl}} g caller totalAr (Suc cur) (SEExtend (unitRow cur totalAr) env) body
checkPeelCallsF {{fl}} g caller totalAr _   env body =
  PLBody <$> checkTermCallsF {{fl}} g caller totalAr OLe env [] body
{-# COMPILE AGDA2HS checkPeelCallsF #-}

checkDefCallsBody : {{fl : Fuel}} → (g : List CallEdge) → (f : NameIn defScope)
                  → (defn : SigDefinition) → @0 getDefinition sig f ≡ defn
                  → TCM (DefCallsCovered g f)
checkDefCallsBody {{fl}} g f (FunctionDef body) eq = do
  d ← checkPeelCallsF {{fl}} g (nameInNat f) (funArity body) Zero SEEmpty body
  return (dccFun' f body eq d)
checkDefCallsBody g f AxiomDef eq =
  return (dccAxiom' f eq)
{-# COMPILE AGDA2HS checkDefCallsBody #-}

checkDefCalls : (g : List CallEdge) → (f : NameIn defScope) → TCM (DefCallsCovered g f)
checkDefCalls g f = do
  I {{fl}} ← tcmFuel
  defn ⟨ eq ⟩ ← tcmGetDefinition f
  checkDefCallsBody {{fl}} g f defn eq
{-# COMPILE AGDA2HS checkDefCalls #-}

checkClosedGraph : (g : List CallEdge) → TCM (Erase (isClosedGraph g ≡ True))
checkClosedGraph g =
  ifDec (((isClosedGraph g) == True) ⟨ isEquality (isClosedGraph g) True ⟩)
    (λ where {{p}} → return (Erased p))
    (tcError "termination call graph is not transitively closed")
{-# COMPILE AGDA2HS checkClosedGraph #-}

checkTerminatingGraph : (g : List CallEdge) → TCM (Erase (isTerminatingGraph g ≡ True))
checkTerminatingGraph g =
  ifDec (((isTerminatingGraph g) == True) ⟨ isEquality (isTerminatingGraph g) True ⟩)
    (λ where {{p}} → return (Erased p))
    (tcError "termination check failed: non-terminating recursive call cycle detected")
{-# COMPILE AGDA2HS checkTerminatingGraph #-}
