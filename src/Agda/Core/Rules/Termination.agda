open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax

-- | Trusted Theory Base (TTB) for Sound Termination Checking via the Size-Change Principle
--   (Lee, Jones, Ben-Amram, POPL 2001).
--
--   A signature terminates if there exists a finite call graph `G : List CallEdge` such that:
--     1. Every syntactic call inside every `FunctionDef` body is covered by an edge in `G`
--        (`TermCallsCovered`, tracking structural subterms through `TCase`, `TLet`,
--         higher-order strictly-positive subterm applications, and pattern-match equations
--         such as `suc n ≡ m` for nested patterns like `fibonacci` and `ackermann`).
--     2. `G` is transitively closed under call-matrix composition (`isClosedGraph G ≡ True`).
--     3. Every idempotent self-loop `e ∈ G` (`src == dst` and `e ∘ e == e`) has a strictly
--        decreasing diagonal entry `OLt` (`isTerminatingGraph G ≡ True`).

module Agda.Core.Rules.Termination
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α β    : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                                {- Size-Change Order Semiring -}
---------------------------------------------------------------------------------------------------

data Order : Set where
  OLt : Order   -- strictly smaller (<)
  OLe : Order   -- less than or equal (≤)
  OUn : Order   -- unknown / unrelated (?)

{-# COMPILE AGDA2HS Order deriving (Eq, Show) #-}

eqOrder : Order → Order → Bool
eqOrder OLt OLt = True
eqOrder OLe OLe = True
eqOrder OUn OUn = True
eqOrder _   _   = False
{-# COMPILE AGDA2HS eqOrder #-}

-- Composition along sequential calls: `a` after `b`
compOrder : Order → Order → Order
compOrder OLt OLt = OLt
compOrder OLt OLe = OLt
compOrder OLe OLt = OLt
compOrder OLe OLe = OLe
compOrder _   _   = OUn
{-# COMPILE AGDA2HS compOrder #-}

-- Join (best/tightest known bound across alternative paths)
minOrder : Order → Order → Order
minOrder OLt _   = OLt
minOrder _   OLt = OLt
minOrder OLe _   = OLe
minOrder _   OLe = OLe
minOrder OUn OUn = OUn
{-# COMPILE AGDA2HS minOrder #-}

-- Structural descent when unpacking a constructor field of a strictly positive datatype
descOrder : Order → Order
descOrder OLt = OLt
descOrder OLe = OLt
descOrder OUn = OUn
{-# COMPILE AGDA2HS descOrder #-}

-- Higher-order application of a strict subterm (`f : A → D` unpacked from a strictly positive
-- datatype constructor): `OLt` stays `OLt`, whereas `OLe` (unpacked parameter) becomes `OUn`.
appStrictOrder : Order → Order
appStrictOrder OLt = OLt
appStrictOrder _   = OUn
{-# COMPILE AGDA2HS appStrictOrder #-}

---------------------------------------------------------------------------------------------------
                             {- Call Matrices & Call Graph Edges -}
---------------------------------------------------------------------------------------------------

SizeRow : Set
SizeRow = List Order
{-# COMPILE AGDA2HS SizeRow #-}

CallMat : Set
CallMat = List SizeRow
{-# COMPILE AGDA2HS CallMat #-}

replicateIdx : ∀ {a : Set} → Index → a → List a
replicateIdx Zero    _ = []
replicateIdx (Suc n) v = v ∷ replicateIdx n v
{-# COMPILE AGDA2HS replicateIdx #-}

unknownRow : Index → SizeRow
unknownRow ar = replicateIdx ar OUn
{-# COMPILE AGDA2HS unknownRow #-}

unitRow : Index → Index → SizeRow
unitRow _       Zero    = []
unitRow Zero    (Suc n) = OLe ∷ replicateIdx n OUn
unitRow (Suc p) (Suc n) = OUn ∷ unitRow p n
{-# COMPILE AGDA2HS unitRow #-}

descRow : SizeRow → SizeRow
descRow []       = []
descRow (o ∷ os) = descOrder o ∷ descRow os
{-# COMPILE AGDA2HS descRow #-}

appStrictRow : SizeRow → SizeRow
appStrictRow []       = []
appStrictRow (o ∷ os) = appStrictOrder o ∷ appStrictRow os
{-# COMPILE AGDA2HS appStrictRow #-}

scaleRow : Order → SizeRow → SizeRow
scaleRow _ []       = []
scaleRow c (o ∷ os) = compOrder c o ∷ scaleRow c os
{-# COMPILE AGDA2HS scaleRow #-}

joinRows : SizeRow → SizeRow → SizeRow
joinRows []       rs       = rs
joinRows ls       []       = ls
joinRows (x ∷ xs) (y ∷ ys) = minOrder x y ∷ joinRows xs ys
{-# COMPILE AGDA2HS joinRows #-}

mulRowMat : Index → SizeRow → CallMat → SizeRow
mulRowMat ar []       _          = unknownRow ar
mulRowMat ar _        []         = unknownRow ar
mulRowMat ar (c ∷ cs) (r ∷ rows) = joinRows (scaleRow c r) (mulRowMat ar cs rows)
{-# COMPILE AGDA2HS mulRowMat #-}

mulMat : Index → CallMat → CallMat → CallMat
mulMat _  []         _  = []
mulMat ar (r2 ∷ r2s) m1 = mulRowMat ar r2 m1 ∷ mulMat ar r2s m1
{-# COMPILE AGDA2HS mulMat #-}

eqRow : SizeRow → SizeRow → Bool
eqRow []       []       = True
eqRow (x ∷ xs) (y ∷ ys) = eqOrder x y && eqRow xs ys
eqRow _        _        = False
{-# COMPILE AGDA2HS eqRow #-}

eqMat : CallMat → CallMat → Bool
eqMat []       []       = True
eqMat (x ∷ xs) (y ∷ ys) = eqRow x y && eqMat xs ys
eqMat _        _        = False
{-# COMPILE AGDA2HS eqMat #-}

record CallEdge : Set where
  pattern; no-eta-equality
  constructor MkCallEdge
  field
    callSrc   : Nat
    callSrcAr : Index
    callDst   : Nat
    callMat   : CallMat
open CallEdge public
{-# COMPILE AGDA2HS CallEdge deriving Show #-}

eqEdge : CallEdge → CallEdge → Bool
eqEdge (MkCallEdge s1 _ d1 m1) (MkCallEdge s2 _ d2 m2) =
  (s1 == s2) && (d1 == d2) && eqMat m1 m2
{-# COMPILE AGDA2HS eqEdge #-}

edgeInBool : CallEdge → List CallEdge → Bool
edgeInBool _ []       = False
edgeInBool e (x ∷ xs) = eqEdge e x || edgeInBool e xs
{-# COMPILE AGDA2HS edgeInBool #-}

compEdge : CallEdge → CallEdge → CallEdge
compEdge e2 e1 = MkCallEdge (callSrc e1) (callSrcAr e1) (callDst e2)
                            (mulMat (callSrcAr e1) (callMat e2) (callMat e1))
{-# COMPILE AGDA2HS compEdge #-}

rowNth : Index → SizeRow → Order
rowNth _       []       = OUn
rowNth Zero    (o ∷ _)  = o
rowNth (Suc k) (_ ∷ os) = rowNth k os
{-# COMPILE AGDA2HS rowNth #-}

hasStrictDiagFrom : Index → CallMat → Bool
hasStrictDiagFrom _ []       = False
hasStrictDiagFrom i (r ∷ rs) = eqOrder (rowNth i r) OLt || hasStrictDiagFrom (Suc i) rs
{-# COMPILE AGDA2HS hasStrictDiagFrom #-}

hasStrictDiag : CallMat → Bool
hasStrictDiag = hasStrictDiagFrom Zero
{-# COMPILE AGDA2HS hasStrictDiag #-}

isIdempotentEdge : CallEdge → Bool
isIdempotentEdge e =
  (callSrc e == callDst e)
  && eqMat (mulMat (callSrcAr e) (callMat e) (callMat e)) (callMat e)
{-# COMPILE AGDA2HS isIdempotentEdge #-}

allBool : ∀ {a : Set} → (a → Bool) → List a → Bool
allBool _ []       = True
allBool p (x ∷ xs) = p x && allBool p xs
{-# COMPILE AGDA2HS allBool #-}

checkEdgeClosed : List CallEdge → CallEdge → CallEdge → Bool
checkEdgeClosed g e1 e2 =
  if callDst e1 == callSrc e2
    then edgeInBool (compEdge e2 e1) g
    else True
{-# COMPILE AGDA2HS checkEdgeClosed #-}

isClosedGraph : List CallEdge → Bool
isClosedGraph g = allBool (λ e1 → allBool (λ e2 → checkEdgeClosed g e1 e2) g) g
{-# COMPILE AGDA2HS isClosedGraph #-}

isTerminatingGraph : List CallEdge → Bool
isTerminatingGraph g = allBool (λ e → not (isIdempotentEdge e) || hasStrictDiag (callMat e)) g
{-# COMPILE AGDA2HS isTerminatingGraph #-}

---------------------------------------------------------------------------------------------------
                   {- Scoped Size Environments & Pattern-Match Equations -}
---------------------------------------------------------------------------------------------------

data SizeEnv : (@0 α : Scope Name) → Set where
  SEEmpty  : SizeEnv mempty
  SEExtend : SizeRow → SizeEnv α → SizeEnv (α ▸ x)
{-# COMPILE AGDA2HS SizeEnv #-}

opaque
  unfolding ScopeThings RScope

  lookupSizeEnv : SizeEnv α → NameIn α → SizeRow
  lookupSizeEnv (SEExtend r _)    (⟨ _ ⟩ (Zero ⟨ _ ⟩))        = r
  lookupSizeEnv (SEExtend _ rest) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) = lookupSizeEnv rest (⟨ y ⟩ (k ⟨ p ⟩))
  lookupSizeEnv SEEmpty           (⟨ _ ⟩ (_ ⟨ () ⟩))
  {-# COMPILE AGDA2HS lookupSizeEnv #-}

  extendSizeEnvR : (r : Singleton rβ) → SizeRow → SizeEnv α → SizeEnv (α ◂▸ rβ)
  extendSizeEnvR (sing rβ) row env =
    caseRScope rβ
      (λ where {{refl}} → env)
      (λ y ys → λ where
        {{refl}} → extendSizeEnvR (sing ys) row (SEExtend {x = y} row env))
  {-# COMPILE AGDA2HS extendSizeEnvR #-}

-- | Pattern-match equation recorded when entering a `TCase d (TVar v)` branch:
--   `TDataCon peData peCon (map TVar peArgs) ≡ TVar peScrut`.
--   Soundly tracks arbitrarily deep nested constructor patterns (e.g. `fibonacci (suc (suc n))`
--   and `ackermann (suc m) (suc n)`) while rejecting unsound re-construction (`node l l`)!
record PatEq (@0 α : Scope Name) : Set where
  pattern; no-eta-equality
  constructor MkPatEq
  field
    peData  : NameData
    peCon   : NameDataCon peData
    peArgs  : List (NameIn α)
    peScrut : NameIn α
open PatEq public
{-# COMPILE AGDA2HS PatEq #-}

weakenNameIn : α ⊆ β → NameIn α → NameIn β
weakenNameIn s (⟨ y ⟩ p) = ⟨ y ⟩ coerce s p
{-# COMPILE AGDA2HS weakenNameIn #-}

weakenPatEq : α ⊆ β → PatEq α → PatEq β
weakenPatEq s (MkPatEq dn cn args sc) =
  MkPatEq dn cn (map (weakenNameIn s) args) (weakenNameIn s sc)
{-# COMPILE AGDA2HS weakenPatEq #-}

weakenPatEqs : α ⊆ β → List (PatEq α) → List (PatEq β)
weakenPatEqs s = map (weakenPatEq s)
{-# COMPILE AGDA2HS weakenPatEqs #-}

opaque
  unfolding ScopeThings RScope

  -- List of variables corresponding to an RScope extension `α ◂▸ rβ` (outermost to innermost)
  rScopeVars : (r : Singleton rβ) → List (NameIn (α ◂▸ rβ))
  rScopeVars (sing rβ) =
    caseRScope rβ
      (λ where {{refl}} → [])
      (λ y ys → λ where
        {{refl}} → weakenNameIn (subExtScope (sing ys) subRefl) (⟨ y ⟩ inHere) ∷ rScopeVars (sing ys))
  {-# COMPILE AGDA2HS rScopeVars #-}

idxToNat : Index → Nat
idxToNat Zero    = 0
idxToNat (Suc k) = 1 + idxToNat k
{-# COMPILE AGDA2HS idxToNat #-}

nameInNat : NameIn α → Nat
nameInNat x = idxToNat (value (proj₂ x))
{-# COMPILE AGDA2HS nameInNat #-}

decNameEq : NameIn α → NameIn α → Bool
decNameEq x y = value (decIn (proj₂ x) (proj₂ y))
{-# COMPILE AGDA2HS decNameEq #-}

eqNameList : List (NameIn α) → List (NameIn α) → Bool
eqNameList []       []       = True
eqNameList (x ∷ xs) (y ∷ ys) = decNameEq x y && eqNameList xs ys
eqNameList _        _        = False
{-# COMPILE AGDA2HS eqNameList #-}

findPatEq : (dn : NameData) → NameDataCon dn → List (NameIn α) → List (PatEq α) → Maybe (NameIn α)
findPatEq _  _  _    [] = Nothing
findPatEq {α = α} dn cn args (MkPatEq dn' cn' args' sc ∷ rest) =
  compareData (decIn (proj₂ dn) (proj₂ dn'))
  where
    pick : Bool → Maybe (NameIn α)
    pick True  = Just sc
    pick False = findPatEq dn cn args rest

    compareData : Dec (dn ≡ dn') → Maybe (NameIn α)
    compareData (True ⟨ refl ⟩) = pick (value (decInR (proj₂ cn) (proj₂ cn')) && eqNameList args args')
    compareData (False ⟨ _ ⟩) = findPatEq dn cn args rest
{-# COMPILE AGDA2HS findPatEq #-}

-- Bottom-up evaluation of a term to an equivalent in-scope variable via recorded `PatEq`s.
evalTermVar  : List (PatEq α) → Term α → Maybe (NameIn α)
evalTermVars : List (PatEq α) → TermS α rβ → Maybe (List (NameIn α))

evalTermVar _   (TVar x)             = Just x
evalTermVar eqs (TAnn u _)           = evalTermVar eqs u
evalTermVar eqs (TDataCon {d = d} c args) =
  maybe Nothing (λ vs → findPatEq d c vs eqs) (evalTermVars eqs args)
evalTermVar _   _                    = Nothing
{-# COMPILE AGDA2HS evalTermVar #-}

evalTermVars _   TSNil         = Just []
evalTermVars eqs (TSCons u us) =
  maybe Nothing (λ v → maybe Nothing (λ vs → Just (v ∷ vs)) (evalTermVars eqs us)) (evalTermVar eqs u)
{-# COMPILE AGDA2HS evalTermVars #-}

-- Sound size row for a nullary constructor `c []` (height 0):
-- strictly smaller (`OLt`) than any caller parameter that has been destructed by a
-- non-nullary constructor (witnessed by an `OLt` entry in `env`), and `OUn` otherwise.
nullaryRow : Index → SizeEnv α → SizeRow
nullaryRow ar SEEmpty          = unknownRow ar
nullaryRow ar (SEExtend r env) = joinRows (appStrictRow r) (nullaryRow ar env)
{-# COMPILE AGDA2HS nullaryRow #-}

-- Extract the sound size relation of an arbitrary argument term `t` w.r.t. the caller's parameters.
termSizeRow : Index → SizeEnv α → List (PatEq α) → Term α → SizeRow
termSizeRow _  env _   (TVar x)   = lookupSizeEnv env x
termSizeRow ar env eqs (TAnn u _) = termSizeRow ar env eqs u
termSizeRow ar env eqs (TApp u _) = appStrictRow (termSizeRow ar env eqs u)
termSizeRow {α = α} ar env eqs (TDataCon {d = d} c args) =
  maybe (unknownRow ar) reconstructed (evalTermVars eqs args)
  where
    reconstructed : List (NameIn α) → SizeRow
    reconstructed [] =
      let base = nullaryRow ar env
      in maybe base (λ sc → joinRows base (lookupSizeEnv env sc)) (findPatEq d c [] eqs)
    reconstructed (v ∷ vs) =
      maybe (unknownRow ar) (lookupSizeEnv env) (findPatEq d c (v ∷ vs) eqs)
termSizeRow ar _   _   _          = unknownRow ar
{-# COMPILE AGDA2HS termSizeRow #-}

-- | Guardedness step when entering a record constructor `TRecCon rn`:
--   - A `coinductive` record upgrades a guard-preserving (`OLe`) context to guarded (`OLt`),
--     keeps an already-guarded (`OLt`) context guarded (`OLt`), and NEVER rescues a
--     destructor-invalidated (`OUn`) context (rejecting e.g. `unbox (record { unbox = bad })`).
--   - An `inductive` record preserves the current guard order unchanged.
guardStep : Bool → Order → Order
guardStep True  OLe = OLt
guardStep True  OLt = OLt
guardStep True  OUn = OUn
guardStep False g   = g
{-# COMPILE AGDA2HS guardStep #-}

buildArgRows : Index → Index → SizeEnv α → List (PatEq α) → List (Term α) → CallMat
buildArgRows _  Zero    _   _   _            = []
buildArgRows ar (Suc m) env eqs []           = (OUn ∷ unknownRow ar) ∷ buildArgRows ar m env eqs []
buildArgRows ar (Suc m) env eqs (a ∷ rest)   =
  (OUn ∷ termSizeRow ar env eqs a) ∷ buildArgRows ar m env eqs rest
{-# COMPILE AGDA2HS buildArgRows #-}

-- | Build the unified `(calleeAr + 1) × (callerAr + 1)` SCP + Guardedness call matrix:
--   Row 0 (guard):   `gd ∷ unknownRow callerAr`
--   Row i (arg i-1): `OUn ∷ termSizeRow callerAr env eqs arg_{i-1}`
buildCallMat : Order → Index → Index → SizeEnv α → List (PatEq α) → List (Term α) → CallMat
buildCallMat gd ar calleeAr env eqs args =
  (gd ∷ unknownRow ar) ∷ buildArgRows ar calleeAr env eqs args
{-# COMPILE AGDA2HS buildCallMat #-}

funArity : Term α → Index
funArity (TLam _ body) = Suc (funArity body)
funArity _             = Zero
{-# COMPILE AGDA2HS funArity #-}

unAppsAcc : Term α → List (Term α) → Term α × List (Term α)
unAppsAcc (TApp u v) acc = unAppsAcc u (v ∷ acc)
unAppsAcc t          acc = (t , acc)
{-# COMPILE AGDA2HS unAppsAcc #-}

unAppSpine : Term α → Term α × List (Term α)
unAppSpine t = unAppsAcc t []
{-# COMPILE AGDA2HS unAppSpine #-}

---------------------------------------------------------------------------------------------------
                           {- Sound Call-Coverage Inference Rules -}
---------------------------------------------------------------------------------------------------

data TermCallsCovered     (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} → @0 Order → @0 SizeEnv α → @0 List (PatEq α) → @0 Term α → Set

data SortCallsCovered     (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} → @0 SizeEnv α → @0 List (PatEq α) → @0 Sort α → Set

data TypeCallsCovered     (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} → @0 SizeEnv α → @0 List (PatEq α) → @0 Type α → Set

data TermSCallsCovered    (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} {@0 rβ : RScope Name} → @0 Order → @0 SizeEnv α → @0 List (PatEq α) → @0 TermS α rβ → Set

data ListCallsCovered     (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} → @0 SizeEnv α → @0 List (PatEq α) → @0 List (Term α) → Set

data BranchCallsCovered   (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  {@0 α : Scope Name} (@0 gd : Order) (@0 env : SizeEnv α) (@0 eqs : List (PatEq α))
  (@0 scrutRow : SizeRow) (@0 mScrut : Maybe (NameIn α))
  {@0 d : NameData} : {@0 c : NameDataCon d} → @0 Branch α c → Set

data BranchesCallsCovered (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  {@0 α : Scope Name} (@0 gd : Order) (@0 env : SizeEnv α) (@0 eqs : List (PatEq α))
  (@0 scrutRow : SizeRow) (@0 mScrut : Maybe (NameIn α))
  {@0 d : NameData} : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → Set

data SpineCallsCovered (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  : {@0 α : Scope Name} → @0 Order → @0 SizeEnv α → @0 List (PatEq α) → @0 List SizeRow → @0 Term α → Set

data BranchSpineCallsCovered (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  {@0 α : Scope Name} (@0 gd : Order) (@0 env : SizeEnv α) (@0 eqs : List (PatEq α))
  (@0 scrutRow : SizeRow) (@0 mScrut : Maybe (NameIn α)) (@0 argRows : List SizeRow)
  {@0 d : NameData} : {@0 c : NameDataCon d} → @0 Branch α c → Set

data BranchesSpineCallsCovered (@0 g : List CallEdge) (@0 caller : Nat) (@0 callerAr : Index)
  {@0 α : Scope Name} (@0 gd : Order) (@0 env : SizeEnv α) (@0 eqs : List (PatEq α))
  (@0 scrutRow : SizeRow) (@0 mScrut : Maybe (NameIn α)) (@0 argRows : List SizeRow)
  {@0 d : NameData} : {@0 cs : RScope (NameDataCon d)} → @0 Branches α d cs → Set

data SortCallsCovered g caller callerAr where
  SCSortTyp     : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 l : Term α}
                → TermCallsCovered g caller callerAr OUn env eqs l
                → SortCallsCovered g caller callerAr env eqs (STyp l)
  SCSortProp    : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 l : Term α}
                → TermCallsCovered g caller callerAr OUn env eqs l
                → SortCallsCovered g caller callerAr env eqs (SProp l)
  SCSortSSet    : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 l : Term α}
                → TermCallsCovered g caller callerAr OUn env eqs l
                → SortCallsCovered g caller callerAr env eqs (SSSet l)
  SCSortInf     : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 n : Nat}
                → SortCallsCovered g caller callerAr env eqs (SInf n)
  SCSortPropInf : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 n : Nat}
                → SortCallsCovered g caller callerAr env eqs (SPropInf n)
  SCSortSSetInf : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 n : Nat}
                → SortCallsCovered g caller callerAr env eqs (SSSetInf n)

data TypeCallsCovered g caller callerAr where
  TCType : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 s : Sort α} {@0 u : Term α}
         → SortCallsCovered g caller callerAr env eqs s
         → TermCallsCovered g caller callerAr OUn env eqs u
         → TypeCallsCovered g caller callerAr env eqs (El s u)

data TermCallsCovered g caller callerAr where
  TCVar : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} (x : NameIn α)
        → TermCallsCovered g caller callerAr gd env eqs (TVar x)

  TCFunCall : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 t : Term α}
            → (h : NameIn defScope)
            → (@0 hBody : Term mempty)
            → @0 getDefinition sig h ≡ FunctionDef hBody
            → (@0 args : List (Term α))
            → @0 unAppSpine t ≡ (TDef h , args)
            → @0 edgeInBool (MkCallEdge caller (Suc callerAr) (nameInNat h)
                                        (buildCallMat gd callerAr (funArity hBody) env eqs args)) g ≡ True
            → ListCallsCovered g caller callerAr env eqs args
            → TermCallsCovered g caller callerAr gd env eqs t

  TCAxiomCall : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 t : Term α}
              → (h : NameIn defScope)
              → @0 getDefinition sig h ≡ AxiomDef
              → (@0 args : List (Term α))
              → @0 unAppSpine t ≡ (TDef h , args)
              → ListCallsCovered g caller callerAr env eqs args
              → TermCallsCovered g caller callerAr gd env eqs t

  TCData : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
           (d : NameData) {@0 ps : TermS α (dataParScope d)} {@0 is : TermS α (dataIxScope d)}
         → TermSCallsCovered g caller callerAr OUn env eqs ps
         → TermSCallsCovered g caller callerAr OUn env eqs is
         → TermCallsCovered g caller callerAr gd env eqs (TData d ps is)

  TCRec : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          (rn : NameRec) {@0 ps : TermS α (recParScope rn)}
        → TermSCallsCovered g caller callerAr OUn env eqs ps
        → TermCallsCovered g caller callerAr gd env eqs (TRec rn ps)

  TCDataCon : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
              {d : NameData} (c : NameDataCon d) {@0 us : TermS α (dataFieldScope c)}
            → TermSCallsCovered g caller callerAr gd env eqs us
            → TermCallsCovered g caller callerAr gd env eqs (TDataCon {d = d} c us)

  TCRecCon : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
             (rn : NameRec) {@0 us : TermS α (recFieldScope rn)}
           → TermSCallsCovered g caller callerAr (guardStep (recCoinductive (sigRecs sig rn)) gd) env eqs us
           → TermCallsCovered g caller callerAr gd env eqs (TRecCon rn us)

  TCLam : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 body : Term (α ▸ x)}
        → TermCallsCovered g caller callerAr gd
            (SEExtend (unknownRow callerAr) env)
            (weakenPatEqs (subBindDrop subRefl) eqs)
            body
        → TermCallsCovered g caller callerAr gd env eqs (TLam x body)

  TCApp : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 u v : Term α}
        → TermCallsCovered g caller callerAr OUn env eqs u
        → TermCallsCovered g caller callerAr OUn env eqs v
        → TermCallsCovered g caller callerAr gd env eqs (TApp u v)

  TCProj : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
           {rn : NameRec} {@0 u : Term α} (f : NameProj rn)
         → TermCallsCovered g caller callerAr OUn env eqs u
         → TermCallsCovered g caller callerAr gd env eqs (TProj {rn = rn} u f)

  TCCaseVar : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
              (d : NameData) (r : Singleton (dataIxScope d)) (v : NameIn α)
              {@0 bs : Branches α d (AllNameCon d)} {@0 m : Type (α ◂▸ dataIxScope d ▸ x)}
            → TypeCallsCovered g caller callerAr
                (SEExtend (unknownRow callerAr) (extendSizeEnvR r (unknownRow callerAr) env))
                (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
                m
            → BranchesCallsCovered g caller callerAr gd env eqs (lookupSizeEnv env v) (Just v) bs
            → TermCallsCovered g caller callerAr gd env eqs (TCase d r (TVar v) bs m)

  TCCaseTerm : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
               (d : NameData) (r : Singleton (dataIxScope d)) {@0 u : Term α}
               {@0 bs : Branches α d (AllNameCon d)} {@0 m : Type (α ◂▸ dataIxScope d ▸ x)}
             → TermCallsCovered g caller callerAr OUn env eqs u
             → TypeCallsCovered g caller callerAr
                 (SEExtend (unknownRow callerAr) (extendSizeEnvR r (unknownRow callerAr) env))
                 (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
                 m
             → BranchesCallsCovered g caller callerAr gd env eqs (termSizeRow callerAr env eqs u) Nothing bs
             → TermCallsCovered g caller callerAr gd env eqs (TCase d r u bs m)

  TCPi : ∀ {@0 α} {@0 q : Qty} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
         {@0 a : Type α} {@0 b : Type (α ▸ x)}
       → TypeCallsCovered g caller callerAr env eqs a
       → TypeCallsCovered g caller callerAr
           (SEExtend (unknownRow callerAr) env)
           (weakenPatEqs (subBindDrop subRefl) eqs)
           b
       → TermCallsCovered g caller callerAr gd env eqs (TPi q x a b)

  TCSort : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 s : Sort α}
         → SortCallsCovered g caller callerAr env eqs s
         → TermCallsCovered g caller callerAr gd env eqs (TSort s)

  TCLevel : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          → TermCallsCovered g caller callerAr gd env eqs TLevel

  TCLZero : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          → TermCallsCovered g caller callerAr gd env eqs TLZero

  TCLSuc : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 u : Term α}
         → TermCallsCovered g caller callerAr OUn env eqs u
         → TermCallsCovered g caller callerAr gd env eqs (TLSuc u)

  TCLMax : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 u v : Term α}
         → TermCallsCovered g caller callerAr OUn env eqs u
         → TermCallsCovered g caller callerAr OUn env eqs v
         → TermCallsCovered g caller callerAr gd env eqs (TLMax u v)

  TCPrimTy : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 pt : PrimType}
           → TermCallsCovered g caller callerAr gd env eqs (TPrimTy pt)

  TCLit : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 lit : Literal}
        → TermCallsCovered g caller callerAr gd env eqs (TLit lit)

  TCLet : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          {@0 u : Term α} {@0 v : Term (α ▸ x)}
        → TermCallsCovered g caller callerAr OUn env eqs u
        → TermCallsCovered g caller callerAr gd
            (SEExtend (termSizeRow callerAr env eqs u) env)
            (weakenPatEqs (subBindDrop subRefl) eqs)
            v
        → TermCallsCovered g caller callerAr gd env eqs (TLet x u v)

  TCAnn : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 u : Term α} {@0 a : Type α}
        → TermCallsCovered g caller callerAr gd env eqs u
        → TypeCallsCovered g caller callerAr env eqs a
        → TermCallsCovered g caller callerAr gd env eqs (TAnn u a)

  -- Immediate beta / dependent-case-motive application spine `h • a₁ • ... • aₖ`
  -- preserving argument size rows across generalized `TCase` motives and beta-redexes.
  TCSpine : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 t : Term α}
          → (@0 h : Term α)
          → (@0 args : List (Term α))
          → @0 unAppSpine t ≡ (h , args)
          → ListCallsCovered g caller callerAr env eqs args
          → SpineCallsCovered g caller callerAr gd env eqs (map (termSizeRow callerAr env eqs) args) h
          → TermCallsCovered g caller callerAr gd env eqs t

data TermSCallsCovered g caller callerAr where
  TCSNil  : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          → TermSCallsCovered g caller callerAr gd env eqs TSNil
  TCSCons : ∀ {@0 α} {@0 x : Name} {@0 rβ : RScope Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
            {@0 u : Term α} {@0 us : TermS α rβ}
          → TermCallsCovered g caller callerAr gd env eqs u
          → TermSCallsCovered g caller callerAr gd env eqs us
          → TermSCallsCovered g caller callerAr gd env eqs (TSCons {x = x} u us)

data ListCallsCovered g caller callerAr where
  TCLNil  : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
          → ListCallsCovered g caller callerAr env eqs []
  TCLCons : ∀ {@0 α} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 u : Term α} {@0 us : List (Term α)}
          → TermCallsCovered g caller callerAr OUn env eqs u
          → ListCallsCovered g caller callerAr env eqs us
          → ListCallsCovered g caller callerAr env eqs (u ∷ us)

branchPatEqs : ∀ {@0 α} (d : NameData) (c : NameDataCon d) (r : Singleton (dataFieldScope c))
               → Maybe (NameIn α) → List (PatEq α) → List (PatEq (α ◂▸ dataFieldScope c))
branchPatEqs d c r Nothing  eqs = weakenPatEqs (subExtScope r subRefl) eqs
branchPatEqs d c r (Just v) eqs =
  let s = subExtScope r subRefl
  in MkPatEq d c (rScopeVars r) (weakenNameIn s v) ∷ weakenPatEqs s eqs
{-# COMPILE AGDA2HS branchPatEqs #-}

data BranchCallsCovered g caller callerAr {α} gd env eqs scrutRow mScrut {d} where
  TCBBranch : (c : NameDataCon d) (r : Singleton (dataFieldScope c))
              {@0 rhs : Term (α ◂▸ dataFieldScope c)}
            → TermCallsCovered g caller callerAr gd
                (extendSizeEnvR r (descRow scrutRow) env)
                (branchPatEqs d c r mScrut eqs)
                rhs
            → BranchCallsCovered g caller callerAr gd env eqs scrutRow mScrut (BBranch (sing c) r rhs)

  TCBAbsurd : (c : NameDataCon d) (r : Singleton (dataFieldScope c))
            → BranchCallsCovered g caller callerAr gd env eqs scrutRow mScrut (BAbsurd (sing c) r)

data BranchesCallsCovered g caller callerAr {α} gd env eqs scrutRow mScrut {d} where
  TCBsNil  : BranchesCallsCovered g caller callerAr gd env eqs scrutRow mScrut BsNil
  TCBsCons : ∀ {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
             {@0 b : Branch α c} {@0 bs : Branches α d cs}
           → BranchCallsCovered g caller callerAr gd env eqs scrutRow mScrut b
           → BranchesCallsCovered g caller callerAr gd env eqs scrutRow mScrut bs
           → BranchesCallsCovered g caller callerAr gd env eqs scrutRow mScrut (BsCons b bs)

data SpineCallsCovered g caller callerAr where
  SCSDone : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)} {@0 t : Term α}
          → TermCallsCovered g caller callerAr gd env eqs t
          → SpineCallsCovered g caller callerAr gd env eqs [] t

  SCSDrop : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
              {@0 rs : List SizeRow} {@0 t : Term α}
          → TermCallsCovered g caller callerAr OUn env eqs t
          → SpineCallsCovered g caller callerAr gd env eqs rs t

  SCSLam : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
             {@0 r : SizeRow} {@0 rs : List SizeRow} {@0 body : Term (α ▸ x)}
         → SpineCallsCovered g caller callerAr gd
             (SEExtend r env)
             (weakenPatEqs (subBindDrop subRefl) eqs)
             rs body
         → SpineCallsCovered g caller callerAr gd env eqs (r ∷ rs) (TLam x body)

  SCSAnn : ∀ {@0 α} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
             {@0 rs : List SizeRow} {@0 u : Term α} {@0 a : Type α}
         → SpineCallsCovered g caller callerAr gd env eqs rs u
         → TypeCallsCovered g caller callerAr env eqs a
         → SpineCallsCovered g caller callerAr gd env eqs rs (TAnn u a)

  SCSLet : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
             {@0 rs : List SizeRow} {@0 u : Term α} {@0 v : Term (α ▸ x)}
         → TermCallsCovered g caller callerAr OUn env eqs u
         → SpineCallsCovered g caller callerAr gd
             (SEExtend (termSizeRow callerAr env eqs u) env)
             (weakenPatEqs (subBindDrop subRefl) eqs)
             rs v
         → SpineCallsCovered g caller callerAr gd env eqs rs (TLet x u v)

  SCSCaseVar : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
                 {@0 rs : List SizeRow}
                 (d : NameData) (r : Singleton (dataIxScope d)) (v : NameIn α)
                 {@0 bs : Branches α d (AllNameCon d)} {@0 m : Type (α ◂▸ dataIxScope d ▸ x)}
             → TypeCallsCovered g caller callerAr
                 (SEExtend (unknownRow callerAr) (extendSizeEnvR r (unknownRow callerAr) env))
                 (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
                 m
             → BranchesSpineCallsCovered g caller callerAr gd env eqs (lookupSizeEnv env v) (Just v) rs bs
             → SpineCallsCovered g caller callerAr gd env eqs rs (TCase d r (TVar v) bs m)

  SCSCaseTerm : ∀ {@0 α} {@0 x : Name} {@0 gd : Order} {@0 env : SizeEnv α} {@0 eqs : List (PatEq α)}
                  {@0 rs : List SizeRow}
                  (d : NameData) (r : Singleton (dataIxScope d)) {@0 u : Term α}
                  {@0 bs : Branches α d (AllNameCon d)} {@0 m : Type (α ◂▸ dataIxScope d ▸ x)}
              → TermCallsCovered g caller callerAr OUn env eqs u
              → TypeCallsCovered g caller callerAr
                  (SEExtend (unknownRow callerAr) (extendSizeEnvR r (unknownRow callerAr) env))
                  (weakenPatEqs (subBindDrop (subExtScope r subRefl)) eqs)
                  m
              → BranchesSpineCallsCovered g caller callerAr gd env eqs (termSizeRow callerAr env eqs u) Nothing rs bs
              → SpineCallsCovered g caller callerAr gd env eqs rs (TCase d r u bs m)

data BranchSpineCallsCovered g caller callerAr {α} gd env eqs scrutRow mScrut argRows {d} where
  SCSBBranch : (c : NameDataCon d) (r : Singleton (dataFieldScope c))
               {@0 rhs : Term (α ◂▸ dataFieldScope c)}
             → SpineCallsCovered g caller callerAr gd
                 (extendSizeEnvR r (descRow scrutRow) env)
                 (branchPatEqs d c r mScrut eqs)
                 argRows rhs
             → BranchSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows (BBranch (sing c) r rhs)

  SCSBAbsurd : (c : NameDataCon d) (r : Singleton (dataFieldScope c))
             → BranchSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows (BAbsurd (sing c) r)

data BranchesSpineCallsCovered g caller callerAr {α} gd env eqs scrutRow mScrut argRows {d} where
  SCSBsNil  : BranchesSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows BsNil
  SCSBsCons : ∀ {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
              {@0 b : Branch α c} {@0 bs : Branches α d cs}
            → BranchSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows b
            → BranchesSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows bs
            → BranchesSpineCallsCovered g caller callerAr gd env eqs scrutRow mScrut argRows (BsCons b bs)

{-# COMPILE AGDA2HS SortCallsCovered          #-}
{-# COMPILE AGDA2HS TypeCallsCovered          #-}
{-# COMPILE AGDA2HS TermCallsCovered          #-}
{-# COMPILE AGDA2HS TermSCallsCovered         #-}
{-# COMPILE AGDA2HS ListCallsCovered          #-}
{-# COMPILE AGDA2HS BranchCallsCovered        #-}
{-# COMPILE AGDA2HS BranchesCallsCovered      #-}
{-# COMPILE AGDA2HS SpineCallsCovered         #-}
{-# COMPILE AGDA2HS BranchSpineCallsCovered   #-}
{-# COMPILE AGDA2HS BranchesSpineCallsCovered #-}

-- | Peeling leading top-level `TLam`s of a function definition to bind its formal parameters
--   with identity size relations `unitRow cur totalAr`, starting body in guard-preserving `OLe`.
data PeelCallsCovered (@0 g : List CallEdge) (@0 caller : Nat) (@0 totalAr : Index)
  : {@0 α : Scope Name} → @0 Index → @0 SizeEnv α → @0 Term α → Set where
  PLLam  : ∀ {@0 α} {@0 x : Name} {@0 cur : Index} {@0 env : SizeEnv α} {@0 body : Term (α ▸ x)}
         → PeelCallsCovered g caller totalAr (Suc cur) (SEExtend (unitRow cur totalAr) env) body
         → PeelCallsCovered g caller totalAr cur env (TLam x body)
  PLBody : ∀ {@0 α} {@0 cur : Index} {@0 env : SizeEnv α} {@0 body : Term α}
         → TermCallsCovered g caller totalAr OLe env [] body
         → PeelCallsCovered g caller totalAr cur env body

data DefCallsCovered (@0 g : List CallEdge) : @0 NameIn defScope → Set where
  DCCFun   : (f : NameIn defScope)
           → (@0 body : Term mempty)
           → @0 getDefinition sig f ≡ FunctionDef body
           → PeelCallsCovered g (nameInNat f) (funArity body) Zero SEEmpty body
           → DefCallsCovered g f
  DCCAxiom : (f : NameIn defScope)
           → @0 getDefinition sig f ≡ AxiomDef
           → DefCallsCovered g f

{-# COMPILE AGDA2HS PeelCallsCovered #-}
{-# COMPILE AGDA2HS DefCallsCovered  #-}

---------------------------------------------------------------------------------------------------
                          {- Erased-signature helper constructors -}
---------------------------------------------------------------------------------------------------

tcFunCall' : ∀ {@0 g caller callerAr α gd env eqs} {@0 t : Term α}
           → (h : NameIn defScope)
           → (@0 hBody : Term mempty)
           → @0 getDefinition sig h ≡ FunctionDef hBody
           → (@0 args : List (Term α))
           → @0 unAppSpine t ≡ (TDef h , args)
           → @0 edgeInBool (MkCallEdge caller (Suc callerAr) (nameInNat h)
                                       (buildCallMat gd callerAr (funArity hBody) env eqs args)) g ≡ True
           → ListCallsCovered g caller callerAr env eqs args
           → TermCallsCovered g caller callerAr gd env eqs t
tcFunCall' h hBody heq args ueq ein dargs = TCFunCall h hBody heq args ueq ein dargs
{-# COMPILE AGDA2HS tcFunCall' #-}

tcAxiomCall' : ∀ {@0 g caller callerAr α gd env eqs} {@0 t : Term α}
             → (h : NameIn defScope)
             → @0 getDefinition sig h ≡ AxiomDef
             → (@0 args : List (Term α))
             → @0 unAppSpine t ≡ (TDef h , args)
             → ListCallsCovered g caller callerAr env eqs args
             → TermCallsCovered g caller callerAr gd env eqs t
tcAxiomCall' h heq args ueq dargs = TCAxiomCall h heq args ueq dargs
{-# COMPILE AGDA2HS tcAxiomCall' #-}

tcSpine' : ∀ {@0 g caller callerAr α gd env eqs} {@0 t : Term α}
         → (@0 h : Term α)
         → (@0 args : List (Term α))
         → @0 unAppSpine t ≡ (h , args)
         → ListCallsCovered g caller callerAr env eqs args
         → SpineCallsCovered g caller callerAr gd env eqs (map (termSizeRow callerAr env eqs) args) h
         → TermCallsCovered g caller callerAr gd env eqs t
tcSpine' h args ueq dargs dh = TCSpine h args ueq dargs dh
{-# COMPILE AGDA2HS tcSpine' #-}

tcRecCon' : ∀ {@0 g caller callerAr α gd env eqs}
          → (rn : NameRec)
          → (@0 rt : Record rn) → @0 sigRecs sig rn ≡ rt
          → {@0 us : TermS α (recFieldScope rn)}
          → TermSCallsCovered g caller callerAr (guardStep (recCoinductive rt) gd) env eqs us
          → TermCallsCovered g caller callerAr gd env eqs (TRecCon rn us)
tcRecCon' rn rt refl dus = TCRecCon rn dus
{-# COMPILE AGDA2HS tcRecCon' #-}

dccFun' : ∀ {@0 g} (f : NameIn defScope)
        → (@0 body : Term mempty)
        → @0 getDefinition sig f ≡ FunctionDef body
        → PeelCallsCovered g (nameInNat f) (funArity body) Zero SEEmpty body
        → DefCallsCovered g f
dccFun' f body eq d = DCCFun f body eq d
{-# COMPILE AGDA2HS dccFun' #-}

dccAxiom' : ∀ {@0 g} (f : NameIn defScope)
          → @0 getDefinition sig f ≡ AxiomDef
          → DefCallsCovered g f
dccAxiom' f eq = DCCAxiom f eq
{-# COMPILE AGDA2HS dccAxiom' #-}
