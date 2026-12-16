
open import Agda.Core.Prelude
open import Agda.Core.Name

open import Agda.Core.Syntax.Term
open import Agda.Core.Syntax.Context
open import Agda.Core.Syntax.Weakening 
open import Agda.Core.Syntax.Substitute


module Agda.Core.Syntax.Signature {{@0 globals : Globals}} where

private open module @0 G = Globals globals

private variable
  @0 x  : Name
  @0 α  : Scope Name
  @0 rβ : RScope Name
  @0 d  : NameData






---------------------------------------------------------------------------------------------------
                                        {- DataConstructor -}
---------------------------------------------------------------------------------------------------

record DataConstructor {@0 d : NameData} (@0 c : NameDataCon d) : Set where
  no-eta-equality
  private
    @0 pars : RScope Name
    pars = dataParScope d
    @0 ixs : RScope Name
    ixs  = dataIxScope d
  field
    conIndTel : Telescope (mempty ◂▸ pars) (dataFieldScope c)
    -- the TypeS of the indices of c
    conIx     :  TermS (mempty ◂▸ pars ◂▸ dataFieldScope c) ixs
    -- how the indices are constructed given parameters and c indices

  instConIndTel : TermS α (dataParScope d) → Telescope α (dataFieldScope c)
  instConIndTel tPars = subst (extSubst ⌈⌉ tPars) conIndTel
  {-# COMPILE AGDA2HS instConIndTel inline #-}

open DataConstructor public
{-# COMPILE AGDA2HS DataConstructor #-}

instConIx : {@0 c : NameDataCon d} (con : DataConstructor c)
  → TermS α (dataParScope d) → TermS α (dataFieldScope c) → TermS α (dataIxScope d)
instConIx con tPars tInd = subst (extSubst (extSubst ⌈⌉ tPars) tInd) (conIx con)
{-# COMPILE AGDA2HS instConIx #-}

---------------------------------------------------------------------------------------------------
                                          {- Datatype -}
---------------------------------------------------------------------------------------------------
record Datatype (@0 d : NameData) : Set where
  no-eta-equality
  private
    @0 pars : RScope Name
    pars = dataParScope d
    @0 ixs : RScope Name
    ixs  = dataIxScope d
  field
    dataSort             : Sort (mempty ◂▸ pars)
    dataParTel           : Telescope mempty pars
    dataIxTel            : Telescope (mempty ◂▸ pars) ixs
    dataConstructors     : List (NameDataCon d) -- for Haskell side

  instDataSort : TermS α (dataParScope d) → Sort α
  instDataSort tPars = subst (extSubst ⌈⌉ tPars) dataSort
  {-# COMPILE AGDA2HS instDataSort inline #-}

  instDataParTel : Telescope α (dataParScope d)
  instDataParTel = subst ⌈⌉ dataParTel
  {-# COMPILE AGDA2HS instDataParTel inline #-}

  instDataIxTel : TermS α (dataParScope d) → Telescope α (dataIxScope d)
  instDataIxTel tPars = subst (extSubst ⌈⌉ tPars) dataIxTel
  {-# COMPILE AGDA2HS instDataIxTel inline #-}

open Datatype public
{-# COMPILE AGDA2HS Datatype #-}



---------------------------------------------------------------------------------------------------
                                          {- Record -}
---------------------------------------------------------------------------------------------------
record Record (@0 rn : NameRec) : Set where
  no-eta-equality
  private
    @0 pars : RScope Name
    pars = recParScope rn
  field
    recSort         : Sort (mempty ◂▸ pars)
    recEta          : Bool
    recCoinductive  : Bool
    -- The telescope of all the parameters of the record type
    recParTel       : Telescope mempty pars
    -- The telescope of all the arguments of the record constructor
    recConArgTel    : Telescope (mempty ◂▸ pars) (recFieldScope rn)

  -- instantiated telescope of the record constructor, given some parameters
  instRecConArgTel : TermS α (recParScope rn) → Telescope α (recFieldScope rn)
  instRecConArgTel tPars = subst (extSubst ⌈⌉ tPars) recConArgTel
  {-# COMPILE AGDA2HS instRecConArgTel inline #-}
                                            
  instRecSort : TermS α (recParScope rn) → Sort α
  instRecSort tPars = subst (extSubst ⌈⌉ tPars) recSort
  {-# COMPILE AGDA2HS instRecSort inline #-}

  instRecParTel : Telescope α (recParScope rn)
  instRecParTel = subst ⌈⌉ recParTel
  {-# COMPILE AGDA2HS instRecParTel inline #-}

  -- argTermSFieldScopeToTermSParScope : TermS α (recFieldScope rn) → TermS α (recParScope rn)
  -- argTermSFieldScopeToTermSParScope = {!!}


open Record public
{-# COMPILE AGDA2HS Record #-}

---------------------------------------------------------------------------------------------------
                                          {- Signature -}
---------------------------------------------------------------------------------------------------
data SigDefinition : Set where
  FunctionDef : (funBody : Term mempty) → SigDefinition
  AxiomDef    : SigDefinition
{-# COMPILE AGDA2HS SigDefinition #-}

record Signature : Set where
  no-eta-equality
  field
    sigData   : (d : NameData) → Datatype d
    sigDefs   : (f : NameIn defScope)  → Type mempty × SigDefinition
    sigDefQty : (f : NameIn defScope)  → Qty
    -- Do not erase d, (d,c) is needed to find the constructor
    sigCons   : (d : NameData) (c : NameDataCon d) → DataConstructor c
    sigRecs   : (recordName : NameRec) → Record recordName
    -- sigRecCons : (rn : NameRec) (c : NameRecCon rn) → RecConstructor c
    -- sigProjFuncs : (rn : NameRec) (proj : NameProj rn) → ProjectionFunction proj

open Signature public
{-# COMPILE AGDA2HS Signature #-}

getDefQty : Signature → (x : NameIn defScope) → Qty
getDefQty sig x = sigDefQty sig x
{-# COMPILE AGDA2HS getDefQty #-}

getType : Signature → (x : NameIn defScope) → Type α
getType sig x = subst ⌈⌉ (fst typeAndSigDef)
  where
    -- inlining this seems to trigger a bug in agda2hs
    -- TODO: investigate further
    typeAndSigDef = sigDefs sig x
{-# COMPILE AGDA2HS getType #-}

getDefinition : Signature → (x : NameIn defScope) → SigDefinition
getDefinition sig x = snd typeAndSigDef
  where
    -- see above
    typeAndSigDef = sigDefs sig x
{-# COMPILE AGDA2HS getDefinition #-}

defBody : SigDefinition → Maybe (Term mempty)
defBody (FunctionDef body) = Just body
defBody AxiomDef           = Nothing
{-# COMPILE AGDA2HS defBody #-}

getBody : Signature → (x : NameIn defScope) → Maybe (Term mempty)
getBody sig x = defBody (getDefinition sig x)
{-# COMPILE AGDA2HS getBody #-}

---------------------------------------------------------------------------------------------------
                               {- Type & Scope Helpers for Rules -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding RScope

  etaProjTermS : {@0 rscope : RScope Name} → Singleton rscope
    → (NameInR rscope → Term α) → TermS α rscope
  etaProjTermS ([] ⟨ refl ⟩)                    _ = TSNil
  etaProjTermS ((Erased name ∷ names) ⟨ refl ⟩) f =
    name ↦ f (⟨ name ⟩ inRHere) ◂ etaProjTermS
      (names ⟨ refl ⟩)
      (λ where (⟨ y ⟩ p) → f (⟨ y ⟩ inRThere p))
  {-# COMPILE AGDA2HS etaProjTermS #-}

opaque
  unfolding Scope RScope

  lookupNameRinTel : (rs : Singleton α)
    (cargs : TermS α rβ) (tel : Telescope α rβ) (y : NameInR rβ) → Type α
  lookupNameRinTel _ _ EmptyTel y = nameInRemptyCase y
  lookupNameRinTel {α} rs (TSCons argTerm smallerTermS) (ExtendTel _ z typ smallerTel) y =
    let
      result : Type (α ▸ z)
      result = nameInRBindCase y
        (λ q → lookupNameRinTel
          (singBind rs) (weakenTermS (subBindDrop subRefl) smallerTermS) smallerTel (⟨ _ ⟩ q))
        (λ _ → weakenType (subBindDrop subRefl) typ)
    in
    substTop rs argTerm result
  {-# COMPILE AGDA2HS lookupNameRinTel #-}

dataConstructorType : {d : NameData}
                    → (dt : Datatype d)
                    → {c : NameDataCon d}
                    → (con : DataConstructor c)
                    → (pars : TermS α (dataParScope d))
                    → TermS α (dataFieldScope c)
                    → Type α
dataConstructorType {d = d} dt con pars us =
  dataType d (instDataSort dt pars) pars (instConIx con pars us)
{-# COMPILE AGDA2HS dataConstructorType #-}

recordConstructorType : {rn : NameRec}
                      → (sigRec : Record rn)
                      → TermS α (recParScope rn)
                      → Type α
recordConstructorType {rn = rn} sigRec pars = El (instRecSort sigRec pars) (TRec rn pars)
{-# COMPILE AGDA2HS recordConstructorType #-}

projectionType : {rn : NameRec}
               → (Γ : Context α)
               → (cargs : TermS α (recFieldScope rn))
               → (sigRecord : Record rn)
               → (instPars : TermS α (recParScope rn))
               → (projFunc : NameProj rn)
               → Type α
projectionType ctx cargs sigRecord instPars projFunc = lookupNameRinTel
  (singScope ctx)
  cargs
  (instRecConArgTel sigRecord instPars)
  projFunc
{-# COMPILE AGDA2HS projectionType #-}

caseMotiveCtx : (Γ : Context α)
              → (d : NameData)
              → (dt : Datatype d)
              → (iRun : Singleton (dataIxScope d))
              → (pars : TermS α (dataParScope d))
              → (@0 x : Name)
              → Context (α ◂▸ dataIxScope d ▸ x)
caseMotiveCtx ctx d dt iRun pars x =
  let sub  = subExtScope iRun subRefl
      ctx' = addContextTel ctx (instDataIxTel dt pars)
      ds   = instDataSort dt pars
      tx   = dataType d (weaken sub ds) (weaken sub pars) (termSrepeat iRun)
  in  ctx' , x ∶ tx
{-# COMPILE AGDA2HS caseMotiveCtx #-}

caseReturnType : (Γ : Context α)
               → (u : Term α)
               → (ixs : TermS α (dataIxScope d))
               → (ret : Type (α ◂▸ dataIxScope d ▸ x))
               → Type α
caseReturnType ctx u ixs ret =
  subst (extSubst (idSubst (singScope ctx)) ixs ▹ _ ↦ u) ret
{-# COMPILE AGDA2HS caseReturnType #-}

branchCtx : (Γ : Context α)
          → {@0 c : NameDataCon d}
          → (con : DataConstructor c)
          → (pars : TermS α (dataParScope d))
          → Context (α ◂▸ dataFieldScope c)
branchCtx ctx con pars = addContextTel ctx (instConIndTel con pars)
{-# COMPILE AGDA2HS branchCtx #-}

branchReturnType : (Γ : Context α)
                 → {d : NameData}
                 → (c : NameDataCon d)
                 → (con : DataConstructor c)
                 → (r : Singleton (dataFieldScope c))
                 → (pars : TermS α (dataParScope d))
                 → (ret : Type (α ◂▸ dataIxScope d ▸ x))
                 → Type (α ◂▸ dataFieldScope c)
branchReturnType {α = α} {x = x} ctx {d = d} c con r pars ret =
  let cargs  = termSrepeat r
      pars'  = weakenTermS (subExtScope r subRefl) pars
      ixs'   = instConIx con pars' cargs
      asubst = weakenSubst (subExtScope r subRefl) (idSubst (singScope ctx))
      bsubst = extSubst asubst ixs' ▹ x ↦ TDataCon c cargs
  in  subst bsubst ret
{-# COMPILE AGDA2HS branchReturnType #-}

---------------------------------------------------------------------------------------------------
                                          {- Haskell -}
---------------------------------------------------------------------------------------------------
{- Definitions for haskell part -}
data Defn : Set where
  FunctionDefn : (funBody : Term mempty) → Defn
  AxiomDefn    : Defn
  DatatypeDefn :  (@0 d : NameData) → Datatype d → Defn
  DataConstructorDefn : (@0 d : NameData) (@0 c : NameDataCon d) → DataConstructor c → Defn
  RecordDefn : (@0 r : NameRec) → Record r → Defn
  RecordConstructorDefn : Defn
  ProjDefn : Defn
{-# COMPILE AGDA2HS Defn #-}


record Definition : Set where
  no-eta-equality
  field
    defName : String
    defQty  : Qty
    defType : Type mempty
    theDef  : Defn
open Definition public
{-# COMPILE AGDA2HS Definition #-}
