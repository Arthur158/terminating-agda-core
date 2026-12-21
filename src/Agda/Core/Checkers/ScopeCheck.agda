open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.VarInTerm
open import Agda.Core.Reduce
open import Agda.Core.TCM.TCM
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Rules.Erasure
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.Termination
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Checkers.Erasure
open import Agda.Core.Checkers.OptimizeErased

module Agda.Core.Checkers.ScopeCheck where

-- Workaround for agda2hs omitting record data constructors in generated imports
{-# FOREIGN AGDA2HS import Agda.Core.GlobalScope (Globals(..)) #-}
{-# FOREIGN AGDA2HS import Agda.Core.Syntax.Signature (DataConstructor(..), Datatype(..), Record(..), Signature(..)) #-}

private variable
  a b : Set
  @0 α : Scope Name
  @0 rβ : RScope Name

---------------------------------------------------------------------------------------------------
                     {- Safe Scope/RScope Construction & Total Lookups -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding Scope RScope

  listToScope : (a → Name) → List a → Scope Name
  listToScope f []       = []
  listToScope f (x ∷ xs) = Erased (f x) ∷ listToScope f xs
  {-# COMPILE AGDA2HS listToScope #-}

  listToRScope : (a → Name) → List a → RScope Name
  listToRScope f []       = []
  listToRScope f (x ∷ xs) = Erased (f x) ∷ listToRScope f xs
  {-# COMPILE AGDA2HS listToRScope #-}

  singListScope : (f : a → Name) → (xs : List a) → Singleton (listToScope f xs)
  singListScope f []       = [] ⟨ refl ⟩
  singListScope f (x ∷ xs) =
    case singListScope f xs of λ where
      (s ⟨ eq ⟩) → (Erased (f x) ∷ s) ⟨ cong (Erased (f x) ∷_) eq ⟩
  {-# COMPILE AGDA2HS singListScope #-}

  singListRScope : (f : a → Name) → (xs : List a) → Singleton (listToRScope f xs)
  singListRScope f []       = [] ⟨ refl ⟩
  singListRScope f (x ∷ xs) =
    case singListRScope f xs of λ where
      (s ⟨ eq ⟩) → (Erased (f x) ∷ s) ⟨ cong (Erased (f x) ∷_) eq ⟩
  {-# COMPILE AGDA2HS singListRScope #-}

  -- Provably total lookup into a List indexed by a membership proof in its Scope!
  lookupList : {f : a → Name} → (xs : List a) → NameIn (listToScope f xs) → a
  lookupList []       x                             = nameInEmptyCase x
  lookupList (x ∷ xs) (⟨ _ ⟩ (Zero  ⟨ IsZero _ ⟩))  = x
  lookupList (x ∷ xs) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))   = lookupList xs (⟨ _ ⟩ (n ⟨ p ⟩))
  {-# COMPILE AGDA2HS lookupList #-}

  lookupListR : {f : a → Name} → (xs : List a) → NameInR (listToRScope f xs) → a
  lookupListR []       x                              = nameInRemptyCase x
  lookupListR (x ∷ xs) (⟨ _ ⟩ (Zero  ⟨ IsZeroR _ ⟩))  = x
  lookupListR (x ∷ xs) (⟨ _ ⟩ (Suc n ⟨ IsSucR p ⟩))   = lookupListR xs (⟨ _ ⟩ (n ⟨ p ⟩))
  {-# COMPILE AGDA2HS lookupListR #-}

  -- Runtime bounds-checked conversion from Nat to NameIn α (no Nat pattern match, agda2hs-clean!)
  scopeCheckNatInGo : {@0 β : Scope Name} → Nat → Nat → Singleton β → Either String (NameIn β)
  scopeCheckNatInGo _      _   ([] ⟨ refl ⟩)             = Left "index out of scope"
  scopeCheckNatInGo target cur ((Erased x ∷ s) ⟨ refl ⟩) =
    if cur == target
      then Right (⟨ x ⟩ (Zero ⟨ IsZero refl ⟩))
      else either Left (λ where (⟨ y ⟩ (k ⟨ p ⟩)) → Right (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)))
             (scopeCheckNatInGo target (cur + 1) (s ⟨ refl ⟩))
  {-# COMPILE AGDA2HS scopeCheckNatInGo #-}

  scopeCheckNatIn : Nat → Singleton α → Either String (NameIn α)
  scopeCheckNatIn target r = scopeCheckNatInGo target 0 r
  {-# COMPILE AGDA2HS scopeCheckNatIn #-}

  -- Runtime bounds-checked conversion from Nat to NameInR rβ
  scopeCheckNatInRGo : {@0 rγ : RScope Name} → Nat → Nat → Singleton rγ → Either String (NameInR rγ)
  scopeCheckNatInRGo _      _   ([] ⟨ refl ⟩)             = Left "reverse-scope index out of bounds"
  scopeCheckNatInRGo target cur ((Erased x ∷ s) ⟨ refl ⟩) =
    if cur == target
      then Right (⟨ x ⟩ (Zero ⟨ IsZeroR refl ⟩))
      else either Left (λ where (⟨ y ⟩ (k ⟨ p ⟩)) → Right (⟨ y ⟩ (Suc k ⟨ IsSucR p ⟩)))
             (scopeCheckNatInRGo target (cur + 1) (s ⟨ refl ⟩))
  {-# COMPILE AGDA2HS scopeCheckNatInRGo #-}

  scopeCheckNatInR : Nat → Singleton rβ → Either String (NameInR rβ)
  scopeCheckNatInR target r = scopeCheckNatInRGo target 0 r
  {-# COMPILE AGDA2HS scopeCheckNatInR #-}

  -- Runtime Singleton for AllNameCon d = rScopeToRScopeNameInR (dataConstructors d)
  singRScopeNameInR : {@0 rα : RScope Name} → (r : Singleton rα) → Singleton (rScopeToRScopeNameInR rα)
  singRScopeNameInR (s ⟨ refl ⟩) = rScopeToRScopeNameInR s ⟨ refl ⟩
  {-# COMPILE AGDA2HS singRScopeNameInR #-}

data RList (t : Set) : @0 RScope t → Set where
  RLNil  : RList t mempty
  RLCons : (x : t) → {@0 xs : RScope t} → RList t xs → RList t (x ◂ xs)
{-# COMPILE AGDA2HS RList #-}

opaque
  unfolding RScope mapRScope

  mapRList : {s t : Set} {@0 xs : RScope s} (f : s → t)
           → RList s xs → RList t (mapRScope f xs)
  mapRList f RLNil         = RLNil
  mapRList f (RLCons x xs) = RLCons (f x) (mapRList f xs)
  {-# COMPILE AGDA2HS mapRList #-}

opaque
  unfolding RScope rScopeToRScopeNameInR

  rScopeRun : {@0 rα : RScope Name} → Singleton rα → RList (NameInR rα) (rScopeToRScopeNameInR rα)
  rScopeRun ([] ⟨ refl ⟩)             = RLNil
  rScopeRun ((Erased x ∷ s) ⟨ refl ⟩) =
    RLCons (⟨ x ⟩ inRHere)
      (mapRList (λ where (⟨ _ ⟩ p) → ⟨ _ ⟩ (inRThere p)) (rScopeRun (s ⟨ refl ⟩)))
  {-# COMPILE AGDA2HS rScopeRun #-}

---------------------------------------------------------------------------------------------------
                       {- Building Globals from RawSignature -}
---------------------------------------------------------------------------------------------------

buildGlobals : RawSignature → Globals
buildGlobals rs = record
  { defScope         = listToScope rawDefName (rawDefs rs)
  ; dataScope        = listToScope rawDataName (rawDatas rs)
  ; dataParScope     = λ d → listToRScope (const "p") (rawDataPars (lookupList (rawDatas rs) d))
  ; dataIxScope      = λ d → listToRScope (const "i") (rawDataIxs (lookupList (rawDatas rs) d))
  ; dataConstructors = λ d → listToRScope rawConName (rawDataCons (lookupList (rawDatas rs) d))
  ; dataFieldScope   = λ {d} c →
      listToRScope (const "f") (rawConFields (lookupListR (rawDataCons (lookupList (rawDatas rs) d)) c))
  ; recScope         = listToScope rawRecName (rawRecs rs)
  ; recParScope      = λ r → listToRScope (const "p") (rawRecPars (lookupList (rawRecs rs) r))
  ; recFieldScope    = λ r → listToRScope (const "f") (rawRecFields (lookupList (rawRecs rs) r))
  ; recCon           = λ r → rawRecName (lookupList (rawRecs rs) r)
  }
{-# COMPILE AGDA2HS buildGlobals #-}

---------------------------------------------------------------------------------------------------
                 {- Verified Scope-Checking of Raw AST into Well-Scoped AST -}
---------------------------------------------------------------------------------------------------

module ScopedTypes (@0 rs : RawSignature) where
  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  -- Monomorphic, provably total, agda2hs-friendly indexed tables!
  data DefTab : (@0 α : Scope Name) → Set where
    DefTabNil  : DefTab mempty
    DefTabCons : {@0 α : Scope Name} {@0 x : Name}
               → (Type mempty × SigDefinition) → DefTab α → DefTab (α ▸ x)

  data DataTab : (@0 α : Scope Name) (@0 f : NameIn α → NameData) → Set where
    DTNil  : {@0 f : NameIn mempty → NameData} → DataTab mempty f
    DTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameData}
           → Datatype (f (⟨ x ⟩ inHere))
           → DataTab α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
           → DataTab (α ▸ x) f

  data RecTab : (@0 α : Scope Name) (@0 f : NameIn α → NameRec) → Set where
    RTNil  : {@0 f : NameIn mempty → NameRec} → RecTab mempty f
    RTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameRec}
           → Record (f (⟨ x ⟩ inHere))
           → RecTab α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
           → RecTab (α ▸ x) f

  data ConTab (@0 d : NameData) : (@0 rα : RScope Name) (@0 f : NameInR rα → NameDataCon d) → Set where
    CTNil  : {@0 f : NameInR mempty → NameDataCon d} → ConTab d mempty f
    CTCons : {@0 rα : RScope Name} {@0 x : Name} {@0 f : NameInR (x ◂ rα) → NameDataCon d}
           → DataConstructor {d = d} (f (⟨ x ⟩ inRHere))
           → ConTab d rα (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
           → ConTab d (x ◂ rα) f

  data AllConTab : (@0 α : Scope Name) (@0 f : NameIn α → NameData) → Set where
    ACTNil  : {@0 f : NameIn mempty → NameData} → AllConTab mempty f
    ACTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameData}
            → ConTab (f (⟨ x ⟩ inHere)) (G.dataConstructors (f (⟨ x ⟩ inHere))) id
            → AllConTab α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            → AllConTab (α ▸ x) f

  data WfDataTab (@0 sig : Signature) : (@0 α : Scope Name) (@0 f : NameIn α → NameData) → Set where
    WDTNil  : {@0 f : NameIn mempty → NameData} → WfDataTab sig mempty f
    WDTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameData}
            → WfDatatype {{sig = sig}} (f (⟨ x ⟩ inHere))
            → WfDataTab sig α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            → WfDataTab sig (α ▸ x) f

  data WfConTab (@0 sig : Signature) (@0 pr : PosRanks) (@0 d : NameData) : (@0 rα : RScope Name) (@0 f : NameInR rα → NameDataCon d) → Set where
    WCTNil  : {@0 f : NameInR mempty → NameDataCon d} → WfConTab sig pr d mempty f
    WCTCons : {@0 rα : RScope Name} {@0 x : Name} {@0 f : NameInR (x ◂ rα) → NameDataCon d}
            → WfDataConstructor {{sig = sig}} pr {d = d} (f (⟨ x ⟩ inRHere))
            → WfConTab sig pr d rα (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
            → WfConTab sig pr d (x ◂ rα) f

  data WfAllConTab (@0 sig : Signature) (@0 pr : PosRanks) : (@0 α : Scope Name) (@0 f : NameIn α → NameData) → Set where
    WACTNil  : {@0 f : NameIn mempty → NameData} → WfAllConTab sig pr mempty f
    WACTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameData}
             → WfConTab sig pr (f (⟨ x ⟩ inHere)) (G.dataConstructors (f (⟨ x ⟩ inHere))) id
             → WfAllConTab sig pr α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
             → WfAllConTab sig pr (α ▸ x) f

  data WfRecTab (@0 sig : Signature) (@0 pr : PosRanks) : (@0 α : Scope Name) (@0 f : NameIn α → NameRec) → Set where
    WRTNil  : {@0 f : NameIn mempty → NameRec} → WfRecTab sig pr mempty f
    WRTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameRec}
            → WfRecord {{sig = sig}} pr (f (⟨ x ⟩ inHere))
            → WfRecTab sig pr α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            → WfRecTab sig pr (α ▸ x) f

  data WfDefTab (@0 sig : Signature) : (@0 α : Scope Name) (@0 f : NameIn α → NameIn defScope) → Set where
    WDFTNil  : {@0 f : NameIn mempty → NameIn defScope} → WfDefTab sig mempty f
    WDFTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameIn defScope}
             → WfDef {{sig = sig}} (f (⟨ x ⟩ inHere))
             → WfDefTab sig α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
             → WfDefTab sig (α ▸ x) f

  data WfTermTab (@0 sig : Signature) (@0 g : List (CallEdge {{sig = sig}})) : (@0 α : Scope Name) (@0 f : NameIn α → NameIn defScope) → Set where
    WTTNil  : {@0 f : NameIn mempty → NameIn defScope} → WfTermTab sig g mempty f
    WTTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameIn defScope}
            → DefCallsCovered {{sig = sig}} g (f (⟨ x ⟩ inHere))
            → WfTermTab sig g α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            → WfTermTab sig g (α ▸ x) f

  data WfTermination (@0 sig : Signature) : Set where
    MkWfTermination :
        (g : List (CallEdge {{sig = sig}}))
      → WfTermTab sig g defScope id
      → @0 isClosedGraph {{sig = sig}} g ≡ True
      → @0 isTerminatingGraph {{sig = sig}} g ≡ True
      → WfTermination sig

  data WfDefRankTab (@0 sig : Signature) (@0 pr : PosRanks) : (@0 α : Scope Name) (@0 f : NameIn α → NameIn defScope) → Set where
    WDRTNil  : {@0 f : NameIn mempty → NameIn defScope} → WfDefRankTab sig pr mempty f
    WDRTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameIn defScope}
             → WfDefRank {{sig = sig}} pr (f (⟨ x ⟩ inHere))
             → WfDefRankTab sig pr α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
             → WfDefRankTab sig pr (α ▸ x) f

  data WfFullSignature (@0 sig : Signature) : Set where
    MkWfFullSignature :
        (pr : PosRanks)
      → WfDataTab     sig dataScope id
      → WfDefRankTab  sig pr defScope  id
      → WfAllConTab   sig pr dataScope id
      → WfRecTab      sig pr recScope  id
      → WfDefTab      sig defScope  id
      → WfTermination sig
      → WfFullSignature sig

  data ErasedDefTab (@0 sig : Signature) : (@0 α : Scope Name) (@0 f : NameIn α → NameIn defScope) → Set where
    EDTNil  : {@0 f : NameIn mempty → NameIn defScope} → ErasedDefTab sig mempty f
    EDTCons : {@0 α : Scope Name} {@0 x : Name} {@0 f : NameIn (α ▸ x) → NameIn defScope}
            → (me : Maybe (ETerm mempty))
            → DefErased {{sig = sig}} (f (⟨ x ⟩ inHere)) me
            → ErasedDefTab sig α (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
            → ErasedDefTab sig (α ▸ x) f

  {-# COMPILE AGDA2HS DefTab          #-}
  {-# COMPILE AGDA2HS DataTab         #-}
  {-# COMPILE AGDA2HS RecTab          #-}
  {-# COMPILE AGDA2HS ConTab          #-}
  {-# COMPILE AGDA2HS AllConTab       #-}
  {-# COMPILE AGDA2HS WfDataTab       #-}
  {-# COMPILE AGDA2HS WfConTab        #-}
  {-# COMPILE AGDA2HS WfAllConTab     #-}
  {-# COMPILE AGDA2HS WfRecTab        #-}
  {-# COMPILE AGDA2HS WfDefTab        #-}
  {-# COMPILE AGDA2HS WfDefRankTab    #-}
  {-# COMPILE AGDA2HS WfTermTab       #-}
  {-# COMPILE AGDA2HS WfTermination   #-}
  {-# COMPILE AGDA2HS WfFullSignature #-}
  {-# COMPILE AGDA2HS ErasedDefTab    #-}

module Scoped (rs : RawSignature) where
  open ScopedTypes rs public
  private
    instance
      @0 ig : Globals
      ig = buildGlobals rs
    open module @0 G = Globals ig

  -- Runtime singletons for global scopes derived from `rs`
  singDefScope : Singleton defScope
  singDefScope = singListScope rawDefName (rawDefs rs)

  singDataScope : Singleton dataScope
  singDataScope = singListScope rawDataName (rawDatas rs)

  singRecScope : Singleton recScope
  singRecScope = singListScope rawRecName (rawRecs rs)

  singDataParScope : (d : NameData) → Singleton (dataParScope d)
  singDataParScope d = singListRScope (const "p") (rawDataPars (lookupList (rawDatas rs) d))

  singDataIxScope : (d : NameData) → Singleton (dataIxScope d)
  singDataIxScope d = singListRScope (const "i") (rawDataIxs (lookupList (rawDatas rs) d))

  singDataCons : (d : NameData) → Singleton (G.dataConstructors d)
  singDataCons d = singListRScope rawConName (rawDataCons (lookupList (rawDatas rs) d))

  singDataFieldScope : {d : NameData} (c : NameDataCon d) → Singleton (dataFieldScope c)
  singDataFieldScope {d} c =
    singListRScope (const "f") (rawConFields (lookupListR (rawDataCons (lookupList (rawDatas rs) d)) c))

  singRecParScope : (r : NameRec) → Singleton (recParScope r)
  singRecParScope r = singListRScope (const "p") (rawRecPars (lookupList (rawRecs rs) r))

  singRecFieldScope : (r : NameRec) → Singleton (recFieldScope r)
  singRecFieldScope r = singListRScope (const "f") (rawRecFields (lookupList (rawRecs rs) r))

  {-# COMPILE AGDA2HS singDefScope       #-}
  {-# COMPILE AGDA2HS singDataScope      #-}
  {-# COMPILE AGDA2HS singRecScope       #-}
  {-# COMPILE AGDA2HS singDataParScope   #-}
  {-# COMPILE AGDA2HS singDataIxScope    #-}
  {-# COMPILE AGDA2HS singDataCons       #-}
  {-# COMPILE AGDA2HS singDataFieldScope #-}
  {-# COMPILE AGDA2HS singRecParScope    #-}
  {-# COMPILE AGDA2HS singRecFieldScope  #-}

  opaque
    unfolding RScope G.AllNameCon

    allConRun : (d : NameData) → RList (NameDataCon d) (AllNameCon d)
    allConRun d = rScopeRun (singDataCons d)
    {-# COMPILE AGDA2HS allConRun #-}

    scopeCheckSort  : Singleton α → RawSort → Either String (Sort α)
    scopeCheckTerm  : Singleton α → RawTerm → Either String (Term α)
    scopeCheckType  : Singleton α → RawType → Either String (Type α)
    scopeCheckTermS : Singleton α → Singleton rβ → List RawTerm → Either String (TermS α rβ)
    scopeCheckBranches : Singleton α → (d : NameData) → {@0 cs : RScope (NameDataCon d)}
                       → RList (NameDataCon d) cs → List RawBranch → Either String (Branches α d cs)

    scopeCheckSort rα (RSTyp l)     = STyp <$> scopeCheckTerm rα l
    scopeCheckSort rα (RSProp l)    = SProp <$> scopeCheckTerm rα l
    scopeCheckSort rα (RSSSet l)    = SSSet <$> scopeCheckTerm rα l
    scopeCheckSort _  (RSInf n)     = Right (SInf n)
    scopeCheckSort _  (RSPropInf n) = Right (SPropInf n)
    scopeCheckSort _  (RSSSetInf n) = Right (SSSetInf n)

    scopeCheckType rα (REl s t) = El <$> scopeCheckSort rα s <*> scopeCheckTerm rα t

    scopeCheckTermS rα ([] ⟨ refl ⟩) [] = Right TSNil
    scopeCheckTermS rα ([] ⟨ refl ⟩) (_ ∷ _) = Left "too many arguments in TermS"
    scopeCheckTermS rα ((Erased _ ∷ _) ⟨ refl ⟩) [] = Left "too few arguments in TermS"
    scopeCheckTermS rα ((Erased x ∷ s) ⟨ refl ⟩) (t ∷ ts) =
      TSCons {x = x} <$> scopeCheckTerm rα t <*> scopeCheckTermS rα (s ⟨ refl ⟩) ts

    -- Verifies EVERY constructor of `d` is covered in exact `AllNameCon d` order
    -- AND checks each branch's raw constructor index matches the expected `c` at runtime!
    scopeCheckBranches rα d RLNil [] = Right BsNil
    scopeCheckBranches rα d RLNil (_ ∷ _) = Left "extra branch in case expression"
    scopeCheckBranches rα d (RLCons _ _) [] = Left "missing constructor branch in case expression"
    scopeCheckBranches rα d (RLCons c cs) (RBBranch conNat body ∷ bs) = do
      c' ← scopeCheckNatInR conNat (singDataCons d)
      ifEqualNamesInR c c'
        (λ where {{refl}} → do
          let rFields = singDataFieldScope c
          body' ← scopeCheckTerm (singExtScope rα rFields) body
          rest' ← scopeCheckBranches rα d cs bs
          return (BsCons (BBranch (sing c) rFields body') rest'))
        (Left "case branch constructor does not match expected constructor order")
    scopeCheckBranches rα d (RLCons c cs) (RBAbsurd conNat ∷ bs) = do
      c' ← scopeCheckNatInR conNat (singDataCons d)
      ifEqualNamesInR c c'
        (λ where {{refl}} → do
          let rFields = singDataFieldScope c
          rest' ← scopeCheckBranches rα d cs bs
          return (BsCons (BAbsurd (sing c) rFields) rest'))
        (Left "absurd case branch constructor does not match expected constructor order")

    scopeCheckTerm rα (RVar n) = TVar <$> scopeCheckNatIn n rα
    scopeCheckTerm rα (RDef n) = TDef <$> scopeCheckNatIn n singDefScope
    scopeCheckTerm rα (RData dNat ps is) = do
      d ← scopeCheckNatIn dNat singDataScope
      ps' ← scopeCheckTermS rα (singDataParScope d) ps
      is' ← scopeCheckTermS rα (singDataIxScope d) is
      return (TData d ps' is')
    scopeCheckTerm rα (RRec rNat ps) = do
      rn ← scopeCheckNatIn rNat singRecScope
      ps' ← scopeCheckTermS rα (singRecParScope rn) ps
      return (TRec rn ps')
    scopeCheckTerm rα (RDataCon dNat cNat us) = do
      d ← scopeCheckNatIn dNat singDataScope
      c ← scopeCheckNatInR cNat (singDataCons d)
      us' ← scopeCheckTermS rα (singDataFieldScope c) us
      return (TDataCon {d = d} c us')
    scopeCheckTerm rα (RRecCon rNat us) = do
      rn ← scopeCheckNatIn rNat singRecScope
      us' ← scopeCheckTermS rα (singRecFieldScope rn) us
      return (TRecCon rn us')
    scopeCheckTerm rα (RLam body) =
      TLam "x" <$> scopeCheckTerm (singBind rα) body
    scopeCheckTerm rα (RApp u v) =
      TApp <$> scopeCheckTerm rα u <*> scopeCheckTerm rα v
    scopeCheckTerm rα (RProj rNat u fNat) = do
      rn ← scopeCheckNatIn rNat singRecScope
      f  ← scopeCheckNatInR fNat (singRecFieldScope rn)
      u' ← scopeCheckTerm rα u
      return (TProj {rn = rn} u' f)
    scopeCheckTerm rα (RCase dNat scrut bs m) = do
      d ← scopeCheckNatIn dNat singDataScope
      let rIxs = singDataIxScope d
          rCs  = allConRun d
      scrut' ← scopeCheckTerm rα scrut
      bs'    ← scopeCheckBranches rα d rCs bs
      m'     ← scopeCheckType (singBind (singExtScope rα rIxs)) m
      return (TCase {x = "x"} d rIxs scrut' bs' m')
    scopeCheckTerm rα (RPi q a b) =
      TPi q "x" <$> scopeCheckType rα a <*> scopeCheckType (singBind rα) b
    scopeCheckTerm rα (RSort s) =
      TSort <$> scopeCheckSort rα s
    scopeCheckTerm _ RLevel = Right TLevel
    scopeCheckTerm _ RLZero = Right TLZero
    scopeCheckTerm rα (RLSuc l) = TLSuc <$> scopeCheckTerm rα l
    scopeCheckTerm rα (RLMax l1 l2) = TLMax <$> scopeCheckTerm rα l1 <*> scopeCheckTerm rα l2
    scopeCheckTerm _ (RPrimTy pt) = Right (TPrimTy pt)
    scopeCheckTerm _ (RLit lit) = Right (TLit lit)
    scopeCheckTerm rα (RLet u v) =
      TLet "x" <$> scopeCheckTerm rα u <*> scopeCheckTerm (singBind rα) v
    scopeCheckTerm rα (RAnn u ty) =
      TAnn <$> scopeCheckTerm rα u <*> scopeCheckType rα ty

    {-# COMPILE AGDA2HS scopeCheckSort     #-}
    {-# COMPILE AGDA2HS scopeCheckTerm     #-}
    {-# COMPILE AGDA2HS scopeCheckType     #-}
    {-# COMPILE AGDA2HS scopeCheckTermS    #-}
    {-# COMPILE AGDA2HS scopeCheckBranches #-}

  opaque
    unfolding RScope

    scopeCheckTel : Singleton α → Singleton rβ → List (Qty × RawType) → Either String (Telescope α rβ)
    scopeCheckTel rα ([] ⟨ refl ⟩) [] = Right EmptyTel
    scopeCheckTel rα ([] ⟨ refl ⟩) (_ ∷ _) = Left "too many entries in telescope"
    scopeCheckTel rα ((Erased _ ∷ _) ⟨ refl ⟩) [] = Left "too few entries in telescope"
    scopeCheckTel rα ((Erased x ∷ s) ⟨ refl ⟩) ((q , ty) ∷ tys) =
      ExtendTel q x <$> scopeCheckType rα ty <*> scopeCheckTel (singBind rα) (s ⟨ refl ⟩) tys
    {-# COMPILE AGDA2HS scopeCheckTel #-}

  -- Scope-check individual entries of `rs`
  scopeCheckDefBody : RawSigDef → Either String SigDefinition
  scopeCheckDefBody (RFunctionDef body) = FunctionDef <$> scopeCheckTerm (sing mempty) body
  scopeCheckDefBody RAxiomDef           = Right AxiomDef
  {-# COMPILE AGDA2HS scopeCheckDefBody #-}

  scopeCheckDefEntry : (f : NameIn defScope) → Either String (Type mempty × SigDefinition)
  scopeCheckDefEntry f = do
    let entry = lookupList (rawDefs rs) f
    ty   ← scopeCheckType (sing mempty) (rawDefType entry)
    defn ← scopeCheckDefBody (rawDefBody entry)
    return (ty , defn)
  {-# COMPILE AGDA2HS scopeCheckDefEntry #-}

  opaque
    unfolding RScope

    allDataConList : (d : NameData) → List (NameDataCon d)
    allDataConList d = go (singDataCons d)
      where
        go : {@0 rα : RScope Name} → Singleton rα → List (NameInR rα)
        go ([] ⟨ refl ⟩) = []
        go ((Erased x ∷ s) ⟨ refl ⟩) =
          (⟨ x ⟩ inRHere) ∷ map (λ where (⟨ y ⟩ p) → ⟨ y ⟩ (inRThere p)) (go (s ⟨ refl ⟩))
    {-# COMPILE AGDA2HS allDataConList #-}

  scopeCheckDataEntry : (d : NameData) → Either String (Datatype d)
  scopeCheckDataEntry d = do
    let entry = lookupList (rawDatas rs) d
        rPars = singDataParScope d
        rIxs  = singDataIxScope d
        αPars = singExtScope (sing mempty) rPars
    dSort  ← scopeCheckSort αPars (rawDataSort entry)
    parTel ← scopeCheckTel (sing mempty) rPars (rawDataPars entry)
    ixTel  ← scopeCheckTel αPars rIxs (rawDataIxs entry)
    return record
      { dataSort         = dSort
      ; dataParTel       = parTel
      ; dataIxTel        = ixTel
      ; dataConstructors = allDataConList d
      }
  {-# COMPILE AGDA2HS scopeCheckDataEntry #-}

  scopeCheckConEntry : (d : NameData) (c : NameDataCon d) → Either String (DataConstructor {d = d} c)
  scopeCheckConEntry d c = do
    let dEntry = lookupList (rawDatas rs) d
        cEntry = lookupListR (rawDataCons dEntry) c
        rPars   = singDataParScope d
        rFields = singDataFieldScope c
        rIxs    = singDataIxScope d
        αPars   = singExtScope (sing mempty) rPars
    indTel ← scopeCheckTel αPars rFields (rawConFields cEntry)
    ixs    ← scopeCheckTermS (singExtScope αPars rFields) rIxs (rawConIx cEntry)
    return record
      { conIndTel = indTel
      ; conIx     = ixs
      }
  {-# COMPILE AGDA2HS scopeCheckConEntry #-}

  scopeCheckRecEntry : (rn : NameRec) → Either String (Record rn)
  scopeCheckRecEntry rn = do
    let entry   = lookupList (rawRecs rs) rn
        rPars   = singRecParScope rn
        rFields = singRecFieldScope rn
        αPars   = singExtScope (sing mempty) rPars
    rSort    ← scopeCheckSort αPars (rawRecSort entry)
    parTel   ← scopeCheckTel (sing mempty) rPars (rawRecPars entry)
    fieldTel ← scopeCheckTel αPars rFields (rawRecFields entry)
    return record
      { recSort        = rSort
      ; recEta         = rawRecEta entry
      ; recCoinductive = rawRecCoinductive entry
      ; recParTel      = parTel
      ; recConArgTel   = fieldTel
      }
  {-# COMPILE AGDA2HS scopeCheckRecEntry #-}

  opaque
    unfolding ScopeThings

    lookupDefTab : {@0 α : Scope Name} → DefTab α → NameIn α → Type mempty × SigDefinition
    lookupDefTab DefTabNil          x                              = nameInEmptyCase x
    lookupDefTab (DefTabCons v _)   (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = v
    lookupDefTab (DefTabCons _ vs)  (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupDefTab vs (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupDefTab #-}

    lookupDataTab : {@0 α : Scope Name} {@0 f : NameIn α → NameData}
                  → DataTab α f → (x : NameIn α) → Datatype (f x)
    lookupDataTab DTNil         x                              = nameInEmptyCase x
    lookupDataTab (DTCons v _)  (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = v
    lookupDataTab (DTCons _ vs) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupDataTab vs (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupDataTab #-}

    lookupRecTab : {@0 α : Scope Name} {@0 f : NameIn α → NameRec}
                 → RecTab α f → (x : NameIn α) → Record (f x)
    lookupRecTab RTNil         x                              = nameInEmptyCase x
    lookupRecTab (RTCons v _)  (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = v
    lookupRecTab (RTCons _ vs) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupRecTab vs (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupRecTab #-}

    lookupConTab : {@0 d : NameData} {@0 rα : RScope Name} {@0 f : NameInR rα → NameDataCon d}
                 → ConTab d rα f → (c : NameInR rα) → DataConstructor {d = d} (f c)
    lookupConTab CTNil         c                               = nameInRemptyCase c
    lookupConTab (CTCons v _)  (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = v
    lookupConTab (CTCons _ vs) (⟨ _ ⟩ (Suc n ⟨ IsSucR p ⟩))    = lookupConTab vs (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupConTab #-}

    lookupAllConTab : {@0 α : Scope Name} {@0 f : NameIn α → NameData}
                    → AllConTab α f → (d : NameIn α)
                    → ConTab (f d) (G.dataConstructors (f d)) id
    lookupAllConTab ACTNil         d                              = nameInEmptyCase d
    lookupAllConTab (ACTCons v _)  (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = v
    lookupAllConTab (ACTCons _ vs) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupAllConTab vs (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupAllConTab #-}

    buildDefTab : {@0 α : Scope Name} → Singleton α
                → (NameIn α → Either String (Type mempty × SigDefinition))
                → Either String (DefTab α)
    buildDefTab ([] ⟨ refl ⟩) _ = Right DefTabNil
    buildDefTab ((Erased x ∷ s) ⟨ refl ⟩) fn =
      DefTabCons <$> fn (⟨ x ⟩ inHere)
                 <*> buildDefTab (s ⟨ refl ⟩) (λ where (⟨ y ⟩ p) → fn (⟨ y ⟩ inThere p))
    {-# COMPILE AGDA2HS buildDefTab #-}

    buildDataTab : {@0 α : Scope Name} → Singleton α
                 → (f : NameIn α → NameData)
                 → ((d : NameData) → Either String (Datatype d))
                 → Either String (DataTab α f)
    buildDataTab ([] ⟨ refl ⟩) _ _ = Right DTNil
    buildDataTab ((Erased x ∷ s) ⟨ refl ⟩) f fn =
      DTCons <$> fn (f (⟨ x ⟩ inHere))
             <*> buildDataTab (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) fn
    {-# COMPILE AGDA2HS buildDataTab #-}

    buildRecTab : {@0 α : Scope Name} → Singleton α
                → (f : NameIn α → NameRec)
                → ((r : NameRec) → Either String (Record r))
                → Either String (RecTab α f)
    buildRecTab ([] ⟨ refl ⟩) _ _ = Right RTNil
    buildRecTab ((Erased x ∷ s) ⟨ refl ⟩) f fn =
      RTCons <$> fn (f (⟨ x ⟩ inHere))
             <*> buildRecTab (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) fn
    {-# COMPILE AGDA2HS buildRecTab #-}

    buildConTab : (d : NameData) {@0 rα : RScope Name} → Singleton rα
                → (f : NameInR rα → NameDataCon d)
                → ((c : NameDataCon d) → Either String (DataConstructor {d = d} c))
                → Either String (ConTab d rα f)
    buildConTab d ([] ⟨ refl ⟩) _ _ = Right CTNil
    buildConTab d ((Erased x ∷ s) ⟨ refl ⟩) f fn =
      CTCons <$> fn (f (⟨ x ⟩ inRHere))
             <*> buildConTab d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) fn
    {-# COMPILE AGDA2HS buildConTab #-}

    buildAllConTab : {@0 α : Scope Name} → Singleton α
                   → (f : NameIn α → NameData)
                   → Either String (AllConTab α f)
    buildAllConTab ([] ⟨ refl ⟩) _ = Right ACTNil
    buildAllConTab ((Erased x ∷ s) ⟨ refl ⟩) f =
      let d = f (⟨ x ⟩ inHere)
      in  ACTCons <$> buildConTab d (singDataCons d) id (scopeCheckConEntry d)
                  <*> buildAllConTab (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS buildAllConTab #-}

  -- Total, verified scope-checking of an entire RawSignature into a total Signature!
  scopeCheckSignature : Either String Signature
  scopeCheckSignature = do
    defTab  ← buildDefTab singDefScope scopeCheckDefEntry
    dataTab ← buildDataTab singDataScope id scopeCheckDataEntry
    conTabs ← buildAllConTab singDataScope id
    recTab  ← buildRecTab singRecScope id scopeCheckRecEntry
    return record
      { sigData   = lookupDataTab dataTab
      ; sigDefs   = lookupDefTab defTab
      ; sigDefQty = λ f → rawDefQty (lookupList (rawDefs rs) f)
      ; sigCons   = λ d c → lookupConTab (lookupAllConTab conTabs d) c
      ; sigRecs   = lookupRecTab recTab
      }
  {-# COMPILE AGDA2HS scopeCheckSignature #-}

  opaque
    unfolding ScopeThings

    checkAllDatas : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                  → (f : NameIn α → NameData) → Either String (WfDataTab sig α f)
    checkAllDatas _ _ ([] ⟨ refl ⟩) _ = Right WDTNil
    checkAllDatas sig fl ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WDTCons <$> runTCM {{sig = sig}} (checkWfDatatype {{sig = sig}} (f (⟨ x ⟩ inHere))) env
                  <*> checkAllDatas sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllDatas #-}

    scopeZeros : {@0 α : Scope Name} → Singleton α → List Nat
    scopeZeros ([] ⟨ refl ⟩) = []
    scopeZeros ((Erased _ ∷ s) ⟨ refl ⟩) = 0 ∷ scopeZeros (s ⟨ refl ⟩)
    {-# COMPILE AGDA2HS scopeZeros #-}

    collectAllDefPosEdges : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                          → (f : NameIn α → NameIn defScope) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectAllDefPosEdges _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllDefPosEdges sig fl ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectDefPosEdges {{sig = sig}} (f (⟨ x ⟩ inHere)) acc) env
      collectAllDefPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllDefPosEdges #-}

    collectDataSynPosEdges : (sig : Signature) (fl : Fuel) (d : NameData) {@0 rα : RScope Name} → Singleton rα
                           → (f : NameInR rα → NameDataCon d) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectDataSynPosEdges _ _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectDataSynPosEdges sig fl d ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectDataConSynPosEdges {{sig = sig}} d (f (⟨ x ⟩ inRHere)) acc) env
      collectDataSynPosEdges sig fl d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectDataSynPosEdges #-}

    collectAllDataSynPosEdges : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                              → (f : NameIn α → NameData) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectAllDataSynPosEdges _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllDataSynPosEdges sig fl ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let d = f (⟨ x ⟩ inHere)
      acc1 ← collectDataSynPosEdges sig fl d (singDataCons d) id acc
      collectAllDataSynPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllDataSynPosEdges #-}

    collectAllRecSynPosEdges : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                             → (f : NameIn α → NameRec) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectAllRecSynPosEdges _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllRecSynPosEdges sig fl ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectRecSynPosEdges {{sig = sig}} (f (⟨ x ⟩ inHere)) acc) env
      collectAllRecSynPosEdges sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllRecSynPosEdges #-}

    collectDataPosEdges : (sig : Signature) (fl : Fuel) (penv : PosDepEnv {{sig = sig}}) (d : NameData) {@0 rα : RScope Name} → Singleton rα
                        → (f : NameInR rα → NameDataCon d) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectDataPosEdges _ _ _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectDataPosEdges sig fl penv d ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectDataConPosEdges {{sig = sig}} penv d (f (⟨ x ⟩ inRHere)) acc) env
      collectDataPosEdges sig fl penv d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectDataPosEdges #-}

    collectAllDataPosEdges : (sig : Signature) (fl : Fuel) (penv : PosDepEnv {{sig = sig}}) {@0 α : Scope Name} → Singleton α
                           → (f : NameIn α → NameData) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectAllDataPosEdges _ _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllDataPosEdges sig fl penv ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let d = f (⟨ x ⟩ inHere)
      acc1 ← collectDataPosEdges sig fl penv d (singDataCons d) id acc
      collectAllDataPosEdges sig fl penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllDataPosEdges #-}

    collectAllRecPosEdges : (sig : Signature) (fl : Fuel) (penv : PosDepEnv {{sig = sig}}) {@0 α : Scope Name} → Singleton α
                          → (f : NameIn α → NameRec) → List (PosEdge {{sig = sig}}) → Either String (List (PosEdge {{sig = sig}}))
    collectAllRecPosEdges _ _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllRecPosEdges sig fl penv ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectRecPosEdges {{sig = sig}} penv (f (⟨ x ⟩ inHere)) acc) env
      collectAllRecPosEdges sig fl penv (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllRecPosEdges #-}

    checkAllDefRanks : (sig : Signature) (fl : Fuel) (pr : PosRanks) {@0 α : Scope Name} → Singleton α
                     → (f : NameIn α → NameIn defScope) → Either String (WfDefRankTab sig pr α f)
    checkAllDefRanks _ _ _ ([] ⟨ refl ⟩) _ = Right WDRTNil
    checkAllDefRanks sig fl pr ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WDRTCons <$> runTCM {{sig = sig}} (checkWfDefRank {{sig = sig}} pr (f (⟨ x ⟩ inHere))) env
                   <*> checkAllDefRanks sig fl pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllDefRanks #-}

    checkDataCons : (sig : Signature) (fl : Fuel) (pr : PosRanks) (d : NameData) {@0 rα : RScope Name} → Singleton rα
                  → (f : NameInR rα → NameDataCon d) → Either String (WfConTab sig pr d rα f)
    checkDataCons _ _ _ _ ([] ⟨ refl ⟩) _ = Right WCTNil
    checkDataCons sig fl pr d ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WCTCons <$> runTCM {{sig = sig}} (checkWfDataConstructor {{sig = sig}} pr d (f (⟨ x ⟩ inRHere))) env
                  <*> checkDataCons sig fl pr d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkDataCons #-}

    checkAllCons : (sig : Signature) (fl : Fuel) (pr : PosRanks) {@0 α : Scope Name} → Singleton α
                 → (f : NameIn α → NameData) → Either String (WfAllConTab sig pr α f)
    checkAllCons _ _ _ ([] ⟨ refl ⟩) _ = Right WACTNil
    checkAllCons sig fl pr ((Erased x ∷ s) ⟨ refl ⟩) f =
      let d = f (⟨ x ⟩ inHere)
      in  WACTCons <$> checkDataCons sig fl pr d (singDataCons d) id
                   <*> checkAllCons sig fl pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllCons #-}

    checkAllRecs : (sig : Signature) (fl : Fuel) (pr : PosRanks) {@0 α : Scope Name} → Singleton α
                 → (f : NameIn α → NameRec) → Either String (WfRecTab sig pr α f)
    checkAllRecs _ _ _ ([] ⟨ refl ⟩) _ = Right WRTNil
    checkAllRecs sig fl pr ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WRTCons <$> runTCM {{sig = sig}} (checkWfRecord {{sig = sig}} pr (f (⟨ x ⟩ inHere))) env
                  <*> checkAllRecs sig fl pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllRecs #-}

    checkAllDefs : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                 → (f : NameIn α → NameIn defScope) → Either String (WfDefTab sig α f)
    checkAllDefs _ _ ([] ⟨ refl ⟩) _ = Right WDFTNil
    checkAllDefs sig fl ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WDFTCons <$> runTCM {{sig = sig}} (checkWfDef {{sig = sig}} (f (⟨ x ⟩ inHere))) env
                   <*> checkAllDefs sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllDefs #-}

    collectAllDefCalls : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                       → (f : NameIn α → NameIn defScope) → List (CallEdge {{sig = sig}}) → Either String (List (CallEdge {{sig = sig}}))
    collectAllDefCalls _ _ ([] ⟨ refl ⟩) _ acc = Right acc
    collectAllDefCalls sig fl ((Erased x ∷ s) ⟨ refl ⟩) f acc = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      acc1 ← runTCM {{sig = sig}} (collectDefCalls {{sig = sig}} (f (⟨ x ⟩ inHere)) acc) env
      collectAllDefCalls sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) acc1
    {-# COMPILE AGDA2HS collectAllDefCalls #-}

    checkAllDefCalls : (sig : Signature) (fl : Fuel) (g : List (CallEdge {{sig = sig}})) {@0 α : Scope Name} → Singleton α
                     → (f : NameIn α → NameIn defScope) → Either String (WfTermTab sig g α f)
    checkAllDefCalls _ _ _ ([] ⟨ refl ⟩) _ = Right WTTNil
    checkAllDefCalls sig fl g ((Erased x ∷ s) ⟨ refl ⟩) f =
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      in  WTTCons <$> runTCM {{sig = sig}} (checkDefCalls {{sig = sig}} g (f (⟨ x ⟩ inHere))) env
                  <*> checkAllDefCalls sig fl g (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS checkAllDefCalls #-}

    eraseAllDefs : (sig : Signature) (fl : Fuel) {@0 α : Scope Name} → Singleton α
                 → (f : NameIn α → NameIn defScope) → Either String (ErasedDefTab sig α f)
    eraseAllDefs _ _ ([] ⟨ refl ⟩) _ = Right EDTNil
    eraseAllDefs sig fl ((Erased x ∷ s) ⟨ refl ⟩) f = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      (me , der) ← runTCM {{sig = sig}} (eraseDef {{sig = sig}} (f (⟨ x ⟩ inHere))) env
      rest       ← eraseAllDefs sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
      return (EDTCons me der rest)
    {-# COMPILE AGDA2HS eraseAllDefs #-}

    eraseAllDefsFromWf : (sig : Signature) → Fuel → {@0 α : Scope Name} → Singleton α
                       → (f : NameIn α → NameIn defScope) → WfDefTab sig α f
                       → Either String (ErasedDefTab sig α f)
    eraseAllDefsFromWf _ _ ([] ⟨ refl ⟩) _ WDFTNil = Right EDTNil
    eraseAllDefsFromWf sig fl ((Erased x ∷ s) ⟨ refl ⟩) f (WDFTCons wf restWf) = do
      let env = MkTCEnv {{sig = sig}} (sing sig) fl
      (me , der) ← runTCM {{sig = sig}} (eraseDefFromWf {{sig = sig}} wf) env
      rest       ← eraseAllDefsFromWf sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) restWf
      return (EDTCons me der rest)
    {-# COMPILE AGDA2HS eraseAllDefsFromWf #-}

    lookupErasedTab : {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
                    → ErasedDefTab sig α f → NameIn α → Maybe (ETerm mempty)
    lookupErasedTab EDTNil             x                              = nameInEmptyCase x
    lookupErasedTab (EDTCons me _ _)   (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = me
    lookupErasedTab (EDTCons _ _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩))    = lookupErasedTab rest (⟨ _ ⟩ (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS lookupErasedTab #-}

    erasedTabToOptList : {@0 sig : Signature} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
                       → ErasedDefTab sig α f → List (Maybe (ETerm mempty))
    erasedTabToOptList EDTNil                    = []
    erasedTabToOptList (EDTCons Nothing _ rest)  = Nothing ∷ erasedTabToOptList rest
    erasedTabToOptList (EDTCons (Just e) _ rest) = Just (optETerm e) ∷ erasedTabToOptList rest
    {-# COMPILE AGDA2HS erasedTabToOptList #-}

    computeAllDefMasks : (sig : Signature) → Fuel → {@0 α : Scope Name} → Singleton α
                       → (f : NameIn α → NameIn defScope)
                       → List (Maybe (ETerm mempty)) → List (Maybe Nat) → List (List Bool)
    computeAllDefMasks _   _  ([] ⟨ refl ⟩)             _ _             _        = []
    computeAllDefMasks _   _  ((Erased _ ∷ _) ⟨ refl ⟩) _ []            _        = []
    computeAllDefMasks _   _  ((Erased _ ∷ _) ⟨ refl ⟩) _ (_ ∷ _)       []       = []
    computeAllDefMasks sig fl ((Erased _ ∷ s) ⟨ refl ⟩) f (Nothing ∷ bs) (_ ∷ ms) =
      [] ∷ computeAllDefMasks sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) bs ms
    computeAllDefMasks sig fl ((Erased x ∷ s) ⟨ refl ⟩) f (Just e ∷ bs)  (m ∷ ms) =
      let fn = f (⟨ x ⟩ inHere)
          ty = fst (sigDefs sig fn)
          f' = λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))
      in finalizeMask m (computeRawMask {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} CtxEmpty ty e)
           ∷ computeAllDefMasks sig fl (s ⟨ refl ⟩) f' bs ms
    {-# COMPILE AGDA2HS computeAllDefMasks #-}

    computeDataConMasks : (sig : Signature) → Fuel → (d : NameData) → {@0 rα : RScope Name} → Singleton rα
                        → (f : NameInR rα → NameDataCon d) → List (List Bool)
    computeDataConMasks _ _ _ ([] ⟨ refl ⟩) _ = []
    computeDataConMasks sig fl d ((Erased x ∷ s) ⟨ refl ⟩) f =
      let dt  = sigData sig d
          con = sigCons sig d (f (⟨ x ⟩ inRHere))
          ctx = addContextTel CtxEmpty (dataParTel dt)
      in computeTelFieldMask {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} ctx (conIndTel con)
         ∷ computeDataConMasks sig fl d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
    {-# COMPILE AGDA2HS computeDataConMasks #-}

    computeAllConMasks : (sig : Signature) → Fuel → {@0 α : Scope Name} → Singleton α
                       → (f : NameIn α → NameData) → List (List (List Bool))
    computeAllConMasks _ _ ([] ⟨ refl ⟩) _ = []
    computeAllConMasks sig fl ((Erased x ∷ s) ⟨ refl ⟩) f =
      let d = f (⟨ x ⟩ inHere)
      in computeDataConMasks sig fl d (singDataCons d) id
         ∷ computeAllConMasks sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS computeAllConMasks #-}

    computeAllRecMasks : (sig : Signature) → Fuel → {@0 α : Scope Name} → Singleton α
                       → (f : NameIn α → NameRec) → List (List Bool)
    computeAllRecMasks _ _ ([] ⟨ refl ⟩) _ = []
    computeAllRecMasks sig fl ((Erased x ∷ s) ⟨ refl ⟩) f =
      let rt  = sigRecs sig (f (⟨ x ⟩ inHere))
          ctx = addContextTel CtxEmpty (recParTel rt)
      in computeTelFieldMask {{sig = sig}} (sig ⟨ refl ⟩) {{fl = fl}} ctx (recConArgTel rt)
         ∷ computeAllRecMasks sig fl (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
    {-# COMPILE AGDA2HS computeAllRecMasks #-}

  checkWfTermination : (sig : Signature) (fl : Fuel) → Either String (WfTermination sig)
  checkWfTermination sig fl = do
    let env = MkTCEnv {{sig = sig}} (sing sig) fl
    directEdges ← collectAllDefCalls sig fl singDefScope id []
    closedGraph ← runTCM {{sig = sig}} (closeGraphF {{sig = sig}} {{fl}} directEdges) env
    Erased pClosed ← runTCM {{sig = sig}} (checkClosedGraph {{sig = sig}} closedGraph) env
    Erased pValid  ← runTCM {{sig = sig}} (checkTerminatingGraph {{sig = sig}} closedGraph) env
    wTermDefs      ← checkAllDefCalls sig fl closedGraph singDefScope id
    return (MkWfTermination closedGraph wTermDefs pClosed pValid)
  {-# COMPILE AGDA2HS checkWfTermination #-}

  computePosRanks : (sig : Signature) (fl : Fuel) → Either String PosRanks
  computePosRanks sig fl = do
    let dZeros = scopeZeros singDataScope
        rZeros = scopeZeros singRecScope
        fZeros = scopeZeros singDefScope
        allZeros = dZeros ++ rZeros ++ fZeros
    defDeps ← collectAllDefPosEdges sig fl singDefScope id []
    synDeps1 ← collectAllDataSynPosEdges sig fl singDataScope id defDeps
    synDeps2 ← collectAllRecSynPosEdges  sig fl singRecScope  id synDeps1
    let penv = MkPosDepEnv {{sig = sig}} allZeros synDeps2
    edges1 ← collectAllDataPosEdges sig fl penv singDataScope id defDeps
    edges2 ← collectAllRecPosEdges  sig fl penv singRecScope  id edges1
    let initPR = MkPosRanks dZeros rZeros fZeros
    relaxPosRanks {{sig = sig}} allZeros edges2 initPR
  {-# COMPILE AGDA2HS computePosRanks #-}

  -- Certified erasure entry point: erases every definition in a verified `Signature`
  -- to untyped `λ□` (`ETerm`) together with formal `DefErased` certificates!
  eraseSignature : (sig : Signature) → Fuel → Either String (ErasedDefTab sig defScope id)
  eraseSignature sig fl = eraseAllDefs sig fl singDefScope id
  {-# COMPILE AGDA2HS eraseSignature #-}

  -- Derivation-driven erasure directly from `WfFullSignature sig` (reuses checked `TyTerm`
  -- derivations from `checkRawSignature` instead of re-checking top-level `Prop`/`Type`/`Level`!).
  eraseSignatureFromWf : (sig : Signature) → Fuel → WfFullSignature sig → Either String (ErasedDefTab sig defScope id)
  eraseSignatureFromWf sig fl (MkWfFullSignature _ _ _ _ _ wDefs _) =
    eraseAllDefsFromWf sig fl singDefScope id wDefs
  {-# COMPILE AGDA2HS eraseSignatureFromWf #-}

  -- Evaluate a closed definition `f` in an erased `ErasedDefTab` via the certified `λ□` evaluator!
  evalErasedDef : {@0 sig : Signature} → ErasedDefTab sig defScope id → Fuel → NameIn defScope → Maybe (ETerm mempty)
  evalErasedDef etab fl f = evalEVal {{fl = fl}} (lookupErasedTab etab) (EDef f)
  {-# COMPILE AGDA2HS evalErasedDef #-}

  -- Certified scope-safe `λ□` optimization pass:
  -- Pass 1: `optETerm` (EBox absorption + dead-let + erased-beta reduction)
  -- Pass 2: Type-guided dead-box arity specialization (strips unused `@0`/Level/Type/Prop lambdas & call args!)
  -- Pass 3: Scope-safe constructor & record field arity stripping (strips `@0`/Level/Type/Prop fields & remaps `EProj`!)
  optimizeErasedSignature : (sig : Signature) → Fuel → ErasedDefTab sig defScope id → List (Maybe (ETerm mempty))
  optimizeErasedSignature sig fl etab =
    let bodies1 = erasedTabToOptList etab
        mins    = collectMinAll (initMinArities bodies1) bodies1
        masks   = computeAllDefMasks sig fl singDefScope id bodies1 mins
        bodies2 = rewriteDefsWithMasks masks masks bodies1
        cMasks0 = computeAllConMasks sig fl singDataScope id
        rMasks0 = computeAllRecMasks sig fl singRecScope  id
        (cMasks , rMasks) = collectUsedFieldsAll (cMasks0 , rMasks0) bodies2
    in stripFieldsDefs cMasks rMasks bodies2
  {-# COMPILE AGDA2HS optimizeErasedSignature #-}

  -- Evaluate a closed definition `f` in an optimized `λ□` list via `evalEVal`!
  evalOptErasedDef : List (Maybe (ETerm mempty)) → Fuel → NameIn defScope → Maybe (ETerm mempty)
  evalOptErasedDef optDefs fl f = evalEVal {{fl = fl}} (λ g → lookupOptList optDefs (value (proj₂ g))) (EDef f)
  {-# COMPILE AGDA2HS evalOptErasedDef #-}

  -- Single verified entry point: scope-check AND typecheck + mutual positivity-check + universe-check
  -- + Size-Change Termination check EVERY declaration in a RawSignature!
  checkRawSignature : Fuel → Either String (Σ[ sig ∈ Signature ] WfFullSignature sig)
  checkRawSignature fl = do
    sig ← scopeCheckSignature
    wDatas    ← checkAllDatas    sig fl singDataScope id
    pr        ← computePosRanks  sig fl
    wDefRanks ← checkAllDefRanks sig fl pr singDefScope  id
    wCons     ← checkAllCons     sig fl pr singDataScope id
    wRecs     ← checkAllRecs     sig fl pr singRecScope  id
    wDefs     ← checkAllDefs     sig fl singDefScope  id
    wTerm     ← checkWfTermination sig fl
    return (sig , MkWfFullSignature pr wDatas wDefRanks wCons wRecs wDefs wTerm)
  {-# COMPILE AGDA2HS checkRawSignature #-}

  opaque
    unfolding ScopeThings RScope cut cutSplit mapRScope rScopeToRScopeNameInR
              listToScope listToRScope singListScope singListRScope
              lookupList lookupListR scopeCheckNatInGo scopeCheckNatIn scopeCheckNatInRGo scopeCheckNatInR singRScopeNameInR
              mapRList rScopeRun allConRun
              scopeCheckSort scopeCheckTerm scopeCheckType scopeCheckTermS scopeCheckBranches scopeCheckTel
              allDataConList
              lookupDefTab lookupDataTab lookupRecTab lookupConTab lookupAllConTab
              buildDefTab buildDataTab buildRecTab buildConTab buildAllConTab
              scopeZeros collectAllDefPosEdges collectDataSynPosEdges collectAllDataSynPosEdges collectAllRecSynPosEdges collectDataPosEdges collectAllDataPosEdges collectAllRecPosEdges
              checkAllDatas checkAllDefRanks checkDataCons checkAllCons checkAllRecs checkAllDefs
              collectAllDefCalls checkAllDefCalls eraseAllDefs lookupErasedTab
              erasedTabToOptList computeAllDefMasks computeDataConMasks computeAllConMasks computeAllRecMasks rScopeLenIdx
              extESubstKeep extESubstList extESubstBoxes maskRScope maskSingRScope extESubstMask
              lookupQtyEnv extendQtyEnvR extendQtyEnvList
              lookupSizeEnv extendSizeEnvR rScopeVars
              subToSubst substExtScope extendEnvironment AllNameCon
              caseBsNil caseBsCons caseTermSNil caseTermSCons termSrepeat
              addTel lookupNameRinTel etaProjTermS
              idShrinkSubst shrinkContext shrinkFromCut shrinkFromCutBind
              swapTopSubst swapPosSubst swapPosSubst2 swapPosRen swapPosSing swapPosSing2
              telescopeDrop telescopicEqDrop cutSing cutSingBind
              checkIsCtxVar swapTwoLast swapHighest swapVars swapVarListGo swapVarTerm
              liftBindListNameIn liftListNameIn
    ScopeCheckThings : Set₁
    ScopeCheckThings = Set
