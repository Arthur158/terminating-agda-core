open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax

-- | Untyped Erased Target Language `λ□` (MetaRocq `EAst` / `λ□` analogue for Agda Core).
--   All types, sorts, universe levels, case motives, type annotations, and `Prop` proofs
--   are erased to `EBox` (`□`), while variable scopes remain intrinsically tracked in Agda!
module Agda.Core.Syntax.Erased
    {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α β γ  : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

data ETerm     (@0 α : Scope Name) : Set
data EBranch   (@0 α : Scope Name) {@0 d : NameData} (@0 c : NameDataCon d) : Set
data EBranches (@0 α : Scope Name) (@0 d : NameData) : @0 RScope (NameDataCon d) → Set

data ETerm α where
  EBox    : ETerm α                                               -- □ (erased type / level / Prop proof)
  EVar    : (x : NameIn α) → ETerm α
  EDef    : (f : NameIn defScope) → ETerm α
  ECon    : (d : NameData) → (c : NameDataCon d) → List (ETerm α) → ETerm α
  ERecCon : (rn : NameRec) → List (ETerm α) → ETerm α
  ELam    : (@0 x : Name) → ETerm (α ▸ x) → ETerm α
  EApp    : ETerm α → ETerm α → ETerm α
  EProj   : (rn : NameRec) → ETerm α → Index → ETerm α
  ECase   : (d : NameData) → ETerm α → EBranches α d (AllNameCon d) → ETerm α
  ELit    : Literal → ETerm α
  ELet    : (@0 x : Name) → ETerm α → ETerm (α ▸ x) → ETerm α

data EBranch α c where
  EBBranch : {@0 rF : RScope Name} → Singleton c → Singleton rF
           → ETerm (α ◂▸ rF) → EBranch α c
  EBAbsurd : Singleton c → Singleton (dataFieldScope c) → EBranch α c

data EBranches α d where
  EBsNil  : EBranches α d mempty
  EBsCons : {@0 c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
          → EBranch α c → EBranches α d cs → EBranches α d (c ◂ cs)

{-# COMPILE AGDA2HS ETerm     deriving Show #-}
{-# COMPILE AGDA2HS EBranch   deriving Show #-}
{-# COMPILE AGDA2HS EBranches deriving Show #-}

---------------------------------------------------------------------------------------------------
                            {- Weakening & Substitution for `λ□` -}
---------------------------------------------------------------------------------------------------

weakenETerm     : α ⊆ β → ETerm α → ETerm β
weakenETermList : α ⊆ β → List (ETerm α) → List (ETerm β)
weakenEBranch   : α ⊆ β → EBranch α {d = d} c → EBranch β {d = d} c
weakenEBranches : α ⊆ β → EBranches α d cs → EBranches β d cs

weakenETerm _ EBox             = EBox
weakenETerm p (EVar (⟨ y ⟩ k)) = EVar (⟨ y ⟩ coerce p k)
weakenETerm _ (EDef f)         = EDef f
weakenETerm p (ECon d c us)    = ECon d c (weakenETermList p us)
weakenETerm p (ERecCon rn us)  = ERecCon rn (weakenETermList p us)
weakenETerm p (ELam y b)       = ELam y (weakenETerm (subBindKeep p) b)
weakenETerm p (EApp u v)       = EApp (weakenETerm p u) (weakenETerm p v)
weakenETerm p (EProj rn u f)   = EProj rn (weakenETerm p u) f
weakenETerm p (ECase d u bs)   = ECase d (weakenETerm p u) (weakenEBranches p bs)
weakenETerm _ (ELit lit)       = ELit lit
weakenETerm p (ELet y u v)     = ELet y (weakenETerm p u) (weakenETerm (subBindKeep p) v)

weakenETermList _ []       = []
weakenETermList p (u ∷ us) = weakenETerm p u ∷ weakenETermList p us

weakenEBranch p (EBBranch rc r b) = EBBranch rc r (weakenETerm (subExtScopeKeep r p) b)
weakenEBranch _ (EBAbsurd rc r)   = EBAbsurd rc r

weakenEBranches _ EBsNil         = EBsNil
weakenEBranches p (EBsCons b bs) = EBsCons (weakenEBranch p b) (weakenEBranches p bs)

{-# COMPILE AGDA2HS weakenETerm     #-}
{-# COMPILE AGDA2HS weakenETermList #-}
{-# COMPILE AGDA2HS weakenEBranch   #-}
{-# COMPILE AGDA2HS weakenEBranches #-}

data ESubst : (@0 α β : Scope Name) → Set where
  ESNil  : ESubst mempty β
  ESWk   : α ⊆ β → ESubst α β
  ESCons : {@0 α β : Scope Name} {@0 x : Name}
         → ESubst α β → ETerm β → ESubst (α ▸ x) β
{-# COMPILE AGDA2HS ESubst #-}

lookupESubst : ESubst α β → (@0 x : Name) → x ∈ α → ETerm β
lookupESubst ESNil         _ p = inEmptyCase p
lookupESubst (ESWk q)      x p = EVar (⟨ x ⟩ coerce q p)
lookupESubst (ESCons σ u)  x p = inBindCase p (lookupESubst σ x) (λ _ → u)
{-# COMPILE AGDA2HS lookupESubst #-}

weakenESubst : α ⊆ β → ESubst γ α → ESubst γ β
weakenESubst _ ESNil        = ESNil
weakenESubst p (ESWk q)     = ESWk (subTrans q p)
weakenESubst p (ESCons σ u) = ESCons (weakenESubst p σ) (weakenETerm p u)
{-# COMPILE AGDA2HS weakenESubst #-}

liftBindESubst : ESubst α β → ESubst (α ▸ x) (β ▸ x)
liftBindESubst {x = x} σ = ESCons (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ x ⟩ inHere))
{-# COMPILE AGDA2HS liftBindESubst #-}

opaque
  unfolding ScopeThings RScope

  extESubstKeep : (r : Singleton rβ) → ESubst α β → ESubst (α ◂▸ rβ) (β ◂▸ rβ)
  extESubstKeep (sing rβ) σ =
    caseRScope rβ
      (λ where {{refl}} → σ)
      (λ y ys → λ where
        {{refl}} → extESubstKeep (sing ys) (liftBindESubst {x = y} σ))
  {-# COMPILE AGDA2HS extESubstKeep #-}

  extESubstList : (r : Singleton rβ) → ESubst α β → List (ETerm β) → Maybe (ESubst (α ◂▸ rβ) β)
  extESubstList (sing rβ) σ us =
    caseRScope rβ
      (λ where {{refl}} → case us of λ where
        []      → Just σ
        (_ ∷ _) → Nothing)
      (λ y ys → λ where
        {{refl}} → case us of λ where
          []        → Nothing
          (u ∷ us') → extESubstList (sing ys) (ESCons {x = y} σ u) us')
  {-# COMPILE AGDA2HS extESubstList #-}

  extESubstBoxes : (r : Singleton rβ) → ESubst α β → ESubst (α ◂▸ rβ) β
  extESubstBoxes (sing rβ) σ =
    caseRScope rβ
      (λ where {{refl}} → σ)
      (λ y ys → λ where
        {{refl}} → extESubstBoxes (sing ys) (ESCons {x = y} σ EBox))
  {-# COMPILE AGDA2HS extESubstBoxes #-}

  maskRScope : List Bool → RScope Name → RScope Name
  maskRScope _            []              = []
  maskRScope []           rβ              = rβ
  maskRScope (True  ∷ ms) (Erased y ∷ ys) = Erased y ∷ maskRScope ms ys
  maskRScope (False ∷ ms) (_        ∷ ys) = maskRScope ms ys
  {-# COMPILE AGDA2HS maskRScope #-}

  maskSingRScope : (ms : List Bool) → Singleton rβ → Singleton (maskRScope ms rβ)
  maskSingRScope ms (s ⟨ refl ⟩) = maskRScope ms s ⟨ refl ⟩
  {-# COMPILE AGDA2HS maskSingRScope #-}

  extESubstMask : (r : Singleton rβ) → (ms : List Bool) → ESubst α γ → ESubst (α ◂▸ rβ) (γ ◂▸ maskRScope ms rβ)
  extESubstMask ([] ⟨ refl ⟩)              _            σ = σ
  extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) []           σ = extESubstKeep ((Erased y ∷ ys) ⟨ refl ⟩) σ
  extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) (True  ∷ ms) σ = extESubstMask (ys ⟨ refl ⟩) ms (liftBindESubst {x = y} σ)
  extESubstMask ((Erased y ∷ ys) ⟨ refl ⟩) (False ∷ ms) σ = extESubstMask (ys ⟨ refl ⟩) ms (ESCons {x = y} σ EBox)
  {-# COMPILE AGDA2HS extESubstMask #-}

substETerm     : ESubst α β → ETerm α → ETerm β
substETermList : ESubst α β → List (ETerm α) → List (ETerm β)
substEBranch   : ESubst α β → EBranch α {d = d} c → EBranch β {d = d} c
substEBranches : ESubst α β → EBranches α d cs → EBranches β d cs

substETerm _ EBox             = EBox
substETerm σ (EVar (⟨ y ⟩ k)) = lookupESubst σ y k
substETerm _ (EDef f)         = EDef f
substETerm σ (ECon d c us)    = ECon d c (substETermList σ us)
substETerm σ (ERecCon rn us)  = ERecCon rn (substETermList σ us)
substETerm σ (ELam y b)       = ELam y (substETerm (liftBindESubst σ) b)
substETerm σ (EApp u v)       = EApp (substETerm σ u) (substETerm σ v)
substETerm σ (EProj rn u f)   = EProj rn (substETerm σ u) f
substETerm σ (ECase d u bs)   = ECase d (substETerm σ u) (substEBranches σ bs)
substETerm _ (ELit lit)       = ELit lit
substETerm σ (ELet y u v)     = ELet y (substETerm σ u) (substETerm (liftBindESubst σ) v)

substETermList _ []       = []
substETermList σ (u ∷ us) = substETerm σ u ∷ substETermList σ us

substEBranch σ (EBBranch rc r b) = EBBranch rc r (substETerm (extESubstKeep r σ) b)
substEBranch _ (EBAbsurd rc r)   = EBAbsurd rc r

substEBranches _ EBsNil         = EBsNil
substEBranches σ (EBsCons b bs) = EBsCons (substEBranch σ b) (substEBranches σ bs)

{-# COMPILE AGDA2HS substETerm     #-}
{-# COMPILE AGDA2HS substETermList #-}
{-# COMPILE AGDA2HS substEBranch   #-}
{-# COMPILE AGDA2HS substEBranches #-}

-- | Single top-variable substitution `t[u/x]` (100% scope-safe, O(1) substitution frame via `ESWk`).
substETop : ETerm α → ETerm (α ▸ x) → ETerm α
substETop u t = substETerm (ESCons (ESWk subRefl) u) t
{-# COMPILE AGDA2HS substETop #-}

-- | Substitute `EBox` for all `rβ`-bound variables (used by forced single-branch `@0` case erasure).
substEBoxes : (r : Singleton rβ) → ETerm (α ◂▸ rβ) → ETerm α
substEBoxes r t = substETerm (extESubstBoxes r (ESWk subRefl)) t
{-# COMPILE AGDA2HS substEBoxes #-}

---------------------------------------------------------------------------------------------------
                         {- Certified Lazy `λ□` Evaluator (MetaRocq `EWcbv`/`ECbn`) -}
---------------------------------------------------------------------------------------------------

lookupEListIdx : List (ETerm α) → Index → Maybe (ETerm α)
lookupEListIdx []       _       = Nothing
lookupEListIdx (u ∷ _)  Zero    = Just u
lookupEListIdx (_ ∷ us) (Suc i) = lookupEListIdx us i
{-# COMPILE AGDA2HS lookupEListIdx #-}

lookupEBranch : (c : NameDataCon d) → EBranches α d cs → Maybe (EBranch α c)
lookupEBranch _ EBsNil = Nothing
lookupEBranch c (EBsCons (EBBranch (sing c') r body) rest) =
  ifDec (decNamesInR c c')
    (λ where {{refl}} → Just (EBBranch (sing c') r body))
    (lookupEBranch c rest)
lookupEBranch c (EBsCons (EBAbsurd (sing c') r) rest) =
  ifDec (decNamesInR c c')
    (λ where {{refl}} → Just (EBAbsurd (sing c') r))
    (lookupEBranch c rest)
{-# COMPILE AGDA2HS lookupEBranch #-}

-- | Closed erased signature (maps every definition to `Just ebody` or `Nothing` for axioms).
ESignature : Set
ESignature = NameIn defScope → Maybe (ETerm mempty)
{-# COMPILE AGDA2HS ESignature #-}

-- | Fuel-indexed lazy WHNF evaluator for closed `λ□` terms (handles coinductive `ERecCon` lazily
--   and implements MetaRocq's exact `EBox` absorption rules: `□ v ↦ □`, `□ .f ↦ □`, `case □ ↦ □`).
evalEWhnf : {{fl : Fuel}} → ESignature → ETerm mempty → Maybe (ETerm mempty)
evalEDef  : {{fl : Fuel}} → ESignature → NameIn defScope → Maybe (ETerm mempty) → Maybe (ETerm mempty)
evalEApp  : {{fl : Fuel}} → ESignature → ETerm mempty → Maybe (ETerm mempty) → Maybe (ETerm mempty)
evalEProj : {{fl : Fuel}} → ESignature → NameRec → Index → Maybe (ETerm mempty) → Maybe (ETerm mempty)
evalEProjFld : {{fl : Fuel}} → ESignature → Maybe (ETerm mempty) → Maybe (ETerm mempty)
evalECase : {{fl : Fuel}} → ESignature → (d : NameData) → EBranches mempty d (AllNameCon d) → Maybe (ETerm mempty) → Maybe (ETerm mempty)
evalECaseBr : {{fl : Fuel}} → ESignature → {@0 d : NameData} {c : NameDataCon d} → List (ETerm mempty) → Maybe (EBranch mempty c) → Maybe (ETerm mempty)
evalECaseSubst : {{fl : Fuel}} → ESignature → {@0 rF : RScope Name} → ETerm (mempty ◂▸ rF) → Maybe (ESubst (mempty ◂▸ rF) mempty) → Maybe (ETerm mempty)

evalEDef {{fl}} esig _ (Just body) = evalEWhnf {{fl = fl}} esig body
evalEDef _      f      Nothing     = Just (EDef f)

evalEApp _      _   Nothing           = Nothing
evalEApp _      _   (Just EBox)       = Just EBox
evalEApp {{fl}} esig arg (Just (ELam _ b)) = evalEWhnf {{fl = fl}} esig (substETerm (ESCons ESNil arg) b)
evalEApp _      arg (Just u')         = Just (EApp u' arg)

evalEProjFld {{fl}} esig (Just fld) = evalEWhnf {{fl = fl}} esig fld
evalEProjFld _      Nothing         = Nothing

evalEProj _      _  _ Nothing               = Nothing
evalEProj _      _  _ (Just EBox)           = Just EBox
evalEProj {{fl}} esig rn f (Just (ERecCon rn' us)) =
  ifDec (decNamesIn rn rn')
    (λ where {{refl}} → evalEProjFld {{fl = fl}} esig (lookupEListIdx us f))
    Nothing
evalEProj _      rn f (Just u')             = Just (EProj rn u' f)

evalECaseSubst {{fl}} esig body (Just σ) = evalEWhnf {{fl = fl}} esig (substETerm σ body)
evalECaseSubst _      _    Nothing       = Nothing

evalECaseBr {{fl}} esig args (Just (EBBranch _ r body)) = evalECaseSubst {{fl = fl}} esig body (extESubstList r ESNil args)
evalECaseBr _      _    (Just (EBAbsurd _ _))           = Just EBox
evalECaseBr _      _    Nothing                         = Nothing

evalECase _      _ _  Nothing                 = Nothing
evalECase _      _ _  (Just EBox)             = Just EBox
evalECase {{fl}} esig d bs (Just (ECon d' c args)) =
  ifDec (decNamesIn d d')
    (λ where {{refl}} → evalECaseBr {{fl = fl}} esig args (lookupEBranch c bs))
    Nothing
evalECase _      d bs (Just u')               = Just (ECase d u' bs)

evalEWhnf {{None}} _ _ = Nothing
evalEWhnf {{More {{fl}}}} esig (EDef f)       = evalEDef {{fl = fl}} esig f (esig f)
evalEWhnf {{More {{fl}}}} esig (ELet _ u v)   = evalEWhnf {{fl = fl}} esig (substETerm (ESCons ESNil u) v)
evalEWhnf {{More {{fl}}}} esig (EApp u v)     = evalEApp {{fl = fl}} esig v (evalEWhnf {{fl = fl}} esig u)
evalEWhnf {{More {{fl}}}} esig (EProj rn u f) = evalEProj {{fl = fl}} esig rn f (evalEWhnf {{fl = fl}} esig u)
evalEWhnf {{More {{fl}}}} esig (ECase d u bs) = evalECase {{fl = fl}} esig d bs (evalEWhnf {{fl = fl}} esig u)
evalEWhnf {{More {{fl}}}} _ t = Just t
{-# COMPILE AGDA2HS evalEWhnf      #-}
{-# COMPILE AGDA2HS evalEDef       #-}
{-# COMPILE AGDA2HS evalEApp       #-}
{-# COMPILE AGDA2HS evalEProj      #-}
{-# COMPILE AGDA2HS evalEProjFld   #-}
{-# COMPILE AGDA2HS evalECase      #-}
{-# COMPILE AGDA2HS evalECaseBr    #-}
{-# COMPILE AGDA2HS evalECaseSubst #-}

-- | Deep value evaluator for finite inductive outputs (evaluates `ECon` fields recursively
--   while keeping `ERecCon` and `ELam` lazy!).
evalEVal     : {{fl : Fuel}} → ESignature → ETerm mempty → Maybe (ETerm mempty)
evalEValList : {{fl : Fuel}} → ESignature → List (ETerm mempty) → Maybe (List (ETerm mempty))

evalEValList _ [] = Just []
evalEValList {{fl}} esig (u ∷ us) =
  case evalEVal {{fl}} esig u of λ where
    Nothing   → Nothing
    (Just u') → case evalEValList {{fl}} esig us of λ where
      Nothing    → Nothing
      (Just us') → Just (u' ∷ us')
{-# COMPILE AGDA2HS evalEValList #-}

evalEVal {{None}} _ _ = Nothing
evalEVal {{More {{fl}}}} esig t =
  case evalEWhnf {{fl}} esig t of λ where
    Nothing              → Nothing
    (Just (ECon d c us)) → ECon d c <$> evalEValList {{fl}} esig us
    (Just v)             → Just v
{-# COMPILE AGDA2HS evalEVal #-}
