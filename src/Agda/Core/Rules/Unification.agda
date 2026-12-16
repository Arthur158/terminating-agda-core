open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion

module Agda.Core.Rules.Unification
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z e₀ : Name
  @0 α α' α'' β : Scope Name
  @0 rβ rβ' rβ'' : RScope Name

---------------------------------------------------------------------------------------------------
                                   {- PART ONE : Shrinking -}
---------------------------------------------------------------------------------------------------
module Shrinking where

  data ShrinkSubst : (@0 α β : Scope Name) → Set where
    RNil  : ShrinkSubst mempty mempty
    RKeep : ShrinkSubst α β → ShrinkSubst (α ▸ x) (β ▸ x)
    RCons : Term β → ShrinkSubst α β → ShrinkSubst (α ▸ x) β
  {-# COMPILE AGDA2HS ShrinkSubst deriving Show #-}

  opaque
    unfolding Scope
    idShrinkSubst : Singleton α → ShrinkSubst α α
    idShrinkSubst (sing []) = RNil
    idShrinkSubst (sing (Erased x ∷ α)) = RKeep (idShrinkSubst (sing α))
    {-# COMPILE AGDA2HS idShrinkSubst #-}

  shrinkSubstToSubst : ShrinkSubst α β → α ⇒ β
  shrinkSubstToSubst RNil = ⌈⌉
  shrinkSubstToSubst (RKeep {x = x} s) =
    weaken (subBindDrop subRefl) (shrinkSubstToSubst s) ▹ x ↦ TVar (⟨ x ⟩ inHere)
  shrinkSubstToSubst (RCons {x = x} u s) = shrinkSubstToSubst s ▹ x ↦ u
  {-# COMPILE AGDA2HS shrinkSubstToSubst #-}

  opaque
    unfolding Scope
    shrinkContext : Context α → ShrinkSubst α β → Context β
    shrinkContext CtxEmpty RNil = CtxEmpty
    shrinkContext (CtxExtend ctx x a) (RKeep s) =
      CtxExtend (shrinkContext ctx s) x (subst (shrinkSubstToSubst s) a)
    shrinkContext (CtxExtend ctx x a) (RCons u s) = shrinkContext ctx s
    shrinkContext (CtxLet ctx x u a) (RKeep s) =
      CtxLet (shrinkContext ctx s) x (subst (shrinkSubstToSubst s) u) (subst (shrinkSubstToSubst s) a)
    shrinkContext (CtxLet ctx x _ a) (RCons _ s) = shrinkContext ctx s
    {-# COMPILE AGDA2HS shrinkContext #-}

  opaque
    unfolding cut Scope
    shrinkFromCut : Singleton α → (xp : x ∈ α) → Term (cutDrop xp) → ShrinkSubst α (cutDrop xp <> cutTake xp)
    shrinkFromCutBind : Singleton α → (xp : x ∈ (α ▸ y)) → Term (cutDrop xp) → ShrinkSubst (α ▸ y) (cutDrop xp <> cutTake xp)
    shrinkFromCut (sing []) xp _ = inEmptyCase xp
    shrinkFromCut (sing (Erased _ ∷ α')) xp u = shrinkFromCutBind (sing α') xp u
    shrinkFromCutBind aRun (Zero ⟨ IsZero refl ⟩) u = RCons u (idShrinkSubst aRun)
    shrinkFromCutBind aRun (Suc n ⟨ IsSuc p ⟩)    u = RKeep (shrinkFromCut aRun (n ⟨ p ⟩) u)
    {-# COMPILE AGDA2HS shrinkFromCut #-}
    {-# COMPILE AGDA2HS shrinkFromCutBind #-}

open Shrinking public

---------------------------------------------------------------------------------------------------
                    {- PART TWO : Context Variable Witness & Adjacent Swap -}
---------------------------------------------------------------------------------------------------

-- | Witness that a de Bruijn index `xp` refers to a free assumption (`CtxExtend`),
--   NOT a local let-definition (`CtxLet`). Solving or claiming a cycle on a `CtxLet`
--   variable would be unsound!
data IsCtxVar : {@0 α : Scope Name} {@0 x : Name} → @0 Context α → @0 x ∈ α → Set where
  IsVarHere     : {@0 Γ : Context α} {@0 a : Type α}
                → IsCtxVar (CtxExtend Γ x a) inHere
  IsVarThereExt : {@0 Γ : Context α} {@0 a : Type α} {@0 xp : x ∈ α}
                → IsCtxVar Γ xp
                → IsCtxVar (CtxExtend Γ y a) (inThere xp)
  IsVarThereLet : {@0 Γ : Context α} {@0 u : Term α} {@0 a : Type α} {@0 xp : x ∈ α}
                → IsCtxVar Γ xp
                → IsCtxVar (CtxLet Γ y u a) (inThere xp)
{-# COMPILE AGDA2HS IsCtxVar deriving Show #-}

-- | Position of an adjacent variable swap in a scope.
data SwapPos : (@0 α α' : Scope Name) → Set where
  SPTop  : SwapPos (α ▸ y ▸ x) (α ▸ x ▸ y)
  SPBind : SwapPos α α' → SwapPos (α ▸ z) (α' ▸ z)
{-# COMPILE AGDA2HS SwapPos deriving Show #-}

opaque
  unfolding Scope
  swapTopSubst : Singleton α → (α ▸ y ▸ x) ⇒ (α ▸ x ▸ y)
  swapTopSubst {y = y} {x = x} r =
    (weaken (subBindDrop (subBindDrop subRefl)) (idSubst r)
      ▹ y ↦ TVar (⟨ y ⟩ inHere))
      ▹ x ↦ TVar (⟨ x ⟩ (inThere inHere))
  {-# COMPILE AGDA2HS swapTopSubst #-}

  swapPosSubst : Singleton α → SwapPos α α' → α ⇒ α'
  swapPosSubst2 : Singleton α → SwapPos (α ▸ y ▸ x) α' → (α ▸ y ▸ x) ⇒ α'
  swapPosSubst (sing []) ()
  swapPosSubst (sing (_ ∷ [])) (SPBind ())
  swapPosSubst (sing (Erased _ ∷ Erased _ ∷ α₀)) pos = swapPosSubst2 (sing α₀) pos
  swapPosSubst2 aRun SPTop      = swapTopSubst aRun
  swapPosSubst2 aRun (SPBind p) = liftBindSubst (swapPosSubst (singBind aRun) p)
  {-# COMPILE AGDA2HS swapPosSubst #-}
  {-# COMPILE AGDA2HS swapPosSubst2 #-}

  swapPosRen : SwapPos α α' → x ∈ α → x ∈ α'
  swapPosRen SPTop      (Zero ⟨ IsZero refl ⟩)             = inThere inHere
  swapPosRen SPTop      (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = inHere
  swapPosRen SPTop      (Suc (Suc n) ⟨ IsSuc (IsSuc p) ⟩)  = inThere (inThere (n ⟨ p ⟩))
  swapPosRen (SPBind _) (Zero ⟨ IsZero refl ⟩)             = inHere
  swapPosRen (SPBind s) (Suc n ⟨ IsSuc p ⟩)                = inThere (swapPosRen s (n ⟨ p ⟩))
  {-# COMPILE AGDA2HS swapPosRen #-}

  swapPosSing : Singleton α → SwapPos α α' → Singleton α'
  swapPosSing2 : Singleton α → SwapPos (α ▸ y ▸ x) α' → Singleton α'
  swapPosSing (sing []) ()
  swapPosSing (sing (_ ∷ [])) (SPBind ())
  swapPosSing (sing (Erased _ ∷ Erased _ ∷ α₀)) pos = swapPosSing2 (sing α₀) pos
  swapPosSing2 {y = y} {x = x} aRun SPTop      = singBind {x = y} (singBind {x = x} aRun)
  swapPosSing2 {y = y} {x = x} aRun (SPBind s) = singBind {x = x} (swapPosSing (singBind {x = y} aRun) s)
  {-# COMPILE AGDA2HS swapPosSing #-}
  {-# COMPILE AGDA2HS swapPosSing2 #-}

-- | Witness that applying `pos : SwapPos α α'` to `Γ` yields well-formed context `Γ'`.
--   Soundness: `ax` does not mention `y` (`Just ax' ≡ strengthen (subBindDrop subRefl) ax`),
--   so swapping `(y : ay), (x : ax)` to `(x : ax'), (y : weaken ay)` preserves context well-formedness.
data CtxSwap : {@0 α α' : Scope Name} → @0 SwapPos α α' → @0 Context α → @0 Context α' → Set where
  SwapTop :
    {@0 Γ : Context α} {@0 ay : Type α} {@0 ax : Type (α ▸ y)} {@0 ax' : Type α}
    → @0 Just ax' ≡ strengthenType (subBindDrop subRefl) ax
    → CtxSwap SPTop
              (CtxExtend (CtxExtend Γ y ay) x ax)
              (CtxExtend (CtxExtend Γ x ax') y (weakenType (subBindDrop subRefl) ay))
  SwapExt :
    {@0 Γ : Context α} {@0 Γ' : Context α'} {@0 az : Type α}
    {@0 pos : SwapPos α α'}
    → CtxSwap pos Γ Γ'
    → CtxSwap (SPBind pos)
              (CtxExtend Γ z az)
              (CtxExtend Γ' z (subst (swapPosSubst (singScope Γ) pos) az))
  SwapLet :
    {@0 Γ : Context α} {@0 Γ' : Context α'} {@0 uz : Term α} {@0 az : Type α}
    {@0 pos : SwapPos α α'}
    → CtxSwap pos Γ Γ'
    → CtxSwap (SPBind pos)
              (CtxLet Γ z uz az)
              (CtxLet Γ' z (subst (swapPosSubst (singScope Γ) pos) uz)
                           (subst (swapPosSubst (singScope Γ) pos) az))
{-# COMPILE AGDA2HS CtxSwap deriving Show #-}

---------------------------------------------------------------------------------------------------
                        {- PART THREE : Telescopic Equality -}
---------------------------------------------------------------------------------------------------
module TelescopeEq where

  record TelescopicEq (@0 α : Scope Name) (@0 rβ : RScope Name) : Set where
    no-eta-equality
    pattern
    constructor TelEq
    field
      telEqLeft  : TermS α rβ
      telEqRight : TermS α rβ
      telEqTel   : Telescope α rβ
  open TelescopicEq public
  {-# COMPILE AGDA2HS TelescopicEq #-}

  infixr 6 _≟_∶_
  pattern _≟_∶_ δ₁ δ₂ Δ = TelEq δ₁ δ₂ Δ

  substTelescopicEq : (α ⇒ β) → TelescopicEq α rβ → TelescopicEq β rβ
  substTelescopicEq s (TelEq d1 d2 tel) = TelEq (subst s d1) (subst s d2) (subst s tel)
  {-# COMPILE AGDA2HS substTelescopicEq #-}

  instance
    iSubstTelescopicEq : Substitute (λ α → TelescopicEq α rβ)
    iSubstTelescopicEq .subst = substTelescopicEq
  {-# COMPILE AGDA2HS iSubstTelescopicEq #-}

  opaque
    unfolding Scope RScope
    telescopeDrop : Singleton α → Telescope α (x ◂ rβ) → Term α → Telescope α rβ
    telescopeDrop aRun (ExtendTel _ x _ tel) w =
      substTelescope (idSubst aRun ▹ x ↦ w) tel
    {-# COMPILE AGDA2HS telescopeDrop #-}

    telescopicEqDrop : Singleton α → TelescopicEq α (x ◂ rβ) → Term α → TelescopicEq α rβ
    telescopicEqDrop aRun (TelEq (x ↦ u ◂ d1) (x ↦ v ◂ d2) tel) w =
      TelEq d1 d2 (telescopeDrop aRun tel w)
    {-# COMPILE AGDA2HS telescopicEqDrop #-}

  -- | Construct the branch index equality problem for datatype `d`, constructor `c`,
  --   datatype parameters `pars`, and scrutinee indices `ixs`.
  branchIndexEq : (Γ : Context α) {@0 d : NameData} {@0 c : NameDataCon d}
                → (dt : Datatype d) → (con : DataConstructor c)
                → (cRun : Singleton (dataFieldScope c))
                → (pars : TermS α (dataParScope d))
                → (ixs  : TermS α (dataIxScope d))
                → TelescopicEq (α ◂▸ dataFieldScope c) (dataIxScope d)
  branchIndexEq _ dt con cRun pars ixs =
    let p = subExtScope cRun subRefl
        conIxs   = instConIx con (weaken p pars) (termSrepeat cRun)
        scrutIxs = weaken p ixs
        ixTel    = weaken p (instDataIxTel dt pars)
    in TelEq conIxs scrutIxs ixTel
  {-# COMPILE AGDA2HS branchIndexEq #-}

open TelescopeEq public

---------------------------------------------------------------------------------------------------
                      {- PART FOUR : Proof-Relevant Unification Rules -}
---------------------------------------------------------------------------------------------------
module UnificationStepAndStop where

  private variable
    @0 δ₁ δ₂ : TermS α rβ
    @0 ds : Sort α

  -- Prop equations may be deleted by conversion, but their proofs cannot
  -- be inspected to refine the context or rule out a branch.
  @0 headProp : Telescope α rβ → Bool
  headProp EmptyTel = False
  headProp (ExtendTel _ _ a _) = isPropSort (typeSort a)

  -- | Membership of a term in a `TermS` argument list (used by `CycleProof`).
  data InTermS (@0 t : Term α) : {@0 rβ : RScope Name} → @0 TermS α rβ → Set where
    DirectInTermS : {@0 σ : TermS α rβ} → InTermS t (x ↦ t ◂ σ)
    RecInTermS    : {@0 σ : TermS α rβ} {@0 u : Term α}
                  → InTermS t σ → InTermS t (x ↦ u ◂ σ)
  {-# COMPILE AGDA2HS InTermS deriving Show #-}

  -- | Proof that variable `x` occurs strictly inside constructor-headed term `u`
  --   (stepping ONLY through `TDataCon` fields, which strictly increase well-founded rank).
  data CycleProof (@0 x : NameIn α) : @0 Term α → Set where
    BasicCycle :
      {d : NameData} (c : NameDataCon d)
      {@0 σ : TermS α (dataFieldScope c)}
      → InTermS (TVar x) σ
      → CycleProof x (TDataCon c σ)
    SubCycle :
      {@0 v : Term α}
      {d : NameData} (c : NameDataCon d)
      {@0 σ : TermS α (dataFieldScope c)}
      → CycleProof x v
      → InTermS v σ
      → CycleProof x (TDataCon c σ)
  {-# COMPILE AGDA2HS CycleProof deriving Show #-}

  data UnificationStep : {@0 α α' : Scope Name} {@0 rβ rβ' : RScope Name}
                       → @0 Context α → @0 TelescopicEq α rβ
                       → @0 Context α' → @0 TelescopicEq α' rβ' → Set where

    -- | Delete head equation when LHS and RHS are definitionally convertible at type `a`.
    UDeletion :
      {@0 Γ : Context α}
      {@0 q : Qty}
      {@0 t₁ t₂ : Term α}
      {@0 a : Type α}
      {@0 Δ : Telescope (α ▸ e₀) rβ}
      → Γ ⊢ t₁ ≅ t₂ ∶ a
      → UnificationStep Γ ((e₀ ↦ t₁ ◂ δ₁) ≟ (e₀ ↦ t₂ ◂ δ₂) ∶ ExtendTel q e₀ a Δ)
                        Γ (δ₁ ≟ δ₂ ∶ telescopeDrop (singScope Γ) (ExtendTel q e₀ a Δ) t₁)

    -- | Reduce LHS of head equation in `Γ`.
    URedL :
      {@0 Γ : Context α}
      {@0 u u' v : Term α}
      {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 ReducesTo Γ u u'
      → UnificationStep Γ ((e₀ ↦ u  ◂ δ₁) ≟ (e₀ ↦ v ◂ δ₂) ∶ Ξ)
                        Γ ((e₀ ↦ u' ◂ δ₁) ≟ (e₀ ↦ v ◂ δ₂) ∶ Ξ)

    -- | Reduce RHS of head equation in `Γ`.
    URedR :
      {@0 Γ : Context α}
      {@0 u v v' : Term α}
      {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 ReducesTo Γ v v'
      → UnificationStep Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ v  ◂ δ₂) ∶ Ξ)
                        Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ v' ◂ δ₂) ∶ Ξ)

    -- | Reduce the type of the head equation in `Γ` (so `UInjectivity` / `UInjectivityRec` can fire).
    UTyRed :
      {@0 Γ : Context α}
      {@0 q : Qty}
      {@0 u v : Term α}
      {@0 sa : Sort α} {@0 ta ta' : Term α}
      {@0 Δ : Telescope (α ▸ e₀) rβ}
      → @0 ReducesTo Γ ta ta'
      → UnificationStep Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ v ◂ δ₂) ∶ ExtendTel q e₀ (El sa ta)  Δ)
                        Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ v ◂ δ₂) ∶ ExtendTel q e₀ (El sa ta') Δ)

    -- | Reorder two adjacent independent `CtxExtend` variables in `Γ`.
    USwap :
      {@0 Γ : Context α} {@0 Γ' : Context α'}
      {@0 Ξ : TelescopicEq α rβ}
      → (pos : SwapPos α α')
      → (sw : CtxSwap pos Γ Γ')
      → UnificationStep Γ Ξ Γ' (substTelescopicEq (swapPosSubst (singScope Γ) pos) Ξ)

    -- | Solve `x ≟ u` where `x` is a `CtxExtend` variable and `u` strengthens to `cutDrop xp`.
    USolutionL :
      {@0 Γ : Context α}
      → (xp : x ∈ α)
      → (iv : IsCtxVar Γ xp)
      → {@0 u : Term α}
      → (u₀ : Term (cutDrop xp))
      → {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 headProp Ξ ≡ False
      → @0 Just u₀ ≡ strengthenTerm subCutDrop u
      → (let rσ  = shrinkFromCut (singScope Γ) xp u₀
             Γ'  = shrinkContext Γ rσ
             ΔEq = δ₁ ≟ δ₂ ∶ telescopeDrop (singScope Γ) Ξ u
             ΔEq' = substTelescopicEq (shrinkSubstToSubst rσ) ΔEq)
      → UnificationStep Γ ((e₀ ↦ TVar (⟨ x ⟩ xp) ◂ δ₁) ≟ (e₀ ↦ u ◂ δ₂) ∶ Ξ)
                        Γ' ΔEq'

    -- | Solve `u ≟ x` where `x` is a `CtxExtend` variable and `u` strengthens to `cutDrop xp`.
    USolutionR :
      {@0 Γ : Context α}
      → (xp : x ∈ α)
      → (iv : IsCtxVar Γ xp)
      → {@0 u : Term α}
      → (u₀ : Term (cutDrop xp))
      → {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 headProp Ξ ≡ False
      → @0 Just u₀ ≡ strengthenTerm subCutDrop u
      → (let rσ  = shrinkFromCut (singScope Γ) xp u₀
             Γ'  = shrinkContext Γ rσ
             ΔEq = δ₁ ≟ δ₂ ∶ telescopeDrop (singScope Γ) Ξ u
             ΔEq' = substTelescopicEq (shrinkSubstToSubst rσ) ΔEq)
      → UnificationStep Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ TVar (⟨ x ⟩ xp) ◂ δ₂) ∶ Ξ)
                        Γ' ΔEq'

    -- | Constructor injectivity: `c σ₁ ≟ c σ₂ : D pars ixs` ⇒ `σ₁ ≟ σ₂ : conIndTel c pars`.
    UInjectivity :
      {@0 Γ : Context α}
      {@0 q : Qty}
      → (d : NameData)
      → {@0 pSubst : TermS α (dataParScope d)}
      → {@0 iSubst : TermS α (dataIxScope d)}
      → {@0 Δe₀ : Telescope (α ▸ e₀) rβ}
      → (c : NameDataCon d)
      → {@0 rγRun : Singleton (dataFieldScope c)}
      → @0 isPropSort ds ≡ False
      → (let con = sigCons sig d c
             rγ  = dataFieldScope c)
      → {@0 σ₁ σ₂ : TermS α rγ}
      → (let Σ  = instConIndTel con pSubst
             σe = e₀ ↦ TDataCon c (termSrepeat rγRun) ◂ ⌈⌉
             τ₀ = extSubst (substExtScope rγRun (idSubst (singScope Γ))) σe
             τ  = subst0 (λ ψ → ψ ⇒ (α ◂▸ rγ)) (trans extScopeBind extScopeEmpty) τ₀
             Δγ = substTelescope τ Δe₀)
      → UnificationStep Γ ((e₀ ↦ TDataCon c σ₁ ◂ δ₁) ≟ (e₀ ↦ TDataCon c σ₂ ◂ δ₂) ∶ ExtendTel q e₀ (dataType d ds pSubst iSubst) Δe₀)
                        Γ (concatTermS σ₁ δ₁ ≟ concatTermS σ₂ δ₂ ∶ addTel Σ Δγ)

    -- | Record constructor injectivity: `mk σ₁ ≟ mk σ₂ : R pars` ⇒ `σ₁ ≟ σ₂ : recConArgTel R pars`.
    UInjectivityRec :
      {@0 Γ : Context α}
      {@0 q : Qty}
      → (rn : NameRec)
      → {@0 pSubst : TermS α (recParScope rn)}
      → {@0 Δe₀ : Telescope (α ▸ e₀) rβ}
      → {@0 rγRun : Singleton (recFieldScope rn)}
      → @0 isPropSort ds ≡ False
      → (let recD = sigRecs sig rn
             rγ   = recFieldScope rn)
      → {@0 σ₁ σ₂ : TermS α rγ}
      → (let Σ  = instRecConArgTel recD pSubst
             σe = e₀ ↦ TRecCon rn (termSrepeat rγRun) ◂ ⌈⌉
             τ₀ = extSubst (substExtScope rγRun (idSubst (singScope Γ))) σe
             τ  = subst0 (λ ψ → ψ ⇒ (α ◂▸ rγ)) (trans extScopeBind extScopeEmpty) τ₀
             Δγ = substTelescope τ Δe₀)
      → UnificationStep Γ ((e₀ ↦ TRecCon rn σ₁ ◂ δ₁) ≟ (e₀ ↦ TRecCon rn σ₂ ◂ δ₂) ∶ ExtendTel q e₀ (El ds (TRec rn pSubst)) Δe₀)
                        Γ (concatTermS σ₁ δ₁ ≟ concatTermS σ₂ δ₂ ∶ addTel Σ Δγ)

  {-# COMPILE AGDA2HS UnificationStep #-}

  data UnificationStop : {@0 α : Scope Name} {@0 rβ : RScope Name}
                       → @0 Context α → @0 TelescopicEq α rβ → Set where
    -- | Distinct constructors of the same datatype `d` can never be equal.
    UConflictCon :
      {@0 Γ : Context α}
      → (d : NameData)
      → (c₁ c₂ : NameDataCon d)
      → {@0 σ₁ : TermS α (dataFieldScope c₁)}
      → {@0 σ₂ : TermS α (dataFieldScope c₂)}
      → {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 headProp Ξ ≡ False
      → @0 c₁ ≠ c₂
      → UnificationStop Γ ((e₀ ↦ TDataCon c₁ σ₁ ◂ δ₁) ≟ (e₀ ↦ TDataCon c₂ σ₂ ◂ δ₂) ∶ Ξ)

    -- | Acyclicity: free `CtxExtend` variable `x` cannot equal a constructor-tree containing `x`.
    UCycleL :
      {@0 Γ : Context α}
      → (xp : x ∈ α)
      → (iv : IsCtxVar Γ xp)
      → {@0 u : Term α}
      → {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 headProp Ξ ≡ False
      → CycleProof (⟨ x ⟩ xp) u
      → UnificationStop Γ ((e₀ ↦ TVar (⟨ x ⟩ xp) ◂ δ₁) ≟ (e₀ ↦ u ◂ δ₂) ∶ Ξ)

    UCycleR :
      {@0 Γ : Context α}
      → (xp : x ∈ α)
      → (iv : IsCtxVar Γ xp)
      → {@0 u : Term α}
      → {@0 Ξ : Telescope α (e₀ ◂ rβ)}
      → @0 headProp Ξ ≡ False
      → CycleProof (⟨ x ⟩ xp) u
      → UnificationStop Γ ((e₀ ↦ u ◂ δ₁) ≟ (e₀ ↦ TVar (⟨ x ⟩ xp) ◂ δ₂) ∶ Ξ)

  {-# COMPILE AGDA2HS UnificationStop deriving Show #-}

  data UnificationSteps : {@0 α α' : Scope Name} {@0 rβ rβ' : RScope Name}
                        → @0 Context α → @0 TelescopicEq α rβ
                        → @0 Context α' → @0 TelescopicEq α' rβ' → Set where
    UStepsNil  : {@0 Γ : Context α} {@0 Ξ : TelescopicEq α rβ}
               → UnificationSteps Γ Ξ Γ Ξ
    UStepsCons : {@0 Γ : Context α} {@0 Γ₁ : Context α'} {@0 Γ₂ : Context α''}
                 {@0 Ξ : TelescopicEq α rβ} {@0 Ξ₁ : TelescopicEq α' rβ'} {@0 Ξ₂ : TelescopicEq α'' rβ''}
               → UnificationStep Γ Ξ Γ₁ Ξ₁
               → UnificationSteps Γ₁ Ξ₁ Γ₂ Ξ₂
               → UnificationSteps Γ Ξ Γ₂ Ξ₂
  {-# COMPILE AGDA2HS UnificationSteps #-}

  data UnificationStops : {@0 α : Scope Name} {@0 rβ : RScope Name}
                        → @0 Context α → @0 TelescopicEq α rβ → Set where
    UStop : {@0 Γ : Context α} {@0 Γ' : Context α'}
            {@0 Ξ : TelescopicEq α rβ} {@0 Ξ' : TelescopicEq α' rβ'}
          → UnificationSteps Γ Ξ Γ' Ξ'
          → UnificationStop Γ' Ξ'
          → UnificationStops Γ Ξ
  {-# COMPILE AGDA2HS UnificationStops #-}

  infix 3 _,_↣ᵤ_,_
  infix 3 _,_↣ᵤ⊥
  infix 3 _,_↣ᵤ⋆_,_
  infix 3 _,_↣ᵤ⋆⊥
  _,_↣ᵤ_,_  = UnificationStep
  _,_↣ᵤ⊥    = UnificationStop
  _,_↣ᵤ⋆_,_ = UnificationSteps
  _,_↣ᵤ⋆⊥   = UnificationStops

  -------------------------------------------------------------------------------------------------
  -- Induced substitution & context transport from a UnificationSteps derivation!
  -------------------------------------------------------------------------------------------------

  unifStepSubst : {@0 Γ : Context α} {@0 Γ' : Context α'}
                  {@0 Ξ : TelescopicEq α rβ} {@0 Ξ' : TelescopicEq α' rβ'}
                → Singleton α → UnificationStep Γ Ξ Γ' Ξ' → α ⇒ α'
  unifStepSubst r (UDeletion _)       = idSubst r
  unifStepSubst r (URedL _)           = idSubst r
  unifStepSubst r (URedR _)           = idSubst r
  unifStepSubst r (UTyRed _)          = idSubst r
  unifStepSubst r (USwap pos _)       = swapPosSubst r pos
  unifStepSubst r (USolutionL xp _ u₀ _ _) = shrinkSubstToSubst (shrinkFromCut r xp u₀)
  unifStepSubst r (USolutionR xp _ u₀ _ _) = shrinkSubstToSubst (shrinkFromCut r xp u₀)
  unifStepSubst r (UInjectivity _ _ _)  = idSubst r
  unifStepSubst r (UInjectivityRec _ _) = idSubst r
  {-# COMPILE AGDA2HS unifStepSubst #-}

  opaque
    unfolding cut Scope
    cutSing : {@0 α : Scope Name} {@0 x : Name} → Singleton α → (xp : x ∈ α) → Singleton (cutDrop xp <> cutTake xp)
    cutSingBind : {@0 α : Scope Name} {@0 x y : Name} → Singleton α → (xp : x ∈ (α ▸ y)) → Singleton (cutDrop xp <> cutTake xp)
    cutSing (sing []) xp = inEmptyCase xp
    cutSing (sing (Erased _ ∷ α₀)) xp = cutSingBind (sing α₀) xp
    cutSingBind aRun (Zero ⟨ IsZero refl ⟩) = aRun
    cutSingBind aRun (Suc n ⟨ IsSuc p ⟩)    = singBind (cutSing aRun (n ⟨ p ⟩))
    {-# COMPILE AGDA2HS cutSing #-}
    {-# COMPILE AGDA2HS cutSingBind #-}

  -- | Compute the target scope singleton after one step (needed to chain `unifStepsSubst`).
  unifStepTargetSing : {@0 Γ : Context α} {@0 Γ' : Context α'}
                       {@0 Ξ : TelescopicEq α rβ} {@0 Ξ' : TelescopicEq α' rβ'}
                     → Singleton α → UnificationStep Γ Ξ Γ' Ξ' → Singleton α'
  unifStepTargetSing r (UDeletion _)          = r
  unifStepTargetSing r (URedL _)              = r
  unifStepTargetSing r (URedR _)              = r
  unifStepTargetSing r (UTyRed _)             = r
  unifStepTargetSing r (USwap pos _)          = swapPosSing r pos
  unifStepTargetSing r (USolutionL xp _ _ _ _)  = cutSing r xp
  unifStepTargetSing r (USolutionR xp _ _ _ _)  = cutSing r xp
  unifStepTargetSing r (UInjectivity _ _ _)     = r
  unifStepTargetSing r (UInjectivityRec _ _)    = r
  {-# COMPILE AGDA2HS unifStepTargetSing #-}

  -- | Compute the induced substitution of a `UnificationSteps` derivation.
  --   Fast-paths identity steps (`UDeletion`, `URedL`, `URedR`, `UTyRed`, `UInjectivity`,
  --   `UInjectivityRec`) and tail `UStepsNil` to avoid redundant `composeSubst (idSubst _)`
  --   blowup in both Haskell and Agda's call-by-name evaluator!
  unifStepsSubst : {@0 Γ : Context α} {@0 Γ' : Context α'}
                   {@0 Ξ : TelescopicEq α rβ} {@0 Ξ' : TelescopicEq α' rβ'}
                 → Singleton α → UnificationSteps Γ Ξ Γ' Ξ' → α ⇒ α'
  unifStepsSubst r UStepsNil = idSubst r
  unifStepsSubst r (UStepsCons (UDeletion _)       rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons (URedL _)           rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons (URedR _)           rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons (UTyRed _)          rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons (UInjectivity _ _ _)  rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons (UInjectivityRec _ _) rest) = unifStepsSubst r rest
  unifStepsSubst r (UStepsCons st UStepsNil)             = unifStepSubst r st
  unifStepsSubst r (UStepsCons st rest) =
    composeSubst (unifStepSubst r st) (unifStepsSubst (unifStepTargetSing r st) rest)
  {-# COMPILE AGDA2HS unifStepsSubst #-}

  appendSteps : {@0 Γ : Context α} {@0 Γ₁ : Context α'} {@0 Γ₂ : Context α''}
                {@0 Ξ : TelescopicEq α rβ} {@0 Ξ₁ : TelescopicEq α' rβ'} {@0 Ξ₂ : TelescopicEq α'' rβ''}
              → UnificationSteps Γ Ξ Γ₁ Ξ₁
              → UnificationSteps Γ₁ Ξ₁ Γ₂ Ξ₂
              → UnificationSteps Γ Ξ Γ₂ Ξ₂
  appendSteps UStepsNil ys = ys
  appendSteps (UStepsCons x xs) ys = UStepsCons x (appendSteps xs ys)
  {-# COMPILE AGDA2HS appendSteps #-}

  -- | Smart constructors taking `con : DataConstructor d c` and `@0 con ≡ sigCons sig d c`
  --   so checkers avoid needing `sigCons` / `sigRecs` to unfold.
  uInjectivity' :
    {@0 Γ : Context α}
    {@0 q : Qty}
    (d : NameData)
    {@0 pSubst : TermS α (dataParScope d)}
    {@0 iSubst : TermS α (dataIxScope d)}
    {@0 Δe₀ : Telescope (α ▸ e₀) rβ}
    (c : NameDataCon d)
    {@0 rγRun : Singleton (dataFieldScope c)}
    (@0 con : DataConstructor c)
    (@0 ceq : con ≡ sigCons sig d c)
    (@0 np : isPropSort ds ≡ False)
    {@0 σ₁ σ₂ : TermS α (dataFieldScope c)}
    (let rγ = dataFieldScope c
         Σ  = instConIndTel con pSubst
         σe = e₀ ↦ TDataCon c (termSrepeat rγRun) ◂ ⌈⌉
         τ₀ = extSubst (substExtScope rγRun (idSubst (singScope Γ))) σe
         τ  = subst0 (λ ψ → ψ ⇒ (α ◂▸ rγ)) (trans extScopeBind extScopeEmpty) τ₀
         Δγ = substTelescope τ Δe₀)
    → UnificationStep Γ ((e₀ ↦ TDataCon c σ₁ ◂ δ₁) ≟ (e₀ ↦ TDataCon c σ₂ ◂ δ₂) ∶ ExtendTel q e₀ (dataType d ds pSubst iSubst) Δe₀)
                      Γ (concatTermS σ₁ δ₁ ≟ concatTermS σ₂ δ₂ ∶ addTel Σ Δγ)
  uInjectivity' d c {rγRun = rγRun} _ refl np = UInjectivity d c {rγRun = rγRun} np
  {-# COMPILE AGDA2HS uInjectivity' #-}

  uInjectivityRec' :
    {@0 Γ : Context α}
    {@0 q : Qty}
    (rn : NameRec)
    {@0 rγRun : Singleton (recFieldScope rn)}
    (@0 recD : Record rn)
    (@0 req : recD ≡ sigRecs sig rn)
    (@0 np : isPropSort ds ≡ False)
    {@0 pSubst : TermS α (recParScope rn)}
    {@0 Δe₀ : Telescope (α ▸ e₀) rβ}
    {@0 σ₁ σ₂ : TermS α (recFieldScope rn)}
    (let rγ = recFieldScope rn
         Σ  = instRecConArgTel recD pSubst
         σe = e₀ ↦ TRecCon rn (termSrepeat rγRun) ◂ ⌈⌉
         τ₀ = extSubst (substExtScope rγRun (idSubst (singScope Γ))) σe
         τ  = subst0 (λ ψ → ψ ⇒ (α ◂▸ rγ)) (trans extScopeBind extScopeEmpty) τ₀
         Δγ = substTelescope τ Δe₀)
    → UnificationStep Γ ((e₀ ↦ TRecCon rn σ₁ ◂ δ₁) ≟ (e₀ ↦ TRecCon rn σ₂ ◂ δ₂) ∶ ExtendTel q e₀ (El ds (TRec rn pSubst)) Δe₀)
                      Γ (concatTermS σ₁ δ₁ ≟ concatTermS σ₂ δ₂ ∶ addTel Σ Δγ)
  uInjectivityRec' rn {rγRun = rγRun} _ refl np = UInjectivityRec rn {rγRun = rγRun} np
  {-# COMPILE AGDA2HS uInjectivityRec' #-}

open UnificationStepAndStop public
