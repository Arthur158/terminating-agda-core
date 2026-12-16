
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax

-- TODO: Split in two files: rules and checkers

module Agda.Core.Reduce
  {{@0 globals : Globals}}
  {{@0 sig : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x      : Name
  @0 α β γ  : Scope Name
  @0 rγ     : RScope Name
  @0 u v w  : Term α
  @0 d      : NameData

data Environment : (@0 α β : Scope Name) → Set where
  EnvNil  : Environment α α
  EnvCons : Environment α β → (@0 x : Name) → Term β → Environment α  (β ▸ x)

{-# COMPILE AGDA2HS Environment #-}

syntax EnvCons e x v = e , x ↦ v

envToSub : Environment α β → Sub α β
envToSub EnvNil      = subRefl
envToSub (e , x ↦ _) = subBindDrop (envToSub e)

{-# COMPILE AGDA2HS envToSub #-}

envToLets : Environment α γ → Term γ → Term α
envToLets EnvNil        v = v
envToLets (env , x ↦ u) v = envToLets env (TLet x u v)

{-# COMPILE AGDA2HS envToLets #-}

envToSubst : Singleton α → Environment α β → β ⇒ α
envToSubst r EnvNil = idSubst r
envToSubst r (env , x ↦ v) =
  let s = envToSubst r env
  in  s ▹ x ↦ (subst s v)

{-# COMPILE AGDA2HS envToSubst #-}

data Frame (@0 α : Scope Name) : Set where
  FApp  : (u : Term α) → Frame α
  FProj : {rn : NameRec} (x : NameProj rn) → Frame α
  FCase : (d : NameData) (r : Singleton (dataIxScope d))
          (bs : Branches α d (AllNameCon d)) (m : Type (α ◂▸ dataIxScope d ▸ x)) → Frame α

{-# COMPILE AGDA2HS Frame #-}

unFrame : Frame α → Term α → Term α
unFrame (FApp v) u = TApp u v
unFrame (FProj f) u = TProj u f
unFrame (FCase d r bs m) u = TCase d r u bs m

{-# COMPILE AGDA2HS unFrame #-}

weakenFrame : α ⊆ β → Frame α → Frame β
weakenFrame s (FApp u) = FApp (weaken s u)
weakenFrame s (FProj f) = FProj f
weakenFrame s (FCase d r bs m) =
  FCase d r
    (weaken s bs)
    (weaken (subBindKeep (subExtScopeKeep r s)) m)

{-# COMPILE AGDA2HS weakenFrame #-}

Stack : (@0 α : Scope Name) → Set
Stack α = List (Frame α)

{-# COMPILE AGDA2HS Stack #-}

unStack : Stack α → Term α → Term α
unStack [] u = u
unStack (f ∷ fs) u = unStack fs (unFrame f u)

{-# COMPILE AGDA2HS unStack #-}

weakenStack : α ⊆ β → Stack α → Stack β
weakenStack s [] = []
weakenStack s (f ∷ fs) = weakenFrame s f ∷ weakenStack s fs

{-# COMPILE AGDA2HS weakenStack #-}

record State (@0 α : Scope Name) : Set where
  pattern; no-eta-equality
  constructor MkState
  field
    @0 {fullScope}  : Scope Name
    env : Environment α fullScope
    focus : Term fullScope
    stack : Stack fullScope

open State public

{-# COMPILE AGDA2HS State #-}

makeState : Term α → State α
makeState {α = α} v = MkState (EnvNil {α = α}) v []

{-# COMPILE AGDA2HS makeState #-}

unState : Singleton α → State α → Term α
unState r (MkState e v s) = subst (envToSubst r e) (unStack s v)

{-# COMPILE AGDA2HS unState #-}

lookupBranch : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → (c : NameDataCon d)
             → Maybe ( Singleton (dataFieldScope c)
                     × Term (α ◂▸ dataFieldScope c))
lookupBranch BsNil c = Nothing
lookupBranch {d = d} (BsCons (BBranch (sing c') aty u) bs) c =
    ifDec (decNamesInR c' c)
      (λ where {{refl}} → Just (aty , u))
      (lookupBranch bs c)
lookupBranch {d = d} (BsCons (BAbsurd (sing c') _) bs) c =
    ifDec (decNamesInR c' c)
      (λ where {{refl}} → Nothing)
      (lookupBranch bs c)

{-# COMPILE AGDA2HS lookupBranch #-}

opaque
  unfolding extScope
  extendEnvironmentAux : Singleton rγ → TermS β rγ → Environment α β → Environment α (β ◂▸ rγ)
  extendEnvironmentAux r ⌈⌉ e = e
  extendEnvironmentAux (sing (Erased x ∷ rγ₀)) (TSCons {rβ = rγ₀} {x = x} v vs) e =
    extendEnvironmentAux (sing rγ₀) (weaken (subBindDrop subRefl) vs) (e , x ↦ v)
  {-# COMPILE AGDA2HS extendEnvironmentAux #-}

  extendEnvironment : TermS β rγ → Environment α β → Environment α (β ◂▸ rγ)
  extendEnvironment vs e = extendEnvironmentAux (singTermS vs) vs e
  {-# COMPILE AGDA2HS extendEnvironment #-}

lookupEnvironment : Environment α β → x ∈ β → Either (x ∈ α) (Term β)
lookupEnvironment EnvNil      p = Left p
lookupEnvironment (e , x ↦ v) p = inBindCase p
  (λ p → mapRight (weaken (subBindDrop subRefl)) (lookupEnvironment e p))
  (λ _ → Right (weaken (subBindDrop subRefl) v))
{-# COMPILE AGDA2HS lookupEnvironment #-}

stepVarLet : Environment α β → Stack β → Maybe (Term α) → Maybe (State α)
stepVarLet _ _ Nothing  = Nothing
stepVarLet e s (Just v) = Just (MkState e (weaken (envToSub e) v) s)
{-# COMPILE AGDA2HS stepVarLet #-}

stepVarEnv : (Γ : Context α) → Environment α β → Stack β → Either (x ∈ α) (Term β) → Maybe (State α)
stepVarEnv ctx e s (Left p') = stepVarLet e s (lookupLet ctx p')
stepVarEnv _   e s (Right v) = Just (MkState e v s)
{-# COMPILE AGDA2HS stepVarEnv #-}

stepDefBody : Environment α β → Stack β → Maybe (Term mempty) → Maybe (State α)
stepDefBody _ _ Nothing  = Nothing
stepDefBody e s (Just v) = Just (MkState e (weaken subEmpty v) s)
{-# COMPILE AGDA2HS stepDefBody #-}

stepCaseBranch : {@0 c : NameDataCon d}
               → Environment α β → TermS β (dataFieldScope c) → Stack β
               → Maybe (Singleton (dataFieldScope c) × Term (β ◂▸ dataFieldScope c))
               → Maybe (State α)
stepCaseBranch _ _  _ Nothing        = Nothing
stepCaseBranch e vs s (Just (r , v)) =
  Just (MkState (extendEnvironment vs e) v (weakenStack (subExtScope r subRefl) s))
{-# COMPILE AGDA2HS stepCaseBranch #-}

stepCaseDec : {@0 d' d : NameData} (c : NameDataCon d')
            → Environment α β → TermS β (dataFieldScope c) → Branches β d (AllNameCon d) → Stack β
            → Dec (d' ≡ d) → Maybe (State α)
stepCaseDec c e vs bs s (True  ⟨ refl ⟩) = stepCaseBranch e vs s (lookupBranch bs c)
stepCaseDec _ _ _  _  _ (False ⟨ _ ⟩)    = Nothing
{-# COMPILE AGDA2HS stepCaseDec #-}

stepProjDec : {@0 rn' rn : NameRec}
            → Environment α β → TermS β (recFieldScope rn') → NameProj rn → Stack β
            → Dec (rn' ≡ rn) → Maybe (State α)
stepProjDec e args f s (True  ⟨ refl ⟩) = Just (MkState e (lookupNameRinTermS args f) s)
stepProjDec _ _    _ _ (False ⟨ _ ⟩)    = Nothing
{-# COMPILE AGDA2HS stepProjDec #-}

step : (Γ : Context α) (rsig : Singleton sig) (s : State α) → Maybe (State α)
step ctx rsig (MkState e (TVar (⟨ x ⟩ p)) s) = stepVarEnv ctx e s (lookupEnvironment e p)
step ctx rsig (MkState e (TApp v w) s) = Just (MkState e v (FApp w ∷ s))
step ctx rsig (MkState e (TProj recTerm nameProj) s) = Just (MkState e recTerm (FProj nameProj ∷ s))
step ctx rsig (MkState e (TCase d r v bs m) s) = Just (MkState e v (FCase d r bs m ∷ s))
step ctx rsig (MkState e (TLam x v) (FApp w ∷ s)) =
  Just (MkState
    (e , x ↦ w)
    v
    (weakenStack (subBindDrop subRefl) s))
step ctx rsig (MkState e (TLet x v w) s) =
  Just (MkState
    (e , x ↦ v)
    w
    (weakenStack (subBindDrop subRefl) s))
step ctx (sing sig) (MkState e (TDef d) s) = stepDefBody e s (getBody sig d)
step ctx rsig (MkState e (TDataCon {d = d'} c vs) (FCase d r bs _ ∷ s)) =
  stepCaseDec c e vs bs s (decNamesIn d' d)
step ctx rsig (MkState e (TRecCon rn' args) (FProj {rn = rn} f ∷ s)) =
  stepProjDec e args f s (decNamesIn rn' rn)
step ctx rsig (MkState e (TRecCon rn args) s) = Nothing 
step ctx rsig (MkState e (TData d ps is) s) = Nothing
step ctx rsig (MkState e (TRec rn pars) s) = Nothing
step ctx rsig (MkState e (TDataCon c vs) (FProj f ∷ s)) = Nothing
step ctx rsig (MkState e (TDataCon c x) s) = Nothing
step ctx rsig (MkState e (TLam x v) s) = Nothing
step ctx rsig (MkState e (TPi _ x a b) s) = Nothing
step ctx rsig (MkState e (TSort n) s) = Nothing
step ctx rsig (MkState e TLevel s) = Nothing
step ctx rsig (MkState e TLZero s) = Nothing
step ctx rsig (MkState e (TLSuc l) s) = Nothing
step ctx rsig (MkState e (TLMax l1 l2) s) = Nothing
step ctx rsig (MkState e (TPrimTy _) s) = Nothing
step ctx rsig (MkState e (TLit _) s) = Nothing
step ctx rsig (MkState e (TAnn u t) s) = Just (MkState e u s) -- TODO preserve annotations on non-inferrable terms

{-# COMPILE AGDA2HS step #-}

reduceState : (Γ : Context α)
            → (rsig : Singleton sig) (s : State α) → {{Fuel}} → Maybe (Term α)
reduceStep  : (Γ : Context α)
            → (rsig : Singleton sig) (s : State α) → Maybe (State α) → {{Fuel}} → Maybe (Term α)

reduceState _   _    _ {{None}}        = Nothing
reduceState ctx rsig s {{More {{fl}}}} = reduceStep ctx rsig s (step ctx rsig s) {{fl}}

reduceStep ctx rsig _ (Just s') {{fl}} = reduceState ctx rsig s' {{fl}}
reduceStep ctx _    s Nothing          = Just (unState (singScope ctx) s)

{-# COMPILE AGDA2HS reduceState #-}
{-# COMPILE AGDA2HS reduceStep #-}

reduce : (Γ : Context α)
       → (rsig : Singleton sig) (v : Term α) → {{Fuel}} → Maybe (Term α)
reduce ctx rsig v = reduceState ctx rsig (makeState v)
{-# COMPILE AGDA2HS reduce #-}

reduceClosed : (rsig : Singleton sig) (v : Term mempty) → {{Fuel}} → Maybe (Term mempty)
reduceClosed = reduce CtxEmpty

{-# COMPILE AGDA2HS reduceClosed #-}

ReducesTo : (@0 Γ : Context α) (v w : Term α) → Set
ReducesTo Γ v w = Σ0[ rsig ∈ Singleton sig ] ∃[ f ∈ Fuel ] reduce Γ rsig v {{f}} ≡ Just w

reduceAppView : ∀ {@0 Γ : Context α} (s : Term α)
               → ∃[ t ∈ Term α ]                        ReducesTo Γ s t
               → ∃[ (t , vs) ∈ Term α × List (Term α) ] ReducesTo Γ s (applys t vs)
reduceAppView {Γ = Γ} s (v ⟨ p ⟩) =
  (unApps v) ⟨ subst0 (λ t → ReducesTo Γ s t) (sym $ unAppsView v) p ⟩

{-# COMPILE AGDA2HS reduceAppView #-}
