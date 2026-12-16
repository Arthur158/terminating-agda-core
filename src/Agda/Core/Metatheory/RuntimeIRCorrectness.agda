{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory (Section 8C — Verified Runtime IR Correctness).
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Proves UNCONDITIONALLY that lowering optimized `λ□` (`ETerm`) into the explicit
--   STG-style lazy thunk & closure machine (`RuntimeIR`: `RTerm`, `RVal`, `REnv`, `EvalR`)
--   preserves big-step WHNF evaluation (`lowerToR-sim`), primitive literals,
--   constructors, AND arbitrary deep observable values (`ObsVal`: `Nat`, `List Nat`,
--   `Vec A n`, records — `lowerToR-preserves-obs`)!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Syntax.Signature using (Signature)
open import Agda.Core.Syntax.Erased
open import Agda.Core.Syntax.RuntimeIR
open import Agda.Core.Metatheory.ErasedCorrectness
  using ( EvalE; EvBox; EvLit; EvLam; EvCon; EvRecCon
        ; EvDefSome; EvDefNone; EvAppBeta; EvAppBox; EvAppNeut
        ; EvProjRec; EvProjBox; EvProjNeut; EvCaseBranch; EvCaseAbsurd; EvCaseBox; EvCaseNeut; EvLet
        ; _≈ES_; compESubst; substETerm-id; substETerm-comp; substETerm-ext
        ; extESubstKeep-list-comp; compESubst-cons-lift; just-inj; lookupESubst-cons-there; lookup-compESubst )
open import Agda.Core.Metatheory.ObservableCorrectness
  using ( ObsVal; OVErased; OVLit; OVCon; OVRec
        ; EvalEObs; EvalEObsList; OEErased; OELit; OECon; OERec; OENil; OECons )

module Agda.Core.Metatheory.RuntimeIRCorrectness
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y : Name
  @0 α β : Scope Name
  @0 d   : NameData
  @0 c   : NameDataCon d
  @0 cs  : RScope (NameDataCon d)
  @0 rn  : NameRec

---------------------------------------------------------------------------------------------------
                  {- Part 1: Big-Step Closure-Machine Operational Semantics (`EvalR`) -}
---------------------------------------------------------------------------------------------------

-- | Environment-passing, closure-capturing lazy big-step semantics for `RTerm`
--   (zero term-level substitution at runtime!).
data EvalR (rsig : NameIn defScope → Maybe (RTerm mempty))
  : ∀ {@0 α} → REnv α → RTerm α → RVal → Set where

  EvRBox  : ∀ {ρ : REnv α} → EvalR rsig ρ RBox RVBox
  EvRLit  : ∀ {ρ : REnv α} {l : Literal} → EvalR rsig ρ (RLit l) (RVLit l)
  EvRClos : ∀ {ρ : REnv α} {@0 x : Name} {body : RTerm (α ▸ x)}
          → EvalR rsig ρ (RClos x body) (RVClos x ρ body)
  EvRCon  : ∀ {ρ : REnv α} {d : NameData} {c : NameDataCon d} {args : List (RTerm α)}
          → EvalR rsig ρ (RCon d c args) (RVCon d c (mkThunks ρ args))
  EvRRec  : ∀ {ρ : REnv α} {rn : NameRec} {fs : List (RTerm α)}
          → EvalR rsig ρ (RRec rn fs) (RVRec rn (mkThunks ρ fs))

  EvRVar  : ∀ {ρ : REnv α} {x : NameIn α} {@0 β} {ρ' : REnv β} {r' : RTerm β} {v : RVal}
          → lookupREnv ρ x ≡ MkThunk ρ' r'
          → EvalR rsig ρ' r' v
          → EvalR rsig ρ (RVar x) v

  EvRDefSome : ∀ {ρ : REnv α} {f : NameIn defScope} {body : RTerm mempty} {v : RVal}
             → rsig f ≡ Just body
             → EvalR rsig RENil body v
             → EvalR rsig ρ (RDef f) v

  EvRDefNone : ∀ {ρ : REnv α} {f : NameIn defScope}
             → rsig f ≡ Nothing
             → EvalR rsig ρ (RDef f) RVNeut

  EvRAppBeta : ∀ {ρ : REnv α} {@0 β} {@0 x : Name} {f a : RTerm α}
                 {ρ' : REnv β} {body : RTerm (β ▸ x)} {v : RVal}
             → EvalR rsig ρ f (RVClos x ρ' body)
             → EvalR rsig (RECons (MkThunk ρ a) ρ') body v
             → EvalR rsig ρ (RApp f a) v

  EvRAppBox : ∀ {ρ : REnv α} {f a : RTerm α}
            → EvalR rsig ρ f RVBox
            → EvalR rsig ρ (RApp f a) RVBox

  EvRAppNeut : ∀ {ρ : REnv α} {f a : RTerm α} {vf : RVal}
             → EvalR rsig ρ f vf
             → EvalR rsig ρ (RApp f a) RVNeut

  EvRProjHit : ∀ {ρ : REnv α} {rn : NameRec} {u : RTerm α} {i : Index}
                 {ts : List RThunk} {@0 β} {ρ' : REnv β} {r' : RTerm β} {v : RVal}
             → EvalR rsig ρ u (RVRec rn ts)
             → listNthT i ts ≡ MkThunk ρ' r'
             → EvalR rsig ρ' r' v
             → EvalR rsig ρ (RProj rn u i) v

  EvRProjBox : ∀ {ρ : REnv α} {rn : NameRec} {u : RTerm α} {i : Index}
             → EvalR rsig ρ u RVBox
             → EvalR rsig ρ (RProj rn u i) RVBox

  EvRProjNeut : ∀ {ρ : REnv α} {rn : NameRec} {u : RTerm α} {i : Index} {vu : RVal}
              → EvalR rsig ρ u vu
              → EvalR rsig ρ (RProj rn u i) RVNeut

  EvRCaseBranch : ∀ {ρ : REnv α} {d : NameData} {c : NameDataCon d}
                    {s : RTerm α} {bs : RBranches α d (AllNameCon d)}
                    {ts : List RThunk} {@0 r : RScope Name} {sr : Singleton r}
                    {body : RTerm (α ◂▸ r)} {v : RVal}
                → EvalR rsig ρ s (RVCon d c ts)
                → lookupRBranch c bs ≡ Just (RBBranch (sing c) sr body)
                → EvalR rsig (extREnvList sr ts ρ) body v
                → EvalR rsig ρ (RCase d s bs) v

  EvRCaseAbsurd : ∀ {ρ : REnv α} {d : NameData} {c : NameDataCon d}
                    {s : RTerm α} {bs : RBranches α d (AllNameCon d)}
                    {ts : List RThunk} {@0 r : RScope Name} {sr : Singleton r}
                → EvalR rsig ρ s (RVCon d c ts)
                → lookupRBranch c bs ≡ Just (RBAbsurd (sing c) sr)
                → EvalR rsig ρ (RCase d s bs) RVBox

  EvRCaseBox : ∀ {ρ : REnv α} {d : NameData}
                 {s : RTerm α} {bs : RBranches α d (AllNameCon d)}
             → EvalR rsig ρ s RVBox
             → EvalR rsig ρ (RCase d s bs) RVBox

  EvRCaseNeut : ∀ {ρ : REnv α} {d : NameData}
                  {s : RTerm α} {bs : RBranches α d (AllNameCon d)} {vs : RVal}
              → EvalR rsig ρ s vs
              → EvalR rsig ρ (RCase d s bs) RVNeut

  EvRLet : ∀ {ρ : REnv α} {@0 x : Name} {u : RTerm α} {v : RTerm (α ▸ x)} {res : RVal}
         → EvalR rsig (RECons (MkThunk ρ u) ρ) v res
         → EvalR rsig ρ (RLet x u v) res

---------------------------------------------------------------------------------------------------
            {- Part 2: Closed `λ□` ↔ Closure-Machine Relation (`ThunkRel`, `EnvRel`, `ValRel`) -}
---------------------------------------------------------------------------------------------------

data ThunkRel : ETerm mempty → RThunk → Set
data EnvRel   : ∀ {@0 α} → ESubst α mempty → REnv α → Set

-- | A closed `λ□` term `e` matches a runtime thunk `MkThunk ρ (lowerToR e₀)` whenever
--   `e = substETerm σ e₀` for some substitution `σ` related pointwise to `ρ`.
data ThunkRel where
  MkThunkRel : ∀ {@0 α} {σ : ESubst α mempty} {ρ : REnv α} {e₀ : ETerm α}
             → EnvRel σ ρ
             → ThunkRel (substETerm σ e₀) (MkThunk ρ (lowerToR e₀))

-- | Pointwise relation between a closing `λ□` substitution `σ : ESubst α mempty`
--   and a runtime environment `ρ : REnv α`.
data EnvRel where
  ERNil  : EnvRel ESNil RENil
  ERCons : ∀ {@0 α} {@0 x : Name} {σ : ESubst α mempty} {ρ : REnv α} {u : ETerm mempty} {t : RThunk}
         → ThunkRel u t
         → EnvRel σ ρ
         → EnvRel (ESCons {x = x} σ u) (RECons {x = x} t ρ)

-- | List lifting of `ThunkRel`.
data ThunkListRel : List (ETerm mempty) → List RThunk → Set where
  TLRNil  : ThunkListRel [] []
  TLRCons : ∀ {e es t ts} → ThunkRel e t → ThunkListRel es ts → ThunkListRel (e ∷ es) (t ∷ ts)

-- | WHNF Value Relation between closed `λ□` values and `RVal` closures/heap values.
data ValRel : ETerm mempty → RVal → Set where
  VRBox  : ValRel EBox RVBox
  VRLit  : ∀ {l} → ValRel (ELit l) (RVLit l)
  VRCon  : ∀ {d c es ts} → ThunkListRel es ts → ValRel (ECon d c es) (RVCon d c ts)
  VRRec  : ∀ {rn fs ts}  → ThunkListRel fs ts → ValRel (ERecCon rn fs) (RVRec rn ts)
  VRClos : ∀ {@0 α} {@0 x : Name} {σ : ESubst α mempty} {ρ : REnv α} {body : ETerm (α ▸ x)}
         → EnvRel σ ρ
         → ValRel (ELam x (substETerm (liftBindESubst σ) body)) (RVClos x ρ (lowerToR body))
  VRDef  : ∀ {f} → ValRel (EDef f) RVNeut
  VRApp  : ∀ {u a} → ValRel (EApp u a) RVNeut
  VRProj : ∀ {rn u i} → ValRel (EProj rn u i) RVNeut
  VRCase : ∀ {d s bs} → ValRel (ECase d s bs) RVNeut

---------------------------------------------------------------------------------------------------
                                  {- Part 3: Structural Helpers -}
---------------------------------------------------------------------------------------------------

@0 emptyS : Scope Name
emptyS = mempty

-- | Structural derivation size ordering (for termination-checked well-founded recursion).
data _≤N_ : Nat → Nat → Set where
  z≤N : ∀ {n} → 0 ≤N n
  s≤N : ∀ {m n} → m ≤N n → suc m ≤N suc n

opaque
  unfolding ScopeThings RScope _≈ES_ extESubstList lookupREnv extREnvList _≈ES_ compESubst

  @0 envRel-lookup : ∀ {@0 α} {σ : ESubst α mempty} {ρ : REnv α}
                   → EnvRel σ ρ → (x : NameIn α) → ThunkRel (lookupESubst σ (proj₁ x) (proj₂ x)) (lookupREnv ρ x)
  envRel-lookup ERNil            x                              = nameInEmptyCase x
  envRel-lookup (ERCons tr _)    (⟨ _ ⟩ (Zero  ⟨ IsZero refl ⟩)) = tr
  envRel-lookup (ERCons {σ = σ} {u = u} _ rest) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) =
    transport (λ e → ThunkRel e _) (sym (lookupESubst-cons-there σ u _ (n ⟨ p ⟩)))
              (envRel-lookup rest (⟨ _ ⟩ (n ⟨ p ⟩)))

  @0 thunkListRel-mkThunks : ∀ {@0 α} {σ : ESubst α mempty} {ρ : REnv α}
                           → EnvRel σ ρ → (es : List (ETerm α))
                           → ThunkListRel (substETermList σ es) (mkThunks ρ (lowerToRList es))
  thunkListRel-mkThunks _  []       = TLRNil
  thunkListRel-mkThunks er (e ∷ es) = TLRCons (MkThunkRel er) (thunkListRel-mkThunks er es)

  @0 thunkRel-box : ThunkRel EBox (MkThunk RENil RBox)
  thunkRel-box = MkThunkRel {σ = ESNil} {ρ = RENil} {e₀ = EBox} ERNil

  @0 thunkListRel-lookup : ∀ {es ts fld} → ThunkListRel es ts → (i : Index)
                         → lookupEListIdx es i ≡ Just fld
                         → ThunkRel fld (listNthT i ts)
  thunkListRel-lookup TLRNil          _       ()
  thunkListRel-lookup (TLRCons tr _)  Zero    eq with just-inj eq
  ... | refl = tr
  thunkListRel-lookup (TLRCons _ tlr) (Suc i) eq = thunkListRel-lookup tlr i eq

  @0 envRel-extList-some :
      ∀ {@0 α} {@0 r : RScope Name} {σ : ESubst α mempty} {ρ : REnv α}
        {es : List (ETerm mempty)} {ts : List RThunk} {σ' : ESubst (mempty ◂▸ r) mempty}
      → (sr : Singleton r) → EnvRel σ ρ → ThunkListRel es ts
      → extESubstList sr ESNil es ≡ Just σ'
      → Σ[ σ0 ∈ ESubst (α ◂▸ r) mempty ]
          ( (extESubstList sr σ es ≡ Just σ0) × EnvRel σ0 (extREnvList sr ts ρ) )
  envRel-extList-some ([] ⟨ refl ⟩)             er TLRNil          eq with just-inj eq
  ... | refl = _ , (refl , er)
  envRel-extList-some ([] ⟨ refl ⟩)             _  (TLRCons _ _)   ()
  envRel-extList-some ((Erased _ ∷ _) ⟨ refl ⟩) _  TLRNil          ()
  envRel-extList-some ((Erased _ ∷ s) ⟨ refl ⟩) er (TLRCons tr tlr) eq =
    go (s ⟨ refl ⟩) (ERCons tr er) tlr _ eq
    where
      @0 go : ∀ {@0 α' γ'} {@0 r' : RScope Name} {σ₁ : ESubst α' emptyS}
                {ρ₁ : REnv α'} {es' : List (ETerm emptyS)} {ts' : List RThunk}
                {τ' : ESubst (γ' ◂▸ r') emptyS}
              → (sr' : Singleton r') → EnvRel σ₁ ρ₁ → ThunkListRel es' ts'
              → (τ : ESubst γ' emptyS) → extESubstList sr' τ es' ≡ Just τ'
              → Σ[ σ0 ∈ ESubst (α' ◂▸ r') emptyS ]
                  ( (extESubstList sr' σ₁ es' ≡ Just σ0) × EnvRel σ0 (extREnvList sr' ts' ρ₁) )
      go ([] ⟨ refl ⟩)              er' TLRNil          _ _  = _ , (refl , er')
      go ([] ⟨ refl ⟩)              _   (TLRCons _ _)   _ ()
      go ((Erased _ ∷ _) ⟨ refl ⟩)  _   TLRNil          _ ()
      go ((Erased y ∷ s') ⟨ refl ⟩) er' (TLRCons tr' tlr') τ eq' =
        go (s' ⟨ refl ⟩) (ERCons tr' er') tlr' (ESCons {x = y} τ _) eq'

  -- | Branch lookup commutes with `substEBranches` + `lowerToRBranches`!
  @0 lookupBranch-lower-branch :
      ∀ {@0 α} {d : NameData} {@0 cs : RScope (NameDataCon d)}
        (c : NameDataCon d) (σ : ESubst α mempty) (bs : EBranches α d cs)
        {@0 r : RScope Name} {sr : Singleton r} {body' : ETerm (mempty ◂▸ r)}
      → lookupEBranch c (substEBranches σ bs) ≡ Just (EBBranch (sing c) sr body')
      → Σ[ body ∈ ETerm (α ◂▸ r) ]
          ( (lookupRBranch c (lowerToRBranches bs) ≡ Just (RBBranch (sing c) sr (lowerToR body)))
          × (substETerm (extESubstKeep sr σ) body ≡ body') )
  lookupBranch-lower-branch _ _ EBsNil ()
  lookupBranch-lower-branch c σ (EBsCons (EBBranch (sing c') sr' body) rest) eq with decNamesInR c c'
  ... | False ⟨ _ ⟩ = lookupBranch-lower-branch c σ rest eq
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | refl = body , (refl , refl)
  lookupBranch-lower-branch c σ (EBsCons (EBAbsurd (sing c') _) rest) eq with decNamesInR c c'
  ... | False ⟨ _ ⟩ = lookupBranch-lower-branch c σ rest eq
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | ()

  @0 lookupBranch-lower-absurd :
      ∀ {@0 α} {d : NameData} {@0 cs : RScope (NameDataCon d)}
        (c : NameDataCon d) (σ : ESubst α mempty) (bs : EBranches α d cs)
        {sr : Singleton (dataFieldScope c)}
      → lookupEBranch c (substEBranches σ bs) ≡ Just (EBAbsurd (sing c) sr)
      → lookupRBranch c (lowerToRBranches bs) ≡ Just (RBAbsurd (sing c) sr)
  lookupBranch-lower-absurd _ _ EBsNil ()
  lookupBranch-lower-absurd c σ (EBsCons (EBBranch (sing c') _ _) rest) eq with decNamesInR c c'
  ... | False ⟨ _ ⟩ = lookupBranch-lower-absurd c σ rest eq
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | ()
  lookupBranch-lower-absurd c σ (EBsCons (EBAbsurd (sing c') sr') rest) eq with decNamesInR c c'
  ... | False ⟨ _ ⟩ = lookupBranch-lower-absurd c σ rest eq
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | refl = refl

  @0 compESubst-ESNil : ∀ {@0 α} (σ : ESubst α mempty) → compESubst ESNil σ ≈ES σ
  compESubst-ESNil σ x i =
    trans (lookup-compESubst ESNil σ x i)
      (trans (substETerm-ext (λ _ j → nameInEmptyCase (⟨ _ ⟩ j)) (lookupESubst σ x i))
             (substETerm-id (lookupESubst σ x i)))

  @0 substETop-liftBind : ∀ {@0 α} {@0 x : Name} (σ : ESubst α mempty) (u : ETerm mempty) (body : ETerm (α ▸ x))
                        → substETop u (substETerm (liftBindESubst {x = x} σ) body)
                        ≡ substETerm (ESCons {x = x} σ u) body
  substETop-liftBind {x = x} σ u body =
    trans (substETerm-comp (ESCons {x = x} (ESWk subRefl) u) (liftBindESubst {x = x} σ) body)
          (substETerm-ext (compESubst-cons-lift (ESWk subRefl) σ σ u
            (λ y i → trans (lookup-compESubst (ESWk subRefl) σ y i) (substETerm-id (lookupESubst σ y i)))) body)

  @0 lowerSig-just : ∀ {esig : NameIn defScope → Maybe (ETerm mempty)} {f : NameIn defScope} {body : ETerm mempty}
                   → esig f ≡ Just body → lowerSig esig f ≡ Just (lowerToR body)
  lowerSig-just {esig = esig} {f = f} eq with esig f
  ... | Just _  with just-inj eq
  ...   | refl = refl

  @0 lowerSig-nothing : ∀ {esig : NameIn defScope → Maybe (ETerm mempty)} {f : NameIn defScope}
                      → esig f ≡ Nothing → lowerSig esig f ≡ Nothing
  lowerSig-nothing {esig = esig} {f = f} eq with esig f
  ... | Nothing = refl

---------------------------------------------------------------------------------------------------
          {- Part 4: Unconditional Big-Step Simulation (`EvalE` → `EvalR`, 0 Assumptions!) -}
---------------------------------------------------------------------------------------------------

  @0 ≤N-refl : ∀ {n} → n ≤N n
  ≤N-refl {0}     = z≤N
  ≤N-refl {suc n} = s≤N ≤N-refl

  @0 ≤N-trans : ∀ {a b c} → a ≤N b → b ≤N c → a ≤N c
  ≤N-trans z≤N     _       = z≤N
  ≤N-trans (s≤N p) (s≤N q) = s≤N (≤N-trans p q)

  @0 ≤N-step : ∀ {a b} → a ≤N b → a ≤N suc b
  ≤N-step z≤N     = z≤N
  ≤N-step (s≤N p) = s≤N (≤N-step p)

  @0 ≤N-addL : ∀ a b → a ≤N (a + b)
  ≤N-addL 0       _ = z≤N
  ≤N-addL (suc a) b = s≤N (≤N-addL a b)

  @0 ≤N-addR : ∀ a b → b ≤N (a + b)
  ≤N-addR 0       b = ≤N-refl
  ≤N-addR (suc a) b = ≤N-step (≤N-addR a b)

  @0 evSize : ∀ {esig : NameIn defScope → Maybe (ETerm emptyS)} {e v : ETerm emptyS} → EvalE esig e v → Nat
  evSize EvBox                   = 0
  evSize EvLit                   = 0
  evSize EvLam                   = 0
  evSize EvCon                   = 0
  evSize EvRecCon                = 0
  evSize (EvDefSome _ d)         = suc (evSize d)
  evSize (EvDefNone _)           = 0
  evSize (EvLet d)               = suc (evSize d)
  evSize (EvAppBox d)            = suc (evSize d)
  evSize (EvAppBeta d1 d2)       = suc (evSize d1 + evSize d2)
  evSize (EvAppNeut d _ _)       = suc (evSize d)
  evSize (EvProjBox d)           = suc (evSize d)
  evSize (EvProjRec d1 _ d2)     = suc (evSize d1 + evSize d2)
  evSize (EvProjNeut d _ _)      = suc (evSize d)
  evSize (EvCaseBox d)           = suc (evSize d)
  evSize (EvCaseBranch d1 _ _ d2) = suc (evSize d1 + evSize d2)
  evSize (EvCaseAbsurd d _)      = suc (evSize d)
  evSize (EvCaseNeut d _ _)      = suc (evSize d)

  @0 evSize-transport : ∀ {esig : NameIn defScope → Maybe (ETerm emptyS)} {e₁ e₂ v : ETerm emptyS} (eq : e₁ ≡ e₂) (d : EvalE esig e₁ v)
                      → evSize (transport (λ t → EvalE esig t v) eq d) ≡ evSize d
  evSize-transport refl _ = refl

  @0 evR-shift-var : ∀ {rsig} {@0 α} {@0 x : Name} {t : RThunk} {ρ : REnv α} {@0 z : Name} {n : Index} {@0 p : IsNth z α n} {v : RVal}
                   → EvalR rsig ρ (RVar (⟨ z ⟩ (n ⟨ p ⟩))) v
                   → EvalR rsig (RECons {x = x} t ρ) (RVar (⟨ z ⟩ (Suc n ⟨ IsSuc p ⟩))) v
  evR-shift-var (EvRVar eq d) = EvRVar eq d

  @0 lowerToR-sim-sz :
      ∀ {esig : NameIn defScope → Maybe (ETerm emptyS)}
        (k : Nat) {@0 α} {σ : ESubst α emptyS} {ρ : REnv α} {e : ETerm α} {v : ETerm emptyS}
        (ev : EvalE esig (substETerm σ e) v)
      → evSize ev ≤N k
      → EnvRel σ ρ
      → Σ[ rv ∈ RVal ] (EvalR (lowerSig esig) ρ (lowerToR e) rv × ValRel v rv)
  lowerToR-sim-sz _ {e = EBox}          EvBox          _  _  = RVBox , (EvRBox , VRBox)
  lowerToR-sim-sz _ {e = ELit l}        EvLit          _  _  = RVLit l , (EvRLit , VRLit)
  lowerToR-sim-sz _ {e = ELam x b}      EvLam          _  er = RVClos x _ (lowerToR b) , (EvRClos , VRClos er)
  lowerToR-sim-sz _ {e = ECon d c args} EvCon          _  er = RVCon d c _ , (EvRCon , VRCon (thunkListRel-mkThunks er args))
  lowerToR-sim-sz _ {e = ERecCon rn fs} EvRecCon       _  er = RVRec rn _ , (EvRRec , VRRec (thunkListRel-mkThunks er fs))
  lowerToR-sim-sz _ {e = EVar x}        _              _  ERNil = nameInEmptyCase x
  lowerToR-sim-sz {esig = esig} k {e = EVar (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩))} ev sz (ERCons (MkThunkRel er') _) =
    let rv , (evR , vr) = lowerToR-sim-sz {esig = esig} k ev sz er'
    in rv , (EvRVar refl evR , vr)
  lowerToR-sim-sz {esig = esig} k {e = EVar (⟨ z ⟩ (Suc n ⟨ IsSuc p ⟩))} ev sz (ERCons {σ = σ} {u = u} _ rest) =
    let eqV = lookupESubst-cons-there σ u z (n ⟨ p ⟩)
        ev' = transport (λ t → EvalE esig t _) eqV ev
        sz' = transport (λ m → m ≤N k) (sym (evSize-transport eqV ev)) sz
        rv , (evR , vr) = lowerToR-sim-sz {esig = esig} k {e = EVar (⟨ z ⟩ (n ⟨ p ⟩))} ev' sz' rest
    in rv , (evR-shift-var evR , vr)
  lowerToR-sim-sz {esig = esig} (suc k) {e = EDef f} (EvDefSome {body = body} eq ev) (s≤N sz) _ =
    let eqE = sym (trans (substETerm-ext (λ _ j → nameInEmptyCase (⟨ _ ⟩ j)) body) (substETerm-id body))
        ev' = transport (λ t → EvalE esig t _) eqE ev
        sz' = transport (λ n → n ≤N k) (sym (evSize-transport eqE ev)) sz
        rv , (evR , vr) = lowerToR-sim-sz {esig = esig} k {σ = ESNil} {ρ = RENil} ev' sz' ERNil
    in rv , (EvRDefSome (lowerSig-just {esig = esig} eq) evR , vr)
  lowerToR-sim-sz {esig = esig} _ {e = EDef f} (EvDefNone eq) _ _ =
    RVNeut , (EvRDefNone (lowerSig-nothing {esig = esig} eq) , VRDef)
  lowerToR-sim-sz (suc k) {e = EApp f a} (EvAppBeta evf evb) (s≤N sz) er
    with lowerToR-sim-sz k evf (≤N-trans (≤N-addL (evSize evf) (evSize evb)) sz) er
  ... | RVClos _ _ _ , (evRf , VRClos {σ = σ'} {body = body'} er') =
    let eqE = substETop-liftBind σ' _ body'
        evb' = transport (λ t → EvalE _ t _) eqE evb
        szb' = transport (λ n → n ≤N k) (sym (evSize-transport eqE evb)) (≤N-trans (≤N-addR (evSize evf) (evSize evb)) sz)
        rv , (evRb , vr) = lowerToR-sim-sz k evb' szb' (ERCons (MkThunkRel er) er')
    in rv , (EvRAppBeta evRf evRb , vr)
  lowerToR-sim-sz (suc k) {e = EApp f a} (EvAppBox evf) (s≤N sz) er with lowerToR-sim-sz k evf sz er
  ... | RVBox , (evRf , VRBox) = RVBox , (EvRAppBox evRf , VRBox)
  lowerToR-sim-sz (suc k) {e = EApp f a} (EvAppNeut evf _ _) (s≤N sz) er with lowerToR-sim-sz k evf sz er
  ... | _ , (evRf , _) = RVNeut , (EvRAppNeut evRf , VRApp)
  lowerToR-sim-sz {esig = esig} (suc k) {ρ = ρ} {e = EProj rn u i} (EvProjRec evu eqFld evf) (s≤N sz) er
    with lowerToR-sim-sz {esig = esig} k evu (≤N-trans (≤N-addL (evSize evu) (evSize evf)) sz) er
  ... | RVRec _ ts , (evRu , VRRec tlr) =
    go (listNthT i ts) refl (thunkListRel-lookup tlr i eqFld) evf (≤N-trans (≤N-addR (evSize evu) (evSize evf)) sz)
    where
      @0 go : ∀ {fld v} (t : RThunk) → listNthT i ts ≡ t → ThunkRel fld t → (d : EvalE esig fld v) → evSize d ≤N k
            → Σ[ rv ∈ RVal ] (EvalR (lowerSig esig) ρ (RProj rn (lowerToR u) i) rv × ValRel v rv)
      go ._ eq (MkThunkRel er') ev' sz' =
        let rv , (evRf , vr) = lowerToR-sim-sz {esig = esig} k ev' sz' er'
        in rv , (EvRProjHit evRu eq evRf , vr)
  lowerToR-sim-sz (suc k) {e = EProj rn u i} (EvProjBox evu) (s≤N sz) er with lowerToR-sim-sz k evu sz er
  ... | RVBox , (evRu , VRBox) = RVBox , (EvRProjBox evRu , VRBox)
  lowerToR-sim-sz (suc k) {e = EProj rn u i} (EvProjNeut evu _ _) (s≤N sz) er with lowerToR-sim-sz k evu sz er
  ... | _ , (evRu , _) = RVNeut , (EvRProjNeut evRu , VRProj)
  lowerToR-sim-sz (suc k) {σ = σ} {e = ECase d s bs} (EvCaseBranch {c = c} {r = sr} evs lb ex evb) (s≤N sz) er
    with lowerToR-sim-sz k evs (≤N-trans (≤N-addL (evSize evs) (evSize evb)) sz) er
  ... | RVCon _ _ ts , (evRs , VRCon tlr) =
    let body , (lbR , eqBody) = lookupBranch-lower-branch c σ bs lb
        σ0 , (ex0 , er0)      = envRel-extList-some sr er tlr ex
        eqSubst = trans (cong (substETerm _) (sym eqBody))
                        (trans (substETerm-comp _ (extESubstKeep sr σ) body)
                               (substETerm-ext (extESubstKeep-list-comp sr ESNil σ σ _ _ σ0 (compESubst-ESNil σ) ex ex0) body))
        evb' = transport (λ t → EvalE _ t _) eqSubst evb
        szb' = transport (λ n → n ≤N k) (sym (evSize-transport eqSubst evb)) (≤N-trans (≤N-addR (evSize evs) (evSize evb)) sz)
        rv , (evRb , vr) = lowerToR-sim-sz k evb' szb' er0
    in rv , (EvRCaseBranch evRs lbR evRb , vr)
  lowerToR-sim-sz (suc k) {σ = σ} {e = ECase d s bs} (EvCaseAbsurd {c = c} evs lb) (s≤N sz) er
    with lowerToR-sim-sz k evs sz er
  ... | RVCon _ _ _ , (evRs , VRCon _) =
    RVBox , (EvRCaseAbsurd evRs (lookupBranch-lower-absurd c σ bs lb) , VRBox)
  lowerToR-sim-sz (suc k) {e = ECase d s bs} (EvCaseBox evs) (s≤N sz) er with lowerToR-sim-sz k evs sz er
  ... | RVBox , (evRs , VRBox) = RVBox , (EvRCaseBox evRs , VRBox)
  lowerToR-sim-sz (suc k) {e = ECase d s bs} (EvCaseNeut evs _ _) (s≤N sz) er with lowerToR-sim-sz k evs sz er
  ... | _ , (evRs , _) = RVNeut , (EvRCaseNeut evRs , VRCase)
  lowerToR-sim-sz (suc k) {σ = σ} {e = ELet x u v} (EvLet evv) (s≤N sz) er =
    let eqE = substETop-liftBind σ _ v
        evv' = transport (λ t → EvalE _ t _) eqE evv
        szv' = transport (λ n → n ≤N k) (sym (evSize-transport eqE evv)) sz
        rv , (evRv , vr) = lowerToR-sim-sz k evv' szv' (ERCons (MkThunkRel er) er)
    in rv , (EvRLet evRv , vr)

  -- | Master Theorem 1 (UNCONDITIONAL, 0 assumptions, 0 postulates):
  --   Whenever `substETerm σ e ⇓ v` under `λ□` big-step semantics `EvalE` and `EnvRel σ ρ`,
  --   the lowered Runtime IR term `lowerToR e` evaluates in the explicit closure machine
  --   `EvalR (lowerSig esig) ρ` to a runtime value `rv` satisfying `ValRel v rv`!
  @0 lowerToR-sim :
      ∀ {esig : NameIn defScope → Maybe (ETerm mempty)}
        {@0 α} {σ : ESubst α mempty} {ρ : REnv α} {e : ETerm α} {v : ETerm mempty}
      → EvalE esig (substETerm σ e) v
      → EnvRel σ ρ
      → Σ[ rv ∈ RVal ] (EvalR (lowerSig esig) ρ (lowerToR e) rv × ValRel v rv)
  lowerToR-sim ev er = lowerToR-sim-sz (evSize ev) ev ≤N-refl er

---------------------------------------------------------------------------------------------------
                 {- Part 5: Deep Observable Preservation (`EvalEObs` → `EvalRObs`) -}
---------------------------------------------------------------------------------------------------

data EvalRObs (rsig : NameIn defScope → Maybe (RTerm mempty)) : ∀ {@0 α} → REnv α → RTerm α → ObsVal → Set
data EvalRObsList (rsig : NameIn defScope → Maybe (RTerm mempty)) : List RThunk → List ObsVal → Set

data EvalRObs rsig where
  ORErased : ∀ {@0 α} {ρ : REnv α} {r : RTerm α}
           → EvalRObs rsig ρ r OVErased
  ORLit    : ∀ {@0 α} {ρ : REnv α} {r : RTerm α} {l : Literal}
           → EvalR rsig ρ r (RVLit l) → EvalRObs rsig ρ r (OVLit l)
  ORCon    : ∀ {@0 α} {ρ : REnv α} {r : RTerm α} {d : NameData} {c : NameDataCon d}
               {ts : List RThunk} {ovs : List ObsVal}
           → EvalR rsig ρ r (RVCon d c ts)
           → EvalRObsList rsig ts ovs
           → EvalRObs rsig ρ r (OVCon d c ovs)
  ORRec    : ∀ {@0 α} {ρ : REnv α} {r : RTerm α} {rn : NameRec}
               {ts : List RThunk} {ovs : List ObsVal}
           → EvalR rsig ρ r (RVRec rn ts)
           → EvalRObsList rsig ts ovs
           → EvalRObs rsig ρ r (OVRec rn ovs)

data EvalRObsList rsig where
  ORNil  : EvalRObsList rsig [] []
  ORCons : ∀ {@0 α} {ρ : REnv α} {r : RTerm α} {ov : ObsVal} {ts : List RThunk} {ovs : List ObsVal}
         → EvalRObs rsig ρ r ov
         → EvalRObsList rsig ts ovs
         → EvalRObsList rsig (MkThunk ρ r ∷ ts) (ov ∷ ovs)

opaque
  unfolding ScopeThings RScope _≈ES_

  @0 lowerToR-preserves-obs-gen :
      ∀ {esig : NameIn defScope → Maybe (ETerm mempty)}
        {@0 α} {σ : ESubst α mempty} {ρ : REnv α} {e : ETerm α} {ov : ObsVal}
      → EvalEObs esig (substETerm σ e) ov
      → EnvRel σ ρ
      → EvalRObs (lowerSig esig) ρ (lowerToR e) ov
  @0 lowerToR-preserves-obs-list :
      ∀ {esig : NameIn defScope → Maybe (ETerm mempty)}
        {es : List (ETerm mempty)} {ts : List RThunk} {ovs : List ObsVal}
      → EvalEObsList esig es ovs
      → ThunkListRel es ts
      → EvalRObsList (lowerSig esig) ts ovs

  lowerToR-preserves-obs-gen OEErased _ = ORErased
  lowerToR-preserves-obs-gen (OELit ev) er with lowerToR-sim ev er
  ... | RVLit _ , (evR , VRLit) = ORLit evR
  lowerToR-preserves-obs-gen (OECon ev obsL) er with lowerToR-sim ev er
  ... | RVCon _ _ _ , (evR , VRCon tlr) = ORCon evR (lowerToR-preserves-obs-list obsL tlr)
  lowerToR-preserves-obs-gen (OERec ev obsL) er with lowerToR-sim ev er
  ... | RVRec _ _ , (evR , VRRec tlr) = ORRec evR (lowerToR-preserves-obs-list obsL tlr)

  lowerToR-preserves-obs-list OENil             TLRNil            = ORNil
  lowerToR-preserves-obs-list (OECons obs obsL) (TLRCons (MkThunkRel er) tlr) =
    ORCons (lowerToR-preserves-obs-gen obs er) (lowerToR-preserves-obs-list obsL tlr)

  -- | Master Theorem 2 (UNCONDITIONAL Deep Observable Preservation for Closed Programs!):
  --   Any closed `λ□` program evaluating deeply to `ov` (literals, `Nat`, `List Nat`,
  --   `Vec A n`, records) evaluates to the EXACT SAME `ov` in the closure-based Runtime IR!
  @0 lowerToR-preserves-obs :
      ∀ {esig : NameIn defScope → Maybe (ETerm mempty)} {e : ETerm mempty} {ov : ObsVal}
      → EvalEObs esig e ov
      → EvalRObs (lowerSig esig) RENil (lowerToR e) ov
  lowerToR-preserves-obs {e = e} obs =
    lowerToR-preserves-obs-gen
      (transport (λ t → EvalEObs _ t _) (sym (trans (substETerm-ext (λ _ j → nameInEmptyCase (⟨ _ ⟩ j)) e) (substETerm-id e))) obs)
      ERNil
