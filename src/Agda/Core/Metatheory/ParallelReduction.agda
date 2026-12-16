{-# OPTIONS --erasure #-}

-- | Unconditional Metatheory of Parallel Reduction & Declarative Unification.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Proves the foundational Church-Rosser infrastructure on top of
--   `Rules/DeclarativeConversion.agda` and `Rules/DeclarativeUnification.agda`:
--     1. Reflexivity (`parRed-refl` across all 6 syntactic categories)
--     2. Weakening stability (`parRed-weaken`, `parRed*-weaken`)
--     3. Simultaneous parallel substitution (`parRed-subst`, `parRed*-subst`)
--     4. Unconditional substitution stability of declarative unification conflicts
--        (`declTermConflict-subst`, `declConflict-subst`) — directly resolving the
--        Review 1 §3.2 open-conflict substitution problem!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Rules.DeclarativeUnification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra

module Agda.Core.Metatheory.ParallelReduction
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z          : Name
  @0 α β γ δ        : Scope Name
  @0 rβ rγ          : RScope Name
  @0 d              : NameData
  @0 rn             : NameRec

---------------------------------------------------------------------------------------------------
                     {- Part 1: Reflexivity of Parallel Reduction -}
---------------------------------------------------------------------------------------------------

@0 parRed-refl         : (t : Term α) → t ⇒ᵖ t
@0 parRedS-refl        : (ts : TermS α rβ) → ts ⇒ᵖˢ ts
@0 parRedSort-refl     : (s : Sort α) → s ⇒ᵖˢᵒʳᵗ s
@0 parRedType-refl     : (a : Type α) → a ⇒ᵖᵀ a
@0 parRedBranch-refl   : {c : NameDataCon d} (b : Branch α c) → ParRedBranch b b
@0 parRedBranches-refl : {@0 cs : RScope (NameDataCon d)} (bs : Branches α d cs) → ParRedBranches bs bs

parRed-refl (TVar _)           = PRVar
parRed-refl (TDef _)           = PRDef
parRed-refl (TData _ ps is)    = PRData (parRedS-refl ps) (parRedS-refl is)
parRed-refl (TRec _ ps)        = PRRec (parRedS-refl ps)
parRed-refl (TDataCon _ args)  = PRDataCon (parRedS-refl args)
parRed-refl (TRecCon _ args)   = PRRecCon (parRedS-refl args)
parRed-refl (TLam _ body)      = PRLam (parRed-refl body)
parRed-refl (TApp u v)         = PRApp (parRed-refl u) (parRed-refl v)
parRed-refl (TProj u _)        = PRProj (parRed-refl u)
parRed-refl (TCase _ _ u bs m) = PRCase (parRed-refl u) (parRedBranches-refl bs) (parRedType-refl m)
parRed-refl (TPi _ _ a b)      = PRPi (parRedType-refl a) (parRedType-refl b)
parRed-refl (TSort s)          = PRSort (parRedSort-refl s)
parRed-refl TLevel             = PRLevel
parRed-refl TLZero             = PRLZero
parRed-refl (TLSuc u)          = PRLSuc (parRed-refl u)
parRed-refl (TLMax u v)        = PRLMax (parRed-refl u) (parRed-refl v)
parRed-refl (TPrimTy _)        = PRPrimTy
parRed-refl (TLit _)           = PRLit
parRed-refl (TLet _ u v)       = PRLet (parRed-refl u) (parRed-refl v)
parRed-refl (TAnn u a)         = PRAnn (parRed-refl u) (parRedType-refl a)

parRedS-refl TSNil         = PRSNil
parRedS-refl (TSCons u us) = PRSCons (parRed-refl u) (parRedS-refl us)

parRedSort-refl (STyp u)     = PRSTyp (parRed-refl u)
parRedSort-refl (SProp u)    = PRSProp (parRed-refl u)
parRedSort-refl (SSSet u)    = PRSSSet (parRed-refl u)
parRedSort-refl (SInf _)     = PRSInf
parRedSort-refl (SPropInf _) = PRSPropInf
parRedSort-refl (SSSetInf _) = PRSSSetInf

parRedType-refl (El s u) = PREl (parRedSort-refl s) (parRed-refl u)

parRedBranch-refl (BBranch _ _ b) = PRBBranch (parRed-refl b)
parRedBranch-refl (BAbsurd _ _)   = PRBAbsurd

parRedBranches-refl BsNil          = PRBsNil
parRedBranches-refl (BsCons br bs) = PRBsCons (parRedBranch-refl br) (parRedBranches-refl bs)

---------------------------------------------------------------------------------------------------
                 {- Part 2: Auxiliary Algebra for `extSubst`, `lookupBranch`, `lookupNameR` -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings _≈S_

  @0 lookupNameRinTermS-weaken
    : (p : α ⊆ β) (args : TermS α rβ) (f : NameInR rβ)
    → weakenTerm p (lookupNameRinTermS args f) ≡ lookupNameRinTermS (weakenTermS p args) f
  lookupNameRinTermS-weaken p (TSCons _ _)  (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))              = refl
  lookupNameRinTermS-weaken p (TSCons _ us) (⟨ w ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) =
    lookupNameRinTermS-weaken p us (⟨ w ⟩ (Zero ⟨ IsZeroR refl ⟩))
  lookupNameRinTermS-weaken p (TSCons _ us) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR q) ⟩))  =
    lookupNameRinTermS-weaken p us (⟨ w ⟩ (Suc n ⟨ IsSucR q ⟩))

  @0 lookupNameRinTermS-subst
    : (σ : α ⇒ β) (args : TermS α rβ) (f : NameInR rβ)
    → substTerm σ (lookupNameRinTermS args f) ≡ lookupNameRinTermS (substTermS σ args) f
  lookupNameRinTermS-subst σ (TSCons _ _)  (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))              = refl
  lookupNameRinTermS-subst σ (TSCons _ us) (⟨ w ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) =
    lookupNameRinTermS-subst σ us (⟨ w ⟩ (Zero ⟨ IsZeroR refl ⟩))
  lookupNameRinTermS-subst σ (TSCons _ us) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR q) ⟩))  =
    lookupNameRinTermS-subst σ us (⟨ w ⟩ (Suc n ⟨ IsSucR q ⟩))

  @0 lookupBranch-weaken
    : {@0 cs : RScope (NameDataCon d)} (p : α ⊆ β) (bs : Branches α d cs)
      (c : NameDataCon d) {rc : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    → lookupBranch bs c ≡ Just (rc , b)
    → lookupBranch (weakenBranches p bs) c ≡ Just (rc , weakenTerm (subExtScopeKeep rc p) b)
  lookupBranch-weaken p (BsCons (BBranch (sing c') aty u) bs) c eq with decNamesInR c' c
  lookupBranch-weaken p (BsCons (BBranch (sing c') aty u) bs) .c' refl | True ⟨ refl ⟩ = refl
  lookupBranch-weaken p (BsCons (BBranch (sing c') aty u) bs) c eq | False ⟨ _ ⟩ =
    lookupBranch-weaken p bs c eq
  lookupBranch-weaken p (BsCons (BAbsurd (sing c') _) bs) c eq with decNamesInR c' c
  lookupBranch-weaken p (BsCons (BAbsurd (sing c') _) bs) .c' () | True ⟨ refl ⟩
  lookupBranch-weaken p (BsCons (BAbsurd (sing c') _) bs) c eq | False ⟨ _ ⟩ =
    lookupBranch-weaken p bs c eq

  @0 lookupBranch-subst
    : {@0 cs : RScope (NameDataCon d)} (σ : α ⇒ β) (bs : Branches α d cs)
      (c : NameDataCon d) {rc : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    → lookupBranch bs c ≡ Just (rc , b)
    → lookupBranch (substBranches σ bs) c ≡ Just (rc , substTerm (substExtScopeKeep rc σ) b)
  lookupBranch-subst σ (BsCons (BBranch (sing c') aty u) bs) c eq with decNamesInR c' c
  lookupBranch-subst σ (BsCons (BBranch (sing c') aty u) bs) .c' refl | True ⟨ refl ⟩ = refl
  lookupBranch-subst σ (BsCons (BBranch (sing c') aty u) bs) c eq | False ⟨ _ ⟩ =
    lookupBranch-subst σ bs c eq
  lookupBranch-subst σ (BsCons (BAbsurd (sing c') _) bs) c eq with decNamesInR c' c
  lookupBranch-subst σ (BsCons (BAbsurd (sing c') _) bs) .c' () | True ⟨ refl ⟩
  lookupBranch-subst σ (BsCons (BAbsurd (sing c') _) bs) c eq | False ⟨ _ ⟩ =
    lookupBranch-subst σ bs c eq

  -- | Pointwise commutativity of `composeSubst` with `extSubst`.
  @0 composeSubst-extSubst
    : (τ : γ ⇒ α) (σ : α ⇒ β) (args : TermS α rβ)
    → composeSubst (extSubst τ args) σ ≈S extSubst (composeSubst τ σ) (substTermS σ args)
  composeSubst-extSubst τ σ TSNil w k = refl
  composeSubst-extSubst τ σ (TSCons {x = x'} u us) w k =
    composeSubst-extSubst (τ ▹ x' ↦ u) σ us w k

  -- | Pointwise commutativity of `composeSubst (liftBindSubst σ) (τ ▹ x ↦ u)`.
  @0 composeSubst-liftBind-cons
    : (σ : α ⇒ β) (τ : β ⇒ γ) (u : Term γ)
    → composeSubst (liftBindSubst {x = x} {y = x} σ) (τ ▹ x ↦ u) ≈S (composeSubst σ τ ▹ x ↦ u)
  composeSubst-liftBind-cons {x = x} σ τ u _ (Zero ⟨ IsZero refl ⟩) =
    lookup-composeSubst (liftBindSubst {x = x} {y = x} σ) (τ ▹ x ↦ u) x inHere
  composeSubst-liftBind-cons {x = x} σ τ u w (Suc n ⟨ IsSuc p ⟩) =
    trans (lookup-composeSubst (liftBindSubst {x = x} {y = x} σ) (τ ▹ x ↦ u) w (inThere (n ⟨ p ⟩)))
      (trans (cong (substTerm (τ ▹ x ↦ u))
               (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ p ⟩))
                      (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ p ⟩))))
        (trans (substTerm-cons-weaken τ u (lookupSubst σ w (n ⟨ p ⟩)))
          (sym (trans (lookupSubst-cons-there-c (composeSubst σ τ) u w (n ⟨ p ⟩))
                      (lookup-composeSubst σ τ w (n ⟨ p ⟩))))))

  @0 scons-ext : (s₁ s₂ : δ ⇒ γ) → s₁ ≈S s₂ → (t : Term γ) → (s₁ ▹ y ↦ t) ≈S (s₂ ▹ y ↦ t)
  scons-ext _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  scons-ext s₁ s₂ eq t w (Suc m ⟨ IsSuc q ⟩) =
    trans (lookupSubst-cons-there-c s₁ t w (m ⟨ q ⟩))
      (trans (eq w (m ⟨ q ⟩))
        (sym (lookupSubst-cons-there-c s₂ t w (m ⟨ q ⟩))))

  @0 extSubst-ext : (s₁ s₂ : δ ⇒ γ) → s₁ ≈S s₂ → (ts : TermS γ rγ) → extSubst s₁ ts ≈S extSubst s₂ ts
  extSubst-ext _  _  eq TSNil         = eq
  extSubst-ext s₁ s₂ eq (TSCons t ts) = extSubst-ext (s₁ ▹ _ ↦ t) (s₂ ▹ _ ↦ t) (scons-ext s₁ s₂ eq t) ts

  -- | Pointwise commutativity of `composeSubst (substExtScopeKeep rβ σ) (extSubst τ args)`.
  @0 composeSubst-extKeep-extSubst
    : (r : Singleton rβ) (σ : α ⇒ β) (τ : β ⇒ γ) (args : TermS γ rβ)
    → composeSubst (substExtScopeKeep r σ) (extSubst τ args) ≈S extSubst (composeSubst σ τ) args
  composeSubst-extKeep-extSubst (sing []) σ τ TSNil w k = refl
  composeSubst-extKeep-extSubst (sing (Erased x' ∷ rβ₀)) σ τ (TSCons {rβ = rβ₀} {x = x'} u us) w k =
    trans (composeSubst-extKeep-extSubst (sing rβ₀) (liftBindSubst σ) (τ ▹ x' ↦ u) us w k)
      (extSubst-ext _ _ (composeSubst-liftBind-cons σ τ u) us w k)

  -- | Full `extSubst` substitution commutativity:
  --   `substTerm σ (substTerm (extSubst (idSubst rα) args) b) ≡ substTerm (extSubst (idSubst rβ) (substTermS σ args)) (substTerm (substExtScopeKeep r σ) b)`.
  @0 substTerm-extSubst-comm
    : (r : Singleton rβ) (rα : Singleton α) (rβ' : Singleton β)
      (σ : α ⇒ β) (args : TermS α rβ) (b : Term (α ◂▸ rβ))
    → substTerm σ (substTerm (extSubst (idSubst rα) args) b)
    ≡ substTerm (extSubst (idSubst rβ') (substTermS σ args)) (substTerm (substExtScopeKeep r σ) b)
  substTerm-extSubst-comm r rα rβ' σ args b =
    trans (substTerm-comp (extSubst (idSubst rα) args) σ b)
      (trans (substTerm-ext {σ₁ = composeSubst (extSubst (idSubst rα) args) σ}
                            {σ₂ = extSubst (composeSubst (idSubst rα) σ) (substTermS σ args)}
                            (composeSubst-extSubst (idSubst rα) σ args) b)
        (trans (substTerm-ext {σ₁ = extSubst (composeSubst (idSubst rα) σ) (substTermS σ args)}
                              {σ₂ = extSubst (composeSubst σ (idSubst rβ')) (substTermS σ args)}
                              (extSubst-ext (composeSubst (idSubst rα) σ) (composeSubst σ (idSubst rβ'))
                                (id-comp-eq rα rβ' σ) (substTermS σ args)) b)
          (sym (trans (substTerm-comp (substExtScopeKeep r σ) (extSubst (idSubst rβ') (substTermS σ args)) b)
            (substTerm-ext {σ₁ = composeSubst (substExtScopeKeep r σ) (extSubst (idSubst rβ') (substTermS σ args))}
                           {σ₂ = extSubst (composeSubst σ (idSubst rβ')) (substTermS σ args)}
                           (composeSubst-extKeep-extSubst r σ (idSubst rβ') (substTermS σ args)) b)))))
    where
      @0 id-comp-eq
        : (rα' : Singleton α) (rβ'' : Singleton β) (σ' : α ⇒ β)
        → composeSubst (idSubst rα') σ' ≈S composeSubst σ' (idSubst rβ'')
      id-comp-eq rα' rβ'' σ' w k =
        trans (lookup-composeSubst (idSubst rα') σ' w k)
          (trans (cong (substTerm σ') (lookup-subToSubst rα' subRefl w k))
            (sym (trans (lookup-composeSubst σ' (idSubst rβ'') w k)
              (substTerm-id rβ'' (lookupSubst σ' w k)))))

  -- | Weakening commutativity with `extSubst (idSubst rα) args`.
  @0 weakenTerm-extSubst-comm
    : (r : Singleton rβ) (rα : Singleton α) (rβ' : Singleton β)
      (p : α ⊆ β) (args : TermS α rβ) (b : Term (α ◂▸ rβ))
    → weakenTerm p (substTerm (extSubst (idSubst rα) args) b)
    ≡ substTerm (extSubst (idSubst rβ') (weakenTermS p args)) (weakenTerm (subExtScopeKeep r p) b)
  weakenTerm-extSubst-comm r rα rβ' p args b =
    trans (sym (substTerm-subToSubst rα p (substTerm (extSubst (idSubst rα) args) b)))
      (trans (substTerm-extSubst-comm r rα rβ' (subToSubst rα p) args b)
        (trans (cong (λ ts → substTerm (extSubst (idSubst rβ') ts) (substTerm (substExtScopeKeep r (subToSubst rα p)) b))
                 (substTermS-subToSubst rα p args))
          (cong (substTerm (extSubst (idSubst rβ') (weakenTermS p args)))
            (substTerm-subToSubst-gen (lookup-extKeep-sub r rα p) b))))
    where
      @0 substTermS-subToSubst : (rα' : Singleton α) (p' : α ⊆ β) (ts : TermS α rγ) → substTermS (subToSubst rα' p') ts ≡ weakenTermS p' ts
      substTermS-subToSubst rα' p' ts = substTermS-subToSubst-gen (lookup-subToSubst rα' p') ts

      @0 lookup-extKeep-sub
        : (r' : Singleton rγ) (rα' : Singleton α) (p' : α ⊆ β) (@0 w : Name) (k : w ∈ (α ◂▸ rγ))
        → lookupSubst (substExtScopeKeep r' (subToSubst rα' p')) w k
        ≡ TVar (⟨ w ⟩ coerce (subExtScopeKeep r' p') k)
      lookup-extKeep-sub (sing []) rα' p' w k = lookup-subToSubst rα' p' w k
      lookup-extKeep-sub (sing (Erased x' ∷ rγ₀)) rα' p' w k =
        trans (substExtScopeKeep-ext (sing rγ₀)
                (λ where
                  _ (Zero ⟨ IsZero refl ⟩)  → sym (lookup-subToSubst (singBind rα') (subBindKeep p') x' inHere)
                  w' (Suc m ⟨ IsSuc q ⟩)    →
                    trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (subToSubst rα' p')) (TVar (⟨ x' ⟩ inHere)) w' (m ⟨ q ⟩))
                      (trans (lookupSubst-weaken-c (subBindDrop subRefl) (subToSubst rα' p') w' (m ⟨ q ⟩))
                        (trans (cong (weakenTerm (subBindDrop subRefl)) (lookup-subToSubst rα' p' w' (m ⟨ q ⟩)))
                          (sym (lookup-subToSubst (singBind rα') (subBindKeep p') w' (Suc m ⟨ IsSuc q ⟩)))))) w k)
          (lookup-extKeep-sub (sing rγ₀) (singBind rα') (subBindKeep p') w k)

  @0 substTerm-substTop-comm
    : (rα : Singleton α) (rβ' : Singleton β) (σ : α ⇒ β) (u : Term α) (b : Term (α ▸ x))
    → substTerm σ (substTerm (idSubst rα ▹ x ↦ u) b)
    ≡ substTerm (idSubst rβ' ▹ x ↦ substTerm σ u) (substTerm (liftBindSubst σ) b)
  substTerm-substTop-comm {x = x} rα rβ' σ u b =
    substTerm-extSubst-comm (sing (Erased x ∷ [])) rα rβ' σ (TSCons {x = x} u TSNil) b

  @0 weakenTerm-substTop-comm
    : (rα : Singleton α) (rβ' : Singleton β) (p : α ⊆ β) (u : Term α) (b : Term (α ▸ x))
    → weakenTerm p (substTerm (idSubst rα ▹ x ↦ u) b)
    ≡ substTerm (idSubst rβ' ▹ x ↦ weakenTerm p u) (weakenTerm (subBindKeep p) b)
  weakenTerm-substTop-comm {x = x} rα rβ' p u b =
    weakenTerm-extSubst-comm (sing (Erased x ∷ [])) rα rβ' p (TSCons {x = x} u TSNil) b

---------------------------------------------------------------------------------------------------
                     {- Part 3: Weakening Stability of Parallel Reduction -}
---------------------------------------------------------------------------------------------------

@0 parRed-weaken         : {u v : Term α} (p : α ⊆ β) → Singleton β → u ⇒ᵖ v → weakenTerm p u ⇒ᵖ weakenTerm p v
@0 parRedS-weaken        : {us vs : TermS α rβ} (p : α ⊆ β) → Singleton β → us ⇒ᵖˢ vs → weakenTermS p us ⇒ᵖˢ weakenTermS p vs
@0 parRedSort-weaken     : {k l : Sort α} (p : α ⊆ β) → Singleton β → k ⇒ᵖˢᵒʳᵗ l → weakenSort p k ⇒ᵖˢᵒʳᵗ weakenSort p l
@0 parRedType-weaken     : {a b : Type α} (p : α ⊆ β) → Singleton β → a ⇒ᵖᵀ b → weakenType p a ⇒ᵖᵀ weakenType p b
@0 parRedBranch-weaken   : {c : NameDataCon d} {b b' : Branch α c} (p : α ⊆ β) → Singleton β
                         → ParRedBranch b b' → ParRedBranch (weakenBranch p b) (weakenBranch p b')
@0 parRedBranches-weaken : {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} (p : α ⊆ β) → Singleton β
                         → ParRedBranches bs bs' → ParRedBranches (weakenBranches p bs) (weakenBranches p bs')

parRed-weaken p rβ' PRVar               = PRVar
parRed-weaken p rβ' PRDef               = PRDef
parRed-weaken p rβ' (PRData rps ris)    = PRData (parRedS-weaken p rβ' rps) (parRedS-weaken p rβ' ris)
parRed-weaken p rβ' (PRRec rps)         = PRRec (parRedS-weaken p rβ' rps)
parRed-weaken p rβ' (PRDataCon rargs)   = PRDataCon (parRedS-weaken p rβ' rargs)
parRed-weaken p rβ' (PRRecCon rargs)    = PRRecCon (parRedS-weaken p rβ' rargs)
parRed-weaken p rβ' (PRLam rb)          = PRLam (parRed-weaken (subBindKeep p) (singBind rβ') rb)
parRed-weaken p rβ' (PRApp ru rv)       = PRApp (parRed-weaken p rβ' ru) (parRed-weaken p rβ' rv)
parRed-weaken p rβ' (PRProj ru)         = PRProj (parRed-weaken p rβ' ru)
parRed-weaken p rβ' (PRCase {r = rix} ru rbs rm) =
  PRCase (parRed-weaken p rβ' ru)
         (parRedBranches-weaken p rβ' rbs)
         (parRedType-weaken (subBindKeep (subExtScopeKeep rix p)) (singBind (singExtScope rβ' rix)) rm)
parRed-weaken p rβ' (PRPi ra rb)        = PRPi (parRedType-weaken p rβ' ra) (parRedType-weaken (subBindKeep p) (singBind rβ') rb)
parRed-weaken p rβ' (PRSort rs)         = PRSort (parRedSort-weaken p rβ' rs)
parRed-weaken p rβ' PRLevel             = PRLevel
parRed-weaken p rβ' PRLZero             = PRLZero
parRed-weaken p rβ' (PRLSuc ru)         = PRLSuc (parRed-weaken p rβ' ru)
parRed-weaken p rβ' (PRLMax ru rv)      = PRLMax (parRed-weaken p rβ' ru) (parRed-weaken p rβ' rv)
parRed-weaken p rβ' PRPrimTy            = PRPrimTy
parRed-weaken p rβ' PRLit               = PRLit
parRed-weaken p rβ' (PRLet ru rv)       = PRLet (parRed-weaken p rβ' ru) (parRed-weaken (subBindKeep p) (singBind rβ') rv)
parRed-weaken p rβ' (PRAnn ru ra)       = PRAnn (parRed-weaken p rβ' ru) (parRedType-weaken p rβ' ra)
parRed-weaken p rβ' (PRBeta {rα = rα} {body' = b'} {arg' = a'} rb ra) =
  subst0 (λ t → TApp (TLam _ _) _ ⇒ᵖ t)
    (sym (weakenTerm-substTop-comm rα rβ' p a' b'))
    (PRBeta {rα = rβ'} (parRed-weaken (subBindKeep p) (singBind rβ') rb) (parRed-weaken p rβ' ra))
parRed-weaken p rβ' (PRZeta {rα = rα} {u' = u'} {body' = b'} ru rb) =
  subst0 (λ t → TLet _ _ _ ⇒ᵖ t)
    (sym (weakenTerm-substTop-comm rα rβ' p u' b'))
    (PRZeta {rα = rβ'} (parRed-weaken p rβ' ru) (parRed-weaken (subBindKeep p) (singBind rβ') rb))
parRed-weaken p rβ' (PRDelta {body = body} eq) =
  subst0 (λ t → TDef _ ⇒ᵖ t)
    (sym (trans (weakenTerm-comp subEmpty p body) (weakenTerm-cong (λ k → inEmptyCase k) body)))
    (PRDelta eq)
parRed-weaken p rβ' (PRCaseBeta {rα = rα} {c = c} {args' = args'} {bs = bs} {rc = rc} {bBody' = b'} eq rargs rb) =
  subst0 (λ t → TCase _ _ (TDataCon c _) (weakenBranches p bs) _ ⇒ᵖ t)
    (sym (weakenTerm-extSubst-comm rc rα rβ' p args' b'))
    (PRCaseBeta {rα = rβ'} (lookupBranch-weaken p bs c eq)
      (parRedS-weaken p rβ' rargs)
      (parRed-weaken (subExtScopeKeep rc p) (singExtScope rβ' rc) rb))
parRed-weaken p rβ' (PRProjBeta {args' = args'} {f = f} rargs) =
  subst0 (λ t → TProj (TRecCon _ _) f ⇒ᵖ t)
    (sym (lookupNameRinTermS-weaken p args' f))
    (PRProjBeta (parRedS-weaken p rβ' rargs))
parRed-weaken p rβ' (PRAnnDrop ru)      = PRAnnDrop (parRed-weaken p rβ' ru)

parRedS-weaken p rβ' PRSNil           = PRSNil
parRedS-weaken p rβ' (PRSCons ru rus) = PRSCons (parRed-weaken p rβ' ru) (parRedS-weaken p rβ' rus)

parRedSort-weaken p rβ' (PRSTyp ru)  = PRSTyp (parRed-weaken p rβ' ru)
parRedSort-weaken p rβ' (PRSProp ru) = PRSProp (parRed-weaken p rβ' ru)
parRedSort-weaken p rβ' (PRSSSet ru) = PRSSSet (parRed-weaken p rβ' ru)
parRedSort-weaken p rβ' PRSInf       = PRSInf
parRedSort-weaken p rβ' PRSPropInf   = PRSPropInf
parRedSort-weaken p rβ' PRSSSetInf   = PRSSSetInf

parRedType-weaken p rβ' (PREl rs ru) = PREl (parRedSort-weaken p rβ' rs) (parRed-weaken p rβ' ru)

parRedBranch-weaken p rβ' (PRBBranch {rf = rf} rb) =
  PRBBranch (parRed-weaken (subExtScopeKeep rf p) (singExtScope rβ' rf) rb)
parRedBranch-weaken p rβ' PRBAbsurd = PRBAbsurd

parRedBranches-weaken p rβ' PRBsNil            = PRBsNil
parRedBranches-weaken p rβ' (PRBsCons rbr rbs) =
  PRBsCons (parRedBranch-weaken p rβ' rbr) (parRedBranches-weaken p rβ' rbs)

@0 parRed*-weaken : {u v : Term α} (p : α ⊆ β) → Singleton β → u ⇒ᵖ* v → weakenTerm p u ⇒ᵖ* weakenTerm p v
parRed*-weaken p rβ' PR*Refl       = PR*Refl
parRed*-weaken p rβ' (PR*Step r q) = PR*Step (parRed-weaken p rβ' r) (parRed*-weaken p rβ' q)

---------------------------------------------------------------------------------------------------
                 {- Part 4: Simultaneous Parallel Substitution (`parRed-subst`) -}
---------------------------------------------------------------------------------------------------

-- | Pointwise parallel reduction between two substitutions `σ₁, σ₂ : α ⇒ β`.
ParSubst : {@0 α β : Scope Name} → @0 (α ⇒ β) → @0 (α ⇒ β) → Set
ParSubst {α = α} σ₁ σ₂ = ∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ₁ w k ⇒ᵖ lookupSubst σ₂ w k

@0 parSubst-refl : (σ : α ⇒ β) → ParSubst σ σ
parSubst-refl σ w k = parRed-refl (lookupSubst σ w k)

opaque
  unfolding ScopeThings _≈S_

  @0 parSubst-liftBind
    : (σ₁ σ₂ : α ⇒ β) → Singleton β → ParSubst σ₁ σ₂
    → ParSubst (liftBindSubst {x = x} {y = x} σ₁) (liftBindSubst {x = x} {y = x} σ₂)
  parSubst-liftBind _ _ rβ' ps _ (Zero ⟨ IsZero refl ⟩) = PRVar
  parSubst-liftBind {x = x} σ₁ σ₂ rβ' ps w (Suc n ⟨ IsSuc q ⟩) =
    subst0 (λ t → t ⇒ᵖ _)
      (sym (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ₁) (TVar (⟨ x ⟩ inHere)) w (n ⟨ q ⟩))
                  (lookupSubst-weaken-c (subBindDrop subRefl) σ₁ w (n ⟨ q ⟩))))
      (subst0 (λ t → _ ⇒ᵖ t)
        (sym (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ₂) (TVar (⟨ x ⟩ inHere)) w (n ⟨ q ⟩))
                    (lookupSubst-weaken-c (subBindDrop subRefl) σ₂ w (n ⟨ q ⟩))))
        (parRed-weaken (subBindDrop subRefl) (singBind rβ') (ps w (n ⟨ q ⟩))))

  @0 parSubst-extKeep
    : (r : Singleton rβ) (σ₁ σ₂ : α ⇒ β) → Singleton β → ParSubst σ₁ σ₂
    → ParSubst (substExtScopeKeep r σ₁) (substExtScopeKeep r σ₂)
  parSubst-extKeep (sing [])              _  _  rβ' ps = ps
  parSubst-extKeep (sing (Erased _ ∷ r₀)) σ₁ σ₂ rβ' ps =
    parSubst-extKeep (sing r₀) (liftBindSubst σ₁) (liftBindSubst σ₂) (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps)

-- | Fundamental Simultaneous Parallel Substitution Lemma (100% unconditional!):
--   If `u ⇒ᵖ v` and `ParSubst σ₁ σ₂`, then `substTerm σ₁ u ⇒ᵖ substTerm σ₂ v`!
@0 parRed-subst         : {u v : Term α} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → u ⇒ᵖ v → substTerm σ₁ u ⇒ᵖ substTerm σ₂ v
@0 parRedS-subst        : {us vs : TermS α rβ} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → us ⇒ᵖˢ vs → substTermS σ₁ us ⇒ᵖˢ substTermS σ₂ vs
@0 parRedSort-subst     : {k l : Sort α} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → k ⇒ᵖˢᵒʳᵗ l → substSort σ₁ k ⇒ᵖˢᵒʳᵗ substSort σ₂ l
@0 parRedType-subst     : {a b : Type α} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → a ⇒ᵖᵀ b → substType σ₁ a ⇒ᵖᵀ substType σ₂ b
@0 parRedBranch-subst   : {c : NameDataCon d} {b b' : Branch α c} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → ParRedBranch b b' → ParRedBranch (substBranch σ₁ b) (substBranch σ₂ b')
@0 parRedBranches-subst : {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} {σ₁ σ₂ : α ⇒ β} → Singleton β → ParSubst σ₁ σ₂
                        → ParRedBranches bs bs' → ParRedBranches (substBranches σ₁ bs) (substBranches σ₂ bs')

parRed-subst rβ' ps (PRVar {x = x'} {p = p}) = ps x' p
parRed-subst rβ' ps PRDef                    = PRDef
parRed-subst rβ' ps (PRData rps ris)         = PRData (parRedS-subst rβ' ps rps) (parRedS-subst rβ' ps ris)
parRed-subst rβ' ps (PRRec rps)              = PRRec (parRedS-subst rβ' ps rps)
parRed-subst rβ' ps (PRDataCon rargs)        = PRDataCon (parRedS-subst rβ' ps rargs)
parRed-subst rβ' ps (PRRecCon rargs)         = PRRecCon (parRedS-subst rβ' ps rargs)
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRLam rb) =
  PRLam (parRed-subst (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps) rb)
parRed-subst rβ' ps (PRApp ru rv) = PRApp (parRed-subst rβ' ps ru) (parRed-subst rβ' ps rv)
parRed-subst rβ' ps (PRProj ru)   = PRProj (parRed-subst rβ' ps ru)
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRCase {r = rix} ru rbs rm) =
  PRCase (parRed-subst rβ' ps ru)
         (parRedBranches-subst rβ' ps rbs)
         (parRedType-subst (singBind (singExtScope rβ' rix))
           (parSubst-liftBind (substExtScopeKeep rix σ₁) (substExtScopeKeep rix σ₂)
             (singExtScope rβ' rix) (parSubst-extKeep rix σ₁ σ₂ rβ' ps)) rm)
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRPi ra rb) =
  PRPi (parRedType-subst rβ' ps ra) (parRedType-subst (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps) rb)
parRed-subst rβ' ps (PRSort rs)              = PRSort (parRedSort-subst rβ' ps rs)
parRed-subst rβ' ps PRLevel                  = PRLevel
parRed-subst rβ' ps PRLZero                  = PRLZero
parRed-subst rβ' ps (PRLSuc ru)              = PRLSuc (parRed-subst rβ' ps ru)
parRed-subst rβ' ps (PRLMax ru rv)           = PRLMax (parRed-subst rβ' ps ru) (parRed-subst rβ' ps rv)
parRed-subst rβ' ps PRPrimTy                 = PRPrimTy
parRed-subst rβ' ps PRLit                    = PRLit
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRLet ru rv) =
  PRLet (parRed-subst rβ' ps ru) (parRed-subst (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps) rv)
parRed-subst rβ' ps (PRAnn ru ra)            = PRAnn (parRed-subst rβ' ps ru) (parRedType-subst rβ' ps ra)
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRBeta {rα = rα} {body' = b'} {arg' = a'} rb ra) =
  subst0 (λ t → TApp (TLam _ _) _ ⇒ᵖ t)
    (sym (substTerm-substTop-comm rα rβ' σ₂ a' b'))
    (PRBeta {rα = rβ'} (parRed-subst (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps) rb) (parRed-subst rβ' ps ra))
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRZeta {rα = rα} {u' = u'} {body' = b'} ru rb) =
  subst0 (λ t → TLet _ _ _ ⇒ᵖ t)
    (sym (substTerm-substTop-comm rα rβ' σ₂ u' b'))
    (PRZeta {rα = rβ'} (parRed-subst rβ' ps ru) (parRed-subst (singBind rβ') (parSubst-liftBind σ₁ σ₂ rβ' ps) rb))
parRed-subst {σ₂ = σ₂} rβ' ps (PRDelta {body = body} eq) =
  subst0 (λ t → TDef _ ⇒ᵖ t)
    (sym (trans (substTerm-weaken-gen {τ = subToSubst (singScope CtxEmpty) subEmpty} (λ _ k → inEmptyCase k) body)
                (substTerm-subToSubst (singScope CtxEmpty) subEmpty body)))
    (PRDelta eq)
parRed-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRCaseBeta {rα = rα} {c = c} {args' = args'} {bs = bs} {rc = rc} {bBody' = b'} eq rargs rb) =
  subst0 (λ t → TCase _ _ (TDataCon c _) (substBranches σ₁ bs) _ ⇒ᵖ t)
    (sym (substTerm-extSubst-comm rc rα rβ' σ₂ args' b'))
    (PRCaseBeta {rα = rβ'} (lookupBranch-subst σ₁ bs c eq)
      (parRedS-subst rβ' ps rargs)
      (parRed-subst (singExtScope rβ' rc) (parSubst-extKeep rc σ₁ σ₂ rβ' ps) rb))
parRed-subst {σ₂ = σ₂} rβ' ps (PRProjBeta {args' = args'} {f = f} rargs) =
  subst0 (λ t → TProj (TRecCon _ _) f ⇒ᵖ t)
    (sym (lookupNameRinTermS-subst σ₂ args' f))
    (PRProjBeta (parRedS-subst rβ' ps rargs))
parRed-subst rβ' ps (PRAnnDrop ru) = PRAnnDrop (parRed-subst rβ' ps ru)

parRedS-subst rβ' ps PRSNil           = PRSNil
parRedS-subst rβ' ps (PRSCons ru rus) = PRSCons (parRed-subst rβ' ps ru) (parRedS-subst rβ' ps rus)

parRedSort-subst rβ' ps (PRSTyp ru)  = PRSTyp (parRed-subst rβ' ps ru)
parRedSort-subst rβ' ps (PRSProp ru) = PRSProp (parRed-subst rβ' ps ru)
parRedSort-subst rβ' ps (PRSSSet ru) = PRSSSet (parRed-subst rβ' ps ru)
parRedSort-subst rβ' ps PRSInf       = PRSInf
parRedSort-subst rβ' ps PRSPropInf   = PRSPropInf
parRedSort-subst rβ' ps PRSSSetInf   = PRSSSetInf

parRedType-subst rβ' ps (PREl rs ru) = PREl (parRedSort-subst rβ' ps rs) (parRed-subst rβ' ps ru)

parRedBranch-subst {σ₁ = σ₁} {σ₂ = σ₂} rβ' ps (PRBBranch {rf = rf} rb) =
  PRBBranch (parRed-subst (singExtScope rβ' rf) (parSubst-extKeep rf σ₁ σ₂ rβ' ps) rb)
parRedBranch-subst rβ' ps PRBAbsurd = PRBAbsurd

parRedBranches-subst rβ' ps PRBsNil            = PRBsNil
parRedBranches-subst rβ' ps (PRBsCons rbr rbs) =
  PRBsCons (parRedBranch-subst rβ' ps rbr) (parRedBranches-subst rβ' ps rbs)

-- | Multi-step parallel reduction is unconditionally closed under arbitrary substitution!
@0 parRed*-subst : {u v : Term α} (σ : α ⇒ β) → Singleton β → u ⇒ᵖ* v → substTerm σ u ⇒ᵖ* substTerm σ v
parRed*-subst σ rβ' PR*Refl       = PR*Refl
parRed*-subst σ rβ' (PR*Step r q) = PR*Step (parRed-subst rβ' (parSubst-refl σ) r) (parRed*-subst σ rβ' q)

---------------------------------------------------------------------------------------------------
      {- Part 5: Unconditional Substitution Stability of Declarative Unification Conflicts -}
---------------------------------------------------------------------------------------------------

-- | Review 1 §3.2 payoff: Declarative unification conflicts (`DeclConflict`) are
--   100% UNCONDITIONALLY closed under arbitrary simultaneous substitution!
--   (Zero `USolL`/`USolR` variable-preservation obstructions, zero assumptions!)
@0 declTermConflict-subst
  : {u v : Term α} (σ : α ⇒ β) → Singleton β
  → DeclTermConflict u v → DeclTermConflict (substTerm σ u) (substTerm σ v)
declTermConflict-subst σ rβ' (DTCCon r₁ r₂ neq) =
  DTCCon (parRed*-subst σ rβ' r₁) (parRed*-subst σ rβ' r₂) neq
declTermConflict-subst σ rβ' (DTCLit r₁ r₂ neq) =
  DTCLit (parRed*-subst σ rβ' r₁) (parRed*-subst σ rβ' r₂) neq

@0 declConflict-subst
  : {us vs : TermS α rβ} (σ : α ⇒ β) → Singleton β
  → DeclConflict us vs → DeclConflict (substTermS σ us) (substTermS σ vs)
declConflict-subst σ rβ' (DCHere c)        = DCHere (declTermConflict-subst σ rβ' c)
declConflict-subst σ rβ' (DCThere c)       = DCThere (declConflict-subst σ rβ' c)
declConflict-subst σ rβ' (DCInj r₁ r₂ c)   =
  DCInj (parRed*-subst σ rβ' r₁) (parRed*-subst σ rβ' r₂) (declConflict-subst σ rβ' c)

---------------------------------------------------------------------------------------------------
   {- Part 6: Takahashi Complete Development, Diamond Property & Church-Rosser Confluence! -}
---------------------------------------------------------------------------------------------------

-- | Auxiliary lemmas for `PRCaseBeta` and `PRProjBeta` in Takahashi's triangle proof.
opaque
  unfolding ScopeThings

  @0 lookupNameRinTermS-parRed
    : {args args' : TermS α rβ} → args ⇒ᵖˢ args' → (f : NameInR rβ)
    → lookupNameRinTermS args f ⇒ᵖ lookupNameRinTermS args' f
  lookupNameRinTermS-parRed (PRSCons ru _)   (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩))              = ru
  lookupNameRinTermS-parRed (PRSCons _  rus) (⟨ w ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) =
    lookupNameRinTermS-parRed rus (⟨ w ⟩ (Zero ⟨ IsZeroR refl ⟩))
  lookupNameRinTermS-parRed (PRSCons _  rus) (⟨ w ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR q) ⟩))  =
    lookupNameRinTermS-parRed rus (⟨ w ⟩ (Suc n ⟨ IsSucR q ⟩))

  @0 lookupBranch-parRedBranches
    : {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs}
      (rbs : ParRedBranches bs bs') (c : NameDataCon d)
      {rc : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
    → lookupBranch bs c ≡ Just (rc , b)
    → Σ[ b' ∈ Term (α ◂▸ dataFieldScope c) ]
        (lookupBranch bs' c ≡ Just (rc , b') × (b ⇒ᵖ b'))
  lookupBranch-parRedBranches (PRBsCons (PRBBranch {sc = sing c'} rb) rbs) c eq with decNamesInR c' c
  lookupBranch-parRedBranches (PRBsCons (PRBBranch {sc = sing c'} rb) rbs) .c' refl | True ⟨ refl ⟩ = _ , (refl , rb)
  lookupBranch-parRedBranches (PRBsCons (PRBBranch {sc = sing c'} _)  rbs) c eq   | False ⟨ _ ⟩   =
    lookupBranch-parRedBranches rbs c eq
  lookupBranch-parRedBranches (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) c eq with decNamesInR c' c
  lookupBranch-parRedBranches (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) .c' () | True ⟨ refl ⟩
  lookupBranch-parRedBranches (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) c eq | False ⟨ _ ⟩ =
    lookupBranch-parRedBranches rbs c eq

  @0 lookupBranch-parRedBranches-rev
    : {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs}
      (rbs : ParRedBranches bs bs') (c : NameDataCon d)
      {rc : Singleton (dataFieldScope c)} {b' : Term (α ◂▸ dataFieldScope c)}
    → lookupBranch bs' c ≡ Just (rc , b')
    → Σ[ b ∈ Term (α ◂▸ dataFieldScope c) ]
        (lookupBranch bs c ≡ Just (rc , b) × (b ⇒ᵖ b'))
  lookupBranch-parRedBranches-rev (PRBsCons (PRBBranch {sc = sing c'} rb) rbs) c eq with decNamesInR c' c
  lookupBranch-parRedBranches-rev (PRBsCons (PRBBranch {sc = sing c'} rb) rbs) .c' refl | True ⟨ refl ⟩ = _ , (refl , rb)
  lookupBranch-parRedBranches-rev (PRBsCons (PRBBranch {sc = sing c'} _)  rbs) c eq   | False ⟨ _ ⟩   =
    lookupBranch-parRedBranches-rev rbs c eq
  lookupBranch-parRedBranches-rev (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) c eq with decNamesInR c' c
  lookupBranch-parRedBranches-rev (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) .c' () | True ⟨ refl ⟩
  lookupBranch-parRedBranches-rev (PRBsCons (PRBAbsurd {sc = sing c'}) rbs) c eq | False ⟨ _ ⟩ =
    lookupBranch-parRedBranches-rev rbs c eq

  @0 parSubst-cons
    : (σ₁ σ₂ : α ⇒ β) {u₁ u₂ : Term β}
    → ParSubst σ₁ σ₂ → u₁ ⇒ᵖ u₂
    → ParSubst (σ₁ ▹ x ↦ u₁) (σ₂ ▹ x ↦ u₂)
  parSubst-cons _ _ _ ru _ (Zero ⟨ IsZero refl ⟩) = ru
  parSubst-cons σ₁ σ₂ {u₁ = u₁} {u₂ = u₂} ps _ w (Suc n ⟨ IsSuc q ⟩) =
    subst0 (λ t → t ⇒ᵖ _) (sym (lookupSubst-cons-there-c σ₁ u₁ w (n ⟨ q ⟩)))
      (subst0 (λ t → _ ⇒ᵖ t) (sym (lookupSubst-cons-there-c σ₂ u₂ w (n ⟨ q ⟩)))
        (ps w (n ⟨ q ⟩)))

  @0 parSubst-extSubst
    : (σ₁ σ₂ : γ ⇒ α) {args₁ args₂ : TermS α rβ}
    → ParSubst σ₁ σ₂ → args₁ ⇒ᵖˢ args₂
    → ParSubst (extSubst σ₁ args₁) (extSubst σ₂ args₂)
  parSubst-extSubst _  _  ps PRSNil           = ps
  parSubst-extSubst σ₁ σ₂ ps (PRSCons ru rus) =
    parSubst-extSubst (σ₁ ▹ _ ↦ _) (σ₂ ▹ _ ↦ _) (parSubst-cons σ₁ σ₂ ps ru) rus

-- | Takahashi's Complete Development (`completeDev`): simultaneously contracts
--   EVERY visible β/ζ/δ/ι/π/`TAnn` redex in one structural pass!
@0 completeDev         : Singleton α → Term α → Term α
@0 completeDevS        : Singleton α → TermS α rβ → TermS α rβ
@0 completeDevSort     : Singleton α → Sort α → Sort α
@0 completeDevType     : Singleton α → Type α → Type α
@0 completeDevBranch   : {c : NameDataCon d} → Singleton α → Branch α c → Branch α c
@0 completeDevBranches : {@0 cs : RScope (NameDataCon d)} → Singleton α → Branches α d cs → Branches α d cs

completeDev rα (TVar v)           = TVar v
completeDev rα (TDef f)           with getBody sig f
... | Just body = weakenTerm subEmpty body
... | Nothing   = TDef f
completeDev rα (TData d ps is)    = TData d (completeDevS rα ps) (completeDevS rα is)
completeDev rα (TRec rn ps)       = TRec rn (completeDevS rα ps)
completeDev rα (TDataCon c args)  = TDataCon c (completeDevS rα args)
completeDev rα (TRecCon rn args)  = TRecCon rn (completeDevS rα args)
completeDev rα (TLam x body)      = TLam x (completeDev (singBind rα) body)
completeDev rα (TApp (TLam x body) arg) =
  substTerm (idSubst rα ▹ x ↦ completeDev rα arg) (completeDev (singBind rα) body)
completeDev rα (TApp u v)         = TApp (completeDev rα u) (completeDev rα v)
completeDev rα (TProj {rn = rn} (TRecCon rn' args) f) with decNamesIn rn' rn
... | True  ⟨ refl ⟩ = lookupNameRinTermS (completeDevS rα args) f
... | False ⟨ _ ⟩    = TProj {rn = rn} (TRecCon rn' (completeDevS rα args)) f
completeDev rα (TProj u f)        = TProj (completeDev rα u) f
completeDev rα (TCase d r (TDataCon {d = d'} c args) bs m) with decNamesIn d' d
... | True ⟨ refl ⟩ with lookupBranch (completeDevBranches rα bs) c
...   | Just (_ , bBody') = substTerm (extSubst (idSubst rα) (completeDevS rα args)) bBody'
...   | Nothing           = TCase d r (TDataCon c (completeDevS rα args))
                                      (completeDevBranches rα bs)
                                      (completeDevType (singBind (singExtScope rα r)) m)
completeDev rα (TCase d r (TDataCon {d = d'} c args) bs m)
    | False ⟨ _ ⟩ = TCase d r (TDataCon c (completeDevS rα args))
                              (completeDevBranches rα bs)
                              (completeDevType (singBind (singExtScope rα r)) m)
completeDev rα (TCase d r u bs m) =
  TCase d r (completeDev rα u) (completeDevBranches rα bs) (completeDevType (singBind (singExtScope rα r)) m)
completeDev rα (TPi q x a b)      = TPi q x (completeDevType rα a) (completeDevType (singBind rα) b)
completeDev rα (TSort s)          = TSort (completeDevSort rα s)
completeDev rα TLevel             = TLevel
completeDev rα TLZero             = TLZero
completeDev rα (TLSuc u)          = TLSuc (completeDev rα u)
completeDev rα (TLMax u v)        = TLMax (completeDev rα u) (completeDev rα v)
completeDev rα (TPrimTy pt)       = TPrimTy pt
completeDev rα (TLit lit)         = TLit lit
completeDev rα (TLet x u body)    =
  substTerm (idSubst rα ▹ x ↦ completeDev rα u) (completeDev (singBind rα) body)
completeDev rα (TAnn u _)         = completeDev rα u

completeDevS rα TSNil         = TSNil
completeDevS rα (TSCons u us) = TSCons (completeDev rα u) (completeDevS rα us)

completeDevSort rα (STyp u)     = STyp (completeDev rα u)
completeDevSort rα (SProp u)    = SProp (completeDev rα u)
completeDevSort rα (SSSet u)    = SSSet (completeDev rα u)
completeDevSort rα (SInf n)     = SInf n
completeDevSort rα (SPropInf n) = SPropInf n
completeDevSort rα (SSSetInf n) = SSSetInf n

completeDevType rα (El s u) = El (completeDevSort rα s) (completeDev rα u)

completeDevBranch rα (BBranch sc rf b) = BBranch sc rf (completeDev (singExtScope rα rf) b)
completeDevBranch rα (BAbsurd sc rf)   = BAbsurd sc rf

completeDevBranches rα BsNil          = BsNil
completeDevBranches rα (BsCons br bs) = BsCons (completeDevBranch rα br) (completeDevBranches rα bs)

private
  @0 ⊥-elim : ∀ {A : Set} → ⊥ → A
  ⊥-elim ()

-- | Helper: `decNamesIn x x` always returns `True ⟨ refl ⟩`.
@0 decNamesIn-refl : {@0 γ : Scope Name} (x : NameIn γ) → decNamesIn x x ≡ True ⟨ refl ⟩
decNamesIn-refl x with decNamesIn x x
... | True  ⟨ refl ⟩ = refl
... | False ⟨ neq ⟩  = ⊥-elim (neq refl)

@0 lookupBranch-completeDevBranches
  : {@0 cs : RScope (NameDataCon d)} (rα : Singleton α) (bs : Branches α d cs) (c : NameDataCon d)
    {rc : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)}
  → lookupBranch bs c ≡ Just (rc , b)
  → lookupBranch (completeDevBranches rα bs) c ≡ Just (rc , completeDev (singExtScope rα rc) b)
lookupBranch-completeDevBranches rα (BsCons (BBranch (sing c') aty u) bs) c eq with decNamesInR c' c
lookupBranch-completeDevBranches rα (BsCons (BBranch (sing c') aty u) bs) .c' refl | True ⟨ refl ⟩ = refl
lookupBranch-completeDevBranches rα (BsCons (BBranch (sing c') aty u) bs) c eq | False ⟨ _ ⟩ =
  lookupBranch-completeDevBranches rα bs c eq
lookupBranch-completeDevBranches rα (BsCons (BAbsurd (sing c') _) bs) c eq with decNamesInR c' c
lookupBranch-completeDevBranches rα (BsCons (BAbsurd (sing c') _) bs) .c' () | True ⟨ refl ⟩
lookupBranch-completeDevBranches rα (BsCons (BAbsurd (sing c') _) bs) c eq | False ⟨ _ ⟩ =
  lookupBranch-completeDevBranches rα bs c eq

-- | Takahashi's Triangle Theorem (100% UNCONDITIONAL — ZERO ASSUMPTIONS!):
--   For EVERY `u ⇒ᵖ v`, we have `v ⇒ᵖ completeDev rα u`!
@0 parRed-triangle         : (rα : Singleton α) {u v : Term α} → u ⇒ᵖ v → v ⇒ᵖ completeDev rα u
@0 parRedS-triangle        : (rα : Singleton α) {us vs : TermS α rβ} → us ⇒ᵖˢ vs → vs ⇒ᵖˢ completeDevS rα us
@0 parRedSort-triangle     : (rα : Singleton α) {k l : Sort α} → k ⇒ᵖˢᵒʳᵗ l → l ⇒ᵖˢᵒʳᵗ completeDevSort rα k
@0 parRedType-triangle     : (rα : Singleton α) {a b : Type α} → a ⇒ᵖᵀ b → b ⇒ᵖᵀ completeDevType rα a
@0 parRedBranch-triangle   : (rα : Singleton α) {c : NameDataCon d} {b b' : Branch α c}
                           → ParRedBranch b b' → ParRedBranch b' (completeDevBranch rα b)
@0 parRedBranches-triangle : (rα : Singleton α) {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs}
                           → ParRedBranches bs bs' → ParRedBranches bs' (completeDevBranches rα bs)

parRed-triangle rα PRVar = PRVar
parRed-triangle rα (PRDef {f = f}) with getBody sig f in eq
... | Just body = PRDelta eq
... | Nothing   = PRDef
parRed-triangle rα (PRDelta {f = f} {body = body} eq) with getBody sig f
... | Just body' =
  subst0 (λ t → weakenTerm subEmpty body ⇒ᵖ weakenTerm subEmpty t)
    (justInj (sym eq))
    (parRed-refl (weakenTerm subEmpty body))
  where
    @0 justInj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
    justInj refl = refl
... | Nothing = ⊥-elim (justNeqNothing (sym eq))
  where
    @0 justNeqNothing : ∀ {A : Set} {a : A} → Just a ≡ Nothing → ⊥
    justNeqNothing ()
parRed-triangle rα (PRData rps ris)  = PRData (parRedS-triangle rα rps) (parRedS-triangle rα ris)
parRed-triangle rα (PRRec rps)       = PRRec (parRedS-triangle rα rps)
parRed-triangle rα (PRDataCon rargs) = PRDataCon (parRedS-triangle rα rargs)
parRed-triangle rα (PRRecCon rargs)  = PRRecCon (parRedS-triangle rα rargs)
parRed-triangle rα (PRLam rb)        = PRLam (parRed-triangle (singBind rα) rb)
-- `TApp` cases: redex `(TLam x b) arg` vs non-lambda head
parRed-triangle rα (PRApp (PRLam rb) rv) =
  PRBeta {rα = rα} (parRed-triangle (singBind rα) rb) (parRed-triangle rα rv)
parRed-triangle rα (PRBeta {rα = rα'} {body' = b'} {arg' = a'} rb rv) =
  subst0 (λ t → t ⇒ᵖ _)
    (cong (λ s → substTerm (s ▹ _ ↦ a') b') (idSubst-irrel rα rα'))
    (parRed-subst rα (parSubst-cons (idSubst rα) (idSubst rα) (parSubst-refl (idSubst rα)) (parRed-triangle rα rv))
      (parRed-triangle (singBind rα) rb))
  where
    @0 idSubst-irrel : (r₁ r₂ : Singleton α) → idSubst r₁ ≡ idSubst r₂
    idSubst-irrel (sing _) (sing _) = refl
parRed-triangle rα (PRApp ru@(PRVar)         rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRDef)         rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRData _ _)    rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRRec _)       rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRDataCon _)   rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRRecCon _)    rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRApp _ _)     rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRProj _)      rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRCase _ _ _)  rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRPi _ _)      rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRSort _)      rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@PRLevel         rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@PRLZero         rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRLSuc _)      rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRLMax _ _)    rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@PRPrimTy        rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@PRLit           rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRLet _ _)     rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRAnn _ _)     rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRBeta _ _)    rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRZeta _ _)    rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRDelta _)     rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRCaseBeta _ _ _) rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRProjBeta _)  rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα (PRApp ru@(PRAnnDrop _)   rv) = PRApp (parRed-triangle rα ru) (parRed-triangle rα rv)
-- `TProj` cases: redex `TRecCon rn' args` vs non-`TRecCon` head
parRed-triangle rα (PRProj {rn = rn} (PRRecCon {rn = rn'} rargs)) with decNamesIn rn' rn
... | True  ⟨ refl ⟩ = PRProjBeta (parRedS-triangle rα rargs)
... | False ⟨ _ ⟩    = PRProj (PRRecCon (parRedS-triangle rα rargs))
parRed-triangle rα (PRProjBeta {rn = rn} {f = f} rargs) with decNamesIn rn rn in eq
... | True  ⟨ refl ⟩ = lookupNameRinTermS-parRed (parRedS-triangle rα rargs) f
... | False ⟨ neq ⟩  = ⊥-elim (neq refl)
parRed-triangle rα (PRProj ru@(PRVar))           = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRDef))           = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRData _ _))      = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRRec _))         = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRDataCon _))     = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRLam _))         = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRApp _ _))       = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRProj _))        = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRCase _ _ _))    = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRPi _ _))        = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRSort _))        = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@PRLevel)           = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@PRLZero)           = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRLSuc _))        = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRLMax _ _))      = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@PRPrimTy)          = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@PRLit)             = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRLet _ _))       = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRAnn _ _))       = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRBeta _ _))      = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRZeta _ _))      = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRDelta _))       = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRCaseBeta _ _ _)) = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRProjBeta _))    = PRProj (parRed-triangle rα ru)
parRed-triangle rα (PRProj ru@(PRAnnDrop _))     = PRProj (parRed-triangle rα ru)
-- `TCase` cases: redex `TDataCon c args` vs non-`TDataCon` scrutinee
parRed-triangle rα (PRCase {d = d} {r = rix} {bs = bs} (PRDataCon {d = d'} {c = c} rargs) rbs rm) with decNamesIn d' d
... | True ⟨ refl ⟩ with lookupBranch (completeDevBranches rα bs) c in eqCD
...   | Just (rc , bCD) =
        let (b' , (eq' , rb')) = lookupBranch-parRedBranches-rev (parRedBranches-triangle rα rbs) c eqCD
        in  PRCaseBeta {rα = rα} eq' (parRedS-triangle rα rargs) rb'
...   | Nothing =
        PRCase (PRDataCon (parRedS-triangle rα rargs))
               (parRedBranches-triangle rα rbs)
               (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {d = d} {r = rix} (PRDataCon {d = d'} rargs) rbs rm)
    | False ⟨ _ ⟩ =
        PRCase (PRDataCon (parRedS-triangle rα rargs))
               (parRedBranches-triangle rα rbs)
               (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCaseBeta {rα = rα'} {d = d} {c = c} {args = args} {args' = args'} {bs = bs} {rc = rc} {bBody = bBody} {bBody' = bBody''} eq rargs rb) with decNamesIn d d
... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
... | True  ⟨ refl ⟩ with lookupBranch (completeDevBranches rα bs) c in eq'
...   | Nothing = ⊥-elim (justNeqNothing' (trans (sym (lookupBranch-completeDevBranches rα bs c eq)) eq'))
        where
          @0 justNeqNothing' : ∀ {A : Set} {a : A} → Just a ≡ Nothing → ⊥
          justNeqNothing' ()
...   | Just (rc' , bBodyCD) =
        let eqPair : (rc , completeDev (singExtScope rα rc) bBody) ≡ (rc' , bBodyCD)
            eqPair = justInj' (trans (sym (lookupBranch-completeDevBranches rα bs c eq)) eq')
        in go eqPair
        where
          @0 justInj' : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
          justInj' refl = refl
          @0 idSubst-irrel' : (r₁ r₂ : Singleton α) → idSubst r₁ ≡ idSubst r₂
          idSubst-irrel' (sing _) (sing _) = refl
          @0 go : (rc , completeDev (singExtScope rα rc) bBody) ≡ (rc' , bBodyCD)
                → substTerm (extSubst (idSubst rα') args') bBody''
                  ⇒ᵖ substTerm (extSubst (idSubst rα) (completeDevS rα args)) bBodyCD
          go refl =
            subst0 (λ t → t ⇒ᵖ substTerm (extSubst (idSubst rα) (completeDevS rα args)) (completeDev (singExtScope rα rc) bBody))
              (cong (λ s → substTerm (extSubst s args') bBody'') (idSubst-irrel' rα rα'))
              (parRed-subst rα (parSubst-extSubst (idSubst rα) (idSubst rα) (parSubst-refl (idSubst rα)) (parRedS-triangle rα rargs))
                (parRed-triangle (singExtScope rα rc) rb))
parRed-triangle rα (PRCase {r = rix} ru@(PRVar)           rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRDef)           rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRData _ _)      rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRRec _)         rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRRecCon _)      rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRLam _)         rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRApp _ _)       rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRProj _)        rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRCase _ _ _)    rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRPi _ _)        rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRSort _)        rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@PRLevel           rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@PRLZero           rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRLSuc _)        rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRLMax _ _)      rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@PRPrimTy          rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@PRLit             rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRLet _ _)       rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRAnn _ _)       rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRBeta _ _)      rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRZeta _ _)      rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRDelta _)       rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRCaseBeta _ _ _) rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRProjBeta _)    rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
parRed-triangle rα (PRCase {r = rix} ru@(PRAnnDrop _)     rbs rm) = PRCase (parRed-triangle rα ru) (parRedBranches-triangle rα rbs) (parRedType-triangle (singBind (singExtScope rα rix)) rm)
-- Remaining constructors
parRed-triangle rα (PRPi ra rb)    = PRPi (parRedType-triangle rα ra) (parRedType-triangle (singBind rα) rb)
parRed-triangle rα (PRSort rs)     = PRSort (parRedSort-triangle rα rs)
parRed-triangle rα PRLevel         = PRLevel
parRed-triangle rα PRLZero         = PRLZero
parRed-triangle rα (PRLSuc ru)     = PRLSuc (parRed-triangle rα ru)
parRed-triangle rα (PRLMax ru rv)  = PRLMax (parRed-triangle rα ru) (parRed-triangle rα rv)
parRed-triangle rα PRPrimTy        = PRPrimTy
parRed-triangle rα PRLit           = PRLit
parRed-triangle rα (PRLet ru rb)   = PRZeta {rα = rα} (parRed-triangle rα ru) (parRed-triangle (singBind rα) rb)
parRed-triangle rα (PRZeta {rα = rα'} {u' = u'} {body' = b'} ru rb) =
  subst0 (λ t → t ⇒ᵖ _)
    (cong (λ s → substTerm (s ▹ _ ↦ u') b') (idSubst-irrel'' rα rα'))
    (parRed-subst rα (parSubst-cons (idSubst rα) (idSubst rα) (parSubst-refl (idSubst rα)) (parRed-triangle rα ru))
      (parRed-triangle (singBind rα) rb))
  where
    @0 idSubst-irrel'' : (r₁ r₂ : Singleton α) → idSubst r₁ ≡ idSubst r₂
    idSubst-irrel'' (sing _) (sing _) = refl
parRed-triangle rα (PRAnn ru _)    = PRAnnDrop (parRed-triangle rα ru)
parRed-triangle rα (PRAnnDrop ru)  = parRed-triangle rα ru

parRedS-triangle rα PRSNil           = PRSNil
parRedS-triangle rα (PRSCons ru rus) = PRSCons (parRed-triangle rα ru) (parRedS-triangle rα rus)

parRedSort-triangle rα (PRSTyp ru)  = PRSTyp (parRed-triangle rα ru)
parRedSort-triangle rα (PRSProp ru) = PRSProp (parRed-triangle rα ru)
parRedSort-triangle rα (PRSSSet ru) = PRSSSet (parRed-triangle rα ru)
parRedSort-triangle rα PRSInf       = PRSInf
parRedSort-triangle rα PRSPropInf   = PRSPropInf
parRedSort-triangle rα PRSSSetInf   = PRSSSetInf

parRedType-triangle rα (PREl rs ru) = PREl (parRedSort-triangle rα rs) (parRed-triangle rα ru)

parRedBranch-triangle rα (PRBBranch {rf = rf} rb) = PRBBranch (parRed-triangle (singExtScope rα rf) rb)
parRedBranch-triangle rα PRBAbsurd                = PRBAbsurd

parRedBranches-triangle rα PRBsNil            = PRBsNil
parRedBranches-triangle rα (PRBsCons rbr rbs) =
  PRBsCons (parRedBranch-triangle rα rbr) (parRedBranches-triangle rα rbs)

-- | Diamond Property for Single-Step Parallel Reduction (100% UNCONDITIONAL!):
@0 parRed-diamond
  : (rα : Singleton α) {u v₁ v₂ : Term α}
  → u ⇒ᵖ v₁ → u ⇒ᵖ v₂
  → Σ[ w ∈ Term α ] ((v₁ ⇒ᵖ w) × (v₂ ⇒ᵖ w))
parRed-diamond rα {u = u} r₁ r₂ = completeDev rα u , (parRed-triangle rα r₁ , parRed-triangle rα r₂)

-- | Strip Lemma: `u ⇒ᵖ v₁` and `u ⇒ᵖ* v₂` join via `v₁ ⇒ᵖ* w` and `v₂ ⇒ᵖ w`.
@0 parRed-strip
  : (rα : Singleton α) {u v₁ v₂ : Term α}
  → u ⇒ᵖ v₁ → u ⇒ᵖ* v₂
  → Σ[ w ∈ Term α ] ((v₁ ⇒ᵖ* w) × (v₂ ⇒ᵖ w))
parRed-strip rα r₁ PR*Refl = _ , (PR*Refl , r₁)
parRed-strip rα r₁ (PR*Step r₂ q) =
  let (w₁ , (p₁ , p₂)) = parRed-diamond rα r₁ r₂
      (w₂ , (q₁ , q₂)) = parRed-strip rα p₂ q
  in  w₂ , (PR*Step p₁ q₁ , q₂)

-- | CHURCH-ROSSER CONFLUENCE FOR FULL AGDA CORE (100% UNCONDITIONAL, ZERO POSTULATES!):
--   If `u ⇒ᵖ* v₁` and `u ⇒ᵖ* v₂`, then there exists a common reduct `w` with
--   `v₁ ⇒ᵖ* w` and `v₂ ⇒ᵖ* w`!
@0 parRed*-confluence
  : (rα : Singleton α) {u v₁ v₂ : Term α}
  → u ⇒ᵖ* v₁ → u ⇒ᵖ* v₂
  → Σ[ w ∈ Term α ] ((v₁ ⇒ᵖ* w) × (v₂ ⇒ᵖ* w))
parRed*-confluence rα PR*Refl       q₂ = _ , (q₂ , PR*Refl)
parRed*-confluence rα (PR*Step r₁ q₁) q₂ =
  let (w₁ , (p₁ , p₂)) = parRed-strip rα r₁ q₂
      (w₂ , (s₁ , s₂)) = parRed*-confluence rα q₁ p₁
  in  w₂ , (s₁ , PR*Step p₂ s₂)

---------------------------------------------------------------------------------------------------
     {- Part 7: Immediate Church-Rosser Corollaries (Head Preservation & Conflict Soundness!) -}
---------------------------------------------------------------------------------------------------

-- | `ParRed*` preserves `TDataCon` heads.
@0 parRed*-datacon
  : {d : NameData} {c : NameDataCon d} {args : TermS α (dataFieldScope c)} {w : Term α}
  → TDataCon {d = d} c args ⇒ᵖ* w
  → Σ[ args' ∈ TermS α (dataFieldScope c) ] (w ≡ TDataCon {d = d} c args')
parRed*-datacon PR*Refl                     = _ , refl
parRed*-datacon (PR*Step (PRDataCon _) q)   = parRed*-datacon q

-- | `ParRed*` preserves `TLit` heads.
@0 parRed*-lit : {lit : Literal} {w : Term α} → TLit lit ⇒ᵖ* w → w ≡ TLit lit
parRed*-lit PR*Refl            = refl
parRed*-lit (PR*Step PRLit q)  = parRed*-lit q

-- | `ParRed*` preserves `TPi` heads & quantities!
@0 parRed*-pi
  : {q : Qty} {a : Type α} {b : Type (α ▸ x)} {w : Term α}
  → TPi q x a b ⇒ᵖ* w
  → Σ[ a' ∈ Type α ] Σ[ b' ∈ Type (α ▸ x) ] (w ≡ TPi q x a' b')
parRed*-pi PR*Refl                   = _ , (_ , refl)
parRed*-pi (PR*Step (PRPi _ _) q)    = parRed*-pi q

-- | UNCONDITIONAL SOUNDNESS OF DECLARATIVE CONFLICTS (`DeclTermConflict`):
--   If `u` and `v` have a `DeclTermConflict`, they CANNOT be joinable under `ParRed*`!
@0 declTermConflict-not-joinable
  : (rα : Singleton α) {u v w : Term α}
  → DeclTermConflict u v → u ⇒ᵖ* w → v ⇒ᵖ* w → ⊥
declTermConflict-not-joinable rα (DTCCon r₁ r₂ neq) pw₁ pw₂ =
  let (w₁ , (p₁ , q₁)) = parRed*-confluence rα r₁ pw₁
      (w₂ , (p₂ , q₂)) = parRed*-confluence rα r₂ pw₂
      (w₃ , (s₁ , s₂)) = parRed*-confluence rα q₁ q₂
      (_ , eq₁)        = parRed*-datacon (parRed*-trans p₁ s₁)
      (_ , eq₂)        = parRed*-datacon (parRed*-trans p₂ s₂)
  in  neq (conInj (trans (sym eq₁) eq₂))
  where
    @0 conInj : ∀ {d : NameData} {c₁ c₂ : NameDataCon d} {as₁ : TermS α (dataFieldScope c₁)} {as₂ : TermS α (dataFieldScope c₂)}
              → TDataCon {d = d} c₁ as₁ ≡ TDataCon {d = d} c₂ as₂ → c₁ ≡ c₂
    conInj refl = refl
declTermConflict-not-joinable rα (DTCLit r₁ r₂ neq) pw₁ pw₂ =
  let (w₁ , (p₁ , q₁)) = parRed*-confluence rα r₁ pw₁
      (w₂ , (p₂ , q₂)) = parRed*-confluence rα r₂ pw₂
      (w₃ , (s₁ , s₂)) = parRed*-confluence rα q₁ q₂
      eq₁              = parRed*-lit (parRed*-trans p₁ s₁)
      eq₂              = parRed*-lit (parRed*-trans p₂ s₂)
  in  neq (litInj (trans (sym eq₁) eq₂))
  where
    @0 litInj : ∀ {l₁ l₂ : Literal} → TLit {α = α} l₁ ≡ TLit l₂ → l₁ ≡ l₂
    litInj refl = refl
