{-# OPTIONS --erasure #-}

-- WARNING: ObligationAudit.coreMetaHyp-refuted proves CoreMetaHyp → ⊥
-- for every signature. Keep the interfaces visible to track dependencies
-- while rebuilding conversion and branch typing. See docs/metatheory-status.md.
--
-- | Formal Metatheory Assumption Inventory & Erasure Specification Audit (Iteration 21).
--
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`.
--   This module serves two purposes:
--     1. Explicitly itemizes every remaining metatheoretic hypothesis as small,
--        transparent record interfaces (`ConvSubstHyp`, `ConvInvHyp`, `UnifSoundHyp`,
--        `OpenUnifSubstHyp`, bundled in `CoreMetaHyp`), replacing the earlier
--        monolithic `CoreSRHyp` black box (whose `evalC-SR` field is now CONSTRUCTED
--        as a theorem in `ConversionSubst.agda`!).
--     2. Mechanizes the exact counterexample (`IsQOmegaFn-counterexample`) showing that
--        the earlier untyped semantic predicate `typeLevelQ0Spec.IsQOmegaFn` is
--        uninhabitable for the ordinary relevant identity function `idBool = λ x → x`
--        because `Rules/Typing.agda`'s `TyLam` rule allows any quantity annotation `q`
--        independently of body usage — motivating the type-indexed production erasure
--        framework in `TypedErasure.agda` (Iteration 22).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.ErasureCorrectness using (ErasableSpec; EvalC)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (CtxWk)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using ( ConvTypeTerm-TPrimTy-eq; TypeHead; HKSort; HKLevel; HKPrimTy; HKPi; HKData; HKRec
        ; ReducesToHead; ReducesTo-refl-Pi; ConvHeadSafe; SpineHeadSafe
        ; ConvTypeTerm-whnf-Sort; ConvTypeTerm-whnf-Level; ConvTypeTerm-whnf-PrimTy
        ; ConvTypeTerm-whnf-Pi; ConvTypeTerm-whnf-Data; ConvTypeTerm-whnf-Rec
        ; CtxSubst; substLet; ctxWk-refl; CoreSRHyp; ClosedHasPiQ0; typeLevelQ0Spec )

module Agda.Core.Metatheory.Assumptions
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z     : Name
  @0 α β γ     : Scope Name
  @0 rβ        : RScope Name
  @0 d         : NameData
  @0 c         : NameDataCon d
  @0 cs        : RScope (NameDataCon d)
  @0 rn        : NameRec
  @0 u v w     : Term α
  @0 a b       : Type α
  @0 k l s     : Sort α

private
  infixr 2 _∧_
  _∧_ : Set → Set → Set
  A ∧ B = Σ A (λ _ → B)

---------------------------------------------------------------------------------------------------
         {- Part 1: Machine-Checked Counterexample to Untyped `typeLevelQ0Spec.IsQOmegaFn` -}
---------------------------------------------------------------------------------------------------

-- | Ordinary relevant identity function `λ x → x` (on primitive type `String`, available in every signature).
idPrimTerm : (@0 x : Name) → Term mempty
idPrimTerm x = TLam x (TVar (⟨ x ⟩ inHere))

primStrTy : Type mempty
primStrTy = El levelSort (TPrimTy PTString)

primPiTy : (@0 x : Name) → Qty → Type mempty
primPiTy x q = El (piSort {x = x} levelSort levelSort) (TPi q x primStrTy (El levelSort (TPrimTy PTString)))

opaque
  unfolding ScopeThings

  -- | `idPrim` has the relevant function type `String →Ω String`.
  @0 idPrim-has-PiQOmega : (@0 x : Name) → CtxEmpty ⊢ idPrimTerm x ∶ primPiTy x QOmega
  idPrim-has-PiQOmega _ = TyLam {q = QOmega} TyTVar

  -- | Because `Rules/Typing.agda`'s `TyLam` parameterizes `q : Qty` independently of body
  --   usage (quantity discipline is enforced by `Rules/Erasure.agda`, not `TyTerm`),
  --   the EXACT SAME Core term `id = λ x → x` ALSO receives the `@0` function type!
  @0 idPrim-has-PiQ0 : (@0 x : Name) → CtxEmpty ⊢ idPrimTerm x ∶ primPiTy x Q0
  idPrim-has-PiQ0 _ = TyLam {q = Q0} TyTVar

  -- | Consequently, `ClosedHasPiQ0 (idPrimTerm x)` IS inhabited!
  @0 idPrim-is-ClosedHasPiQ0 : (@0 x : Name) → ClosedHasPiQ0 (idPrimTerm x)
  idPrim-is-ClosedHasPiQ0 x =
    primPiTy x Q0 , (idPrim-has-PiQ0 x , (tt , (⟨ x ⟩ (primStrTy , El levelSort (TPrimTy PTString) , ReducesTo-refl-Pi))))

  -- | Theorem 1.1 (Machine-Checked Audit Finding 3.3):
  --   For ANY `H : CoreSRHyp`, the untyped predicate `IsQOmegaFn (typeLevelQ0Spec H)`
  --   is UNINHABITABLE (logically false) for the ordinary identity function `id = λ x → x`!
  --   This proves why erasure simulation MUST be type-indexed (`TypedErasure.agda`),
  --   matching `Checkers/Erasure.agda` and `Verify.hs` directly.
  @0 IsQOmegaFn-counterexample :
      (@0 x : Name) (H : CoreSRHyp)
    → ErasableSpec.IsQOmegaFn (typeLevelQ0Spec H) (idPrimTerm x)
    → ⊥
  IsQOmegaFn-counterexample x _ hQΩ = hQΩ SNil (idPrim-is-ClosedHasPiQ0 x)

-- | Theorem 1.2 (Machine-Checked Audit Finding 4.1 — Iteration 31):
--   The earlier `CtxSubst` (without `substLet`, preserved below as `OldCtxSubst`) allowed
--   mapping `let x : String = "a"` to `"b"` in `CtxEmpty`, which made reduction-preservation
--   under `OldCtxSubst` uninhabitable (`"b"` cannot reduce to `"a"`!).
--   Our repaired `CtxSubst` (with `substLet` in `CoreSubjectReduction.agda`) REJECTS this!
record OldCtxSubst {α β : Scope Name} (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  field
    @0 oldSubstWk : ∀ {@0 γ} {p : β ⊆ γ} {Δ' : Context γ} → CtxWk p Δ Δ'
                  → ∀ {@0 w} (k : w ∈ α)
                  → Δ' ⊢ weakenTerm p (lookupSubst σ w k) ∶ weakenType p (substType σ (lookupVar Γ (⟨ w ⟩ k)))

opaque
  unfolding ScopeThings

  @0 oldCtxSubst-let-mismatch :
      (@0 x : Name)
    → OldCtxSubst (SNil ▹ x ↦ TLit (LString "b"))
                  (CtxLet CtxEmpty x (TLit (LString "a")) primStrTy)
                  CtxEmpty
  oldCtxSubst-let-mismatch x = record { oldSubstWk = λ where _ (Zero ⟨ IsZero refl ⟩) → TyLit (LString "b") }

  @0 repairedCtxSubst-rejects-let-mismatch :
      (@0 x : Name)
    → CtxSubst (SNil ▹ x ↦ TLit (LString "b"))
               (CtxLet CtxEmpty x (TLit (LString "a")) primStrTy)
               CtxEmpty
    → ⊥
  repairedCtxSubst-rejects-let-mismatch x cs
    with substLet cs (ctxWk-refl CtxEmpty) (Zero ⟨ IsZero refl ⟩) (TLit (LString "a")) refl
  ... | Left ()
  ... | Right ((_ ⟨ () ⟩) , _)

---------------------------------------------------------------------------------------------------
            {- Part 2: Fine-Grained, Transparent Metatheoretic Assumption Interfaces -}
---------------------------------------------------------------------------------------------------

-- | Helper: `ConvType` head-preservation predicate (lifting `ConvHeadSafe` from `ConvTypeTerm`).
@0 ConvTypeHeadSafe : {Γ : Context α} {a b : Type α} → Γ ⊢ a ≅ᵀ b → Set
ConvTypeHeadSafe CTypeRefl    = ⊤
ConvTypeHeadSafe (CType _ ct) = ConvHeadSafe ct

-- | Assumption Group A: Substitutivity of Conversion (ONLY 2 FIELDS!).
--   Note: `cs-red-con-subst`, `cs-red-sort-subst`, and `cs-red-level-subst` are ALL
--   PROVED UNCONDITIONALLY in `ReductionSubst.agda` (under our repaired `CtxSubst.substLet`)
--   and PERMANENTLY DELETED from `ConvSubstHyp`!
record ConvSubstHyp : Set₁ where
  field
    -- Type conversion is closed under well-typed context substitution `CtxSubst`:
    cs-convType-subst : ∀ {@0 α β} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {a b : Type α}
                      → CtxSubst σ Γ Δ → Γ ⊢ a ≅ᵀ b → Δ ⊢ substType σ a ≅ᵀ substType σ b
    -- Term conversion is closed under well-typed context substitution `CtxSubst`:
    cs-convTerm-subst : ∀ {@0 α β} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β} {u v : Term α} {a : Type α}
                      → CtxSubst σ Γ Δ → Γ ⊢ u ≅ v ∶ a → Δ ⊢ substTerm σ u ≅ substTerm σ v ∶ substType σ a

open ConvSubstHyp public

-- | Pointwise conversion along a telescope instantiation `args : tel₁` ↔ `args : tel₂`.
data ConvTelEq (Γ : Context α) : {@0 rβ : RScope Name} → TermS α rβ → Telescope α rβ → Telescope α rβ → Set where
  CTENil  : ConvTelEq Γ TSNil EmptyTel EmptyTel
  CTECons : ∀ {@0 rβ y} {q : Qty} {u : Term α} {us : TermS α rβ}
              {a₁ a₂ : Type α} {t₁ t₂ : Telescope (α ▸ y) rβ}
          → Γ ⊢ a₁ ≅ᵀ a₂
          → ConvTelEq Γ us (substTelescope (idSubst (singScope Γ) ▹ y ↦ u) t₁)
                           (substTelescope (idSubst (singScope Γ) ▹ y ↦ u) t₂)
          → ConvTelEq Γ (TSCons {x = y} u us) (ExtendTel q y a₁ t₁) (ExtendTel q y a₂ t₂)

@0 castTyTermS : ∀ {Γ : Context α} {us : TermS α rβ} {t₁ t₂ : Telescope α rβ}
               → ConvTelEq Γ us t₁ t₂ → Γ ⊢ˢ us ∶ t₁ → Γ ⊢ˢ us ∶ t₂
castTyTermS CTENil             TyNil            = TyNil
castTyTermS (CTECons cv rest)  (TyCons tu tus)  = TyCons (TyConv tu cv) (castTyTermS rest tus)

-- A freely chosen conversion type lets CPropIrrel relate arbitrary terms.
-- Keep the old premise private to this negative regression test.
private
  OldPointwise : ∀ {@0 α} → (α ⇒ mempty) → (α ⇒ mempty) → Set
  OldPointwise {α} σ τ = ∀ {@0 w} (k : w ∈ α) →
    Σ[ ty ∈ Type mempty ] (CtxEmpty ⊢ lookupSubst σ w k ≅ lookupSubst τ w k ∶ ty)

  @0 prim-clash : CtxEmpty ⊢ El (STyp TLZero) (TPrimTy PTString)
                           ≅ᵀ El (STyp TLZero) (TPrimTy PTChar) → ⊥
  prim-clash (CType _ ct) with ConvTypeTerm-TPrimTy-eq ct
  ... | ()

opaque
  unfolding ScopeThings
  @0 untyped-congruence-absurd : (@0 x : Name)
    → (∀ {σ τ : (mempty ▸ x) ⇒ mempty} (a : Type (mempty ▸ x))
       → OldPointwise σ τ → CtxEmpty ⊢ substType σ a ≅ᵀ substType τ a)
    → ⊥
  untyped-congruence-absurd x congTy =
    prim-clash (congTy {σ = SNil ▹ x ↦ TPrimTy PTString} {τ = SNil ▹ x ↦ TPrimTy PTChar}
      (El (STyp TLZero) (TVar (⟨ x ⟩ inHere)))
      (λ _ → El (SProp TLZero) TLevel , CPropIrrel refl))

-- Only request transport for the telescopes and typed motives used by case reduction.
record ConvInvHyp : Set₁ where
  field
    -- Transitivity & symmetry of closed type conversion:
    ci-convType-trans : ∀ {a b c : Type mempty}
                      → CtxEmpty ⊢ a ≅ᵀ b → CtxEmpty ⊢ b ≅ᵀ c → CtxEmpty ⊢ a ≅ᵀ c
    ci-convType-sym   : ∀ {a b : Type mempty}
                      → CtxEmpty ⊢ a ≅ᵀ b → CtxEmpty ⊢ b ≅ᵀ a
    ci-con-tel : ∀ {d} (c : NameDataCon d) {ps qs : TermS mempty (dataParScope d)}
                   {args : TermS mempty (dataFieldScope c)}
               → CtxEmpty ⊢ˢ ps ⇔ qs ∶ instDataParTel (sigData sig d)
               → CtxEmpty ⊢ˢ args ∶ instConIndTel (sigCons sig d c) ps
               → ConvTelEq CtxEmpty args (instConIndTel (sigCons sig d c) ps)
                                          (instConIndTel (sigCons sig d c) qs)
    ci-case-motive : ∀ {@0 y : Name} {d} (c : NameDataCon d)
                       {ps : TermS mempty (dataParScope d)}
                       {ix jx : TermS mempty (dataIxScope d)}
                       {args : TermS mempty (dataFieldScope c)} {u : Term mempty}
                       (ret : Type (mempty ◂▸ dataIxScope d ▸ y))
                       (let dt = sigData sig d)
                   → caseMotiveCtx CtxEmpty d dt (sing (dataIxScope d)) ps y ⊢ unType ret ∶ sortType (typeSort ret)
                   → CtxEmpty ⊢ TDataCon {d = d} c args ∶ dataType d (instDataSort dt ps) ps ix
                   → CtxEmpty ⊢ u ∶ dataType d (instDataSort dt ps) ps jx
                   → Either (ix ≡ jx) (ix ≡ instConIx (sigCons sig d c) ps args)
                   → EvalC u (TDataCon {d = d} c args)
                   → CtxEmpty ⊢ caseReturnType CtxEmpty (TDataCon {d = d} c args) ix ret
                              ≅ᵀ caseReturnType CtxEmpty u jx ret
    -- Record projection type compatibility under closed record-type conversion & scrutinee evaluation:
    ci-rec-proj       : ∀ {k l : Sort mempty} {rn : NameRec}
                          {ps₁ ps₂ : TermS mempty (recParScope rn)}
                          {u : Term mempty}
                      → CtxEmpty ⊢ El k (TRec rn ps₁) ≅ᵀ El l (TRec rn ps₂)
                      → ∀ (rfields : Singleton (recFieldScope rn))
                          (args : TermS mempty (recFieldScope rn))
                          (f : NameProj rn)
                      → EvalC u (TRecCon rn args)
                      → CtxEmpty ⊢ˢ args ∶ instRecConArgTel (sigRecs sig rn) ps₁
                      → CtxEmpty ⊢ lookupNameRinTel (singScope CtxEmpty) args (instRecConArgTel (sigRecs sig rn) ps₁) f
                                ≅ᵀ projectionType CtxEmpty (etaProjTermS rfields (TProj {rn = rn} u))
                                     (sigRecs sig rn) ps₂ f

open ConvInvHyp public

ClosedTrans : Set
ClosedTrans = ∀ {a b c : Type mempty}
            → CtxEmpty ⊢ a ≅ᵀ b → CtxEmpty ⊢ b ≅ᵀ c → CtxEmpty ⊢ a ≅ᵀ c

private
  @0 unpack : ∀ {s t : Sort mempty} {u v : Term mempty}
            → CtxEmpty ⊢ El s u ≅ᵀ El t v → CtxEmpty ⊢ u ≅ᵀᵐ v
  unpack CTypeRefl = CTRefl
  unpack (CType _ ct) = ct

  @0 expose : ClosedTrans → ∀ {u v w : Term mempty}
            → ReducesTo CtxEmpty u w → CtxEmpty ⊢ u ≅ᵀᵐ v → CtxEmpty ⊢ w ≅ᵀᵐ v
  expose tr {u} {v} {w} red ct =
    unpack (tr {a = El levelSort w} {b = El levelSort u} {c = El levelSort v}
               (CType CSortRefl (CTRedR red CTRefl)) (CType CSortRefl ct))

-- Expose the left head before applying the existing WHNF inversion lemmas.
@0 head-from-trans : ClosedTrans → ∀ {u v : Term mempty}
                   → (ct : CtxEmpty ⊢ u ≅ᵀᵐ v) → ConvHeadSafe ct
head-from-trans tr ct HKSort (_ , r) =
  let (s , r' , _) = ConvTypeTerm-whnf-Sort (expose tr r ct) in s , r'
head-from-trans tr ct HKLevel r = ConvTypeTerm-whnf-Level (expose tr r ct)
head-from-trans tr ct (HKPrimTy p) r = ConvTypeTerm-whnf-PrimTy (expose tr r ct)
head-from-trans tr ct (HKPi q) (⟨ x ⟩ (_ , _ , r)) = ConvTypeTerm-whnf-Pi (expose tr r ct)
head-from-trans tr ct (HKData d) (_ , _ , r) = ConvTypeTerm-whnf-Data (expose tr r ct)
head-from-trans tr ct (HKRec rn) (_ , r) = ConvTypeTerm-whnf-Rec (expose tr r ct)

@0 ci-convHeadSafe : ConvInvHyp → ∀ {u v : Term mempty}
                   → (ct : CtxEmpty ⊢ u ≅ᵀᵐ v) → ConvHeadSafe ct
ci-convHeadSafe ci = head-from-trans (ci-convType-trans ci)

-- | Assumption Group C: Soundness of Proof-Relevant Unification (`Rules/Unification.agda`)
--   for Closed Dependent Pattern Matching (`TyBBranchUnify`, `TyBAbsurd`).
record UnifSoundHyp : Set₁ where
  field
    -- Closed ι-reduction for unified branches (`TyBBranchUnify`):
    -- When a closed constructor `TDataCon c args` matches a `TyBBranchUnify` branch whose
    -- indices unified `conIx ≟ ixs`, substituting `args` into `rhs` yields a well-typed
    -- term of the branch's return type!
    us-branch-unify-iota :
        ∀ {@0 y : Name} {d : NameData} (c : NameDataCon d)
          {pars : TermS mempty (dataParScope d)} {ixs : TermS mempty (dataIxScope d)}
          {args : TermS mempty (dataFieldScope c)}
          {ret : Type (mempty ◂▸ dataIxScope d ▸ y)}
          {rhs : Term (mempty ◂▸ dataFieldScope c)}
          {@0 α' : Scope Name} {@0 Γ' : Context α'}
        → (let dt  = sigData sig d
               con = sigCons sig d c
               r   = sing (dataFieldScope c)
               Γ₀  = branchCtx CtxEmpty con pars
               eqs = branchIndexEq CtxEmpty dt con r pars ixs)
        → (steps : UnificationSteps Γ₀ eqs Γ' (TelEq ⌈⌉ ⌈⌉ EmptyTel))
        → Γ' ⊢ subst (unifStepsSubst (singScope Γ₀) steps) rhs
             ∶ subst (unifStepsSubst (singScope Γ₀) steps) (branchReturnType CtxEmpty c con r pars ret)
        → CtxEmpty ⊢ˢ args ∶ instConIndTel con pars
        → CtxEmpty ⊢ TDataCon {d = d} c args ∶ dataType d (instDataSort dt pars) pars ixs
        → CtxEmpty ⊢ substTerm (extSubst SNil args) rhs ∶ caseReturnType CtxEmpty (TDataCon {d = d} c args) ixs ret

    -- Closed unreachability of absurd branches (`TyBAbsurd`):
    -- If `TDataCon c args` is well-typed at `dataType d _ pars ixs` in `CtxEmpty`,
    -- then `UnificationStops` on `c`'s index equations is impossible (`⊥`).
    us-absurd-impossible :
        ∀ {d : NameData} (c : NameDataCon d)
          {pars : TermS mempty (dataParScope d)} {ixs : TermS mempty (dataIxScope d)}
          {args : TermS mempty (dataFieldScope c)}
        → (let dt  = sigData sig d
               con = sigCons sig d c
               r   = sing (dataFieldScope c)
               Γ₀  = branchCtx CtxEmpty con pars
               eqs = branchIndexEq CtxEmpty dt con r pars ixs)
        → UnificationStops Γ₀ eqs
        → CtxEmpty ⊢ TDataCon {d = d} c args ∶ dataType d (instDataSort dt pars) pars ixs
        → ⊥

open UnifSoundHyp public

-- | Assumption Group D: Open substitution into unification-bearing branches
--   (`TyBBranchUnify`, `TyBAbsurd`, cf. Cockx–Devriese–Piessens JFP 2016).
--   Kept separate from `UnifSoundHyp` so closed subject reduction and open substitution
--   track their exact minimal dependencies independently.
record OpenUnifSubstHyp : Set₁ where
  field
    ous-tyBranch-unify :
        ∀ {@0 α β : Scope Name} {@0 y : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
          {d : NameData} (c : NameDataCon d)
          {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
          {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ y)}
          {rhs : Term (α ◂▸ dataFieldScope c)}
          {@0 α' : Scope Name} {@0 Γ' : Context α'}
        → (let dt  = sigData sig d
               con = sigCons sig d c
               r   = sing (dataFieldScope c)
               ri  = sing (dataIxScope d)
               Γ₀  = branchCtx Γ con pars
               eqs = branchIndexEq Γ dt con r pars ixs)
        → CtxSubst σ Γ Δ
        → (steps : UnificationSteps Γ₀ eqs Γ' (TelEq ⌈⌉ ⌈⌉ EmptyTel))
        → Γ' ⊢ subst (unifStepsSubst (singScope Γ₀) steps) rhs
             ∶ subst (unifStepsSubst (singScope Γ₀) steps) (branchReturnType Γ c con r pars ret)
        → TyBranch Δ dt (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                   (substType (liftBindSubst {x = y} {y = y} (substExtScopeKeep ri σ)) ret)
                   (BBranch (sing c) r (substTerm (substExtScopeKeep r σ) rhs))
    ous-tyBranch-absurd :
        ∀ {@0 α β : Scope Name} {@0 y : Name} {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
          {d : NameData} (c : NameDataCon d)
          {pars : TermS α (dataParScope d)} {ixs : TermS α (dataIxScope d)}
          {u : Term α} {ret : Type (α ◂▸ dataIxScope d ▸ y)}
        → (let dt  = sigData sig d
               con = sigCons sig d c
               r   = sing (dataFieldScope c)
               ri  = sing (dataIxScope d)
               Γ₀  = branchCtx Γ con pars
               eqs = branchIndexEq Γ dt con r pars ixs)
        → CtxSubst σ Γ Δ
        → UnificationStops Γ₀ eqs
        → TyBranch Δ dt (substTermS σ pars) (substTermS σ ixs) (substTerm σ u)
                   (substType (liftBindSubst {x = y} {y = y} (substExtScopeKeep ri σ)) ret)
                   (BAbsurd (sing c) r)

open OpenUnifSubstHyp public

-- | Note on `TyBBranch` / `TyBBranchRed` / `TyBAbsurdRed` vs `TyBBranchUnify` / `TyBAbsurd`:
--   In `ConversionSubst.agda`, ALL 25 constructors of `TyTerm` (including `TyCase`!)
--   are substituted by structural induction:
--     • `TyBBranch`      — PROVED directly (only needs `ConvSubstHyp.cs-convType-subst`)
--     • `TyBBranchRed`   — PROVED directly (uses `ReducesTo-subst-TDataCon`)
--     • `TyBAbsurdRed`   — PROVED directly (uses `ReducesTo-subst-TDataCon`)
--     • `TyBBranchUnify` — uses `OpenUnifSubstHyp.ous-tyBranch-unify`
--     • `TyBAbsurd`      — uses `OpenUnifSubstHyp.ous-tyBranch-absurd`
--   And `CoreSRHyp.evalC-SR` is CONSTRUCTED as a theorem from `WfFullSignature`,
--   `ConvSubstHyp`, `ConvInvHyp`, `UnifSoundHyp`, and `OpenUnifSubstHyp`!

-- | Legacy interface. See ObligationAudit for the proof of uninhabitability.
record CoreMetaHyp : Set₁ where
  field
    convSubst    : ConvSubstHyp
    convInv      : ConvInvHyp
    unifSound    : UnifSoundHyp
    openUnifSubst : OpenUnifSubstHyp

open CoreMetaHyp public
