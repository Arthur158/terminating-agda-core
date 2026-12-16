{-# OPTIONS --erasure #-}

-- Constructor fields for iota reduction, including dependent tails.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Reduce
import Agda.Core.Metatheory.DependentTransport as DT
import Agda.Core.Metatheory.SubstitutionCongruence as SCG
import Agda.Core.Metatheory.TypedSubstitution as TS
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
open import Agda.Core.Metatheory.CoreSubjectReduction
open import Agda.Core.Metatheory.CoreTypingMetatheory using (DirectTyS)
open import Agda.Core.Metatheory.ConversionSubst
  using (substTelescope-id-loc; substType-branchReturnType-closed)
open import Agda.Core.Metatheory.StableConversion using (TermEq; compare-terms)
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.PersistentTyping as P

module Agda.Core.Metatheory.GuardedCase
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name
  @0 rγ : RScope Name
  @0 d : NameData

private
  @0 move-fields : ∀ {Γ : Context α} {us : TermS α rγ} {t t' : Telescope α rγ}
    → t ≡ t' → (p : Γ ⊢ˢ us ∶ t) → DirectTyS p → Σ[ q ∈ (Γ ⊢ˢ us ∶ t') ] DirectTyS q
  move-fields refl p h = p , h

opaque
  unfolding ScopeThings RScope subToSubst

  @0 fields-subst : {σ : α ⇒ β} {Γ : Context α} {Δ : Context β}
      {args : TermS β rγ} {tel : Telescope α rγ}
    → CtxSubst σ Γ Δ → (p : Δ ⊢ˢ args ∶ substTelescope σ tel) → DirectTyS p
    → CtxSubst (extSubst σ args) (addContextTel Γ tel) Δ
  fields-subst {tel = EmptyTel} cs TyNil _ = cs
  fields-subst {σ = σ} {Δ = Δ} {args = TSCons arg args} {tel = ExtendTel q z a tel}
    cs (TyCons targ targs) (h , hs) =
    let cs' = ctxSubst-cons-extend {x = z} cs targ h
        tail = move-fields (SCG.consume σ Δ arg tel) targs hs
    in fields-subst cs' (fst tail) (snd tail)

  @0 constructor-subst : {args : TermS mempty rγ} {tel : Telescope mempty rγ}
    → (p : CtxEmpty ⊢ˢ args ∶ tel) → DirectTyS p
    → CtxSubst (extSubst SNil args) (addContextTel CtxEmpty tel) CtxEmpty
  constructor-subst {tel = tel} p h =
    let fields = move-fields (sym (substTelescope-id-loc (singScope CtxEmpty) tel)) p h
    in fields-subst ctxSubst-empty (fst fields) (snd fields)

-- Guard types may depend on the complete field context. At runtime all
-- three components are instantiated with the actual constructor fields.
data Guards (α : Scope Name) : Set where
  done : Guards α
  require : Type α → Term α → Term α → Guards α → Guards α

@0 guard : Guards α → P.Goal α → P.Goal α
guard done g = g
guard (require a u v gs) g = P.under a u v (guard gs g)

@0 Satisfied : α ⇒ mempty → Guards α → Set
Satisfied σ done = ⊤
Satisfied σ (require a u v gs) =
  TermEq CtxEmpty (substType σ a) (substTerm σ u) (substTerm σ v) × Satisfied σ gs

@0 solve : (σ : α ⇒ mempty) (gs : Guards α) → TCM (Satisfied σ gs)
solve σ done = return tt
solve σ (require a u v gs) = do
  eq ← compare-terms CtxEmpty (substType σ a) (substTerm σ u) (substTerm σ v)
  rest ← solve σ gs
  return (eq , rest)

@0 discharge : (σ : α ⇒ mempty) (gs : Guards α) (g : P.Goal α)
  → P.Holds CtxEmpty (P.apply σ (guard gs g)) → Satisfied σ gs
  → P.Holds CtxEmpty (P.apply σ g)
discharge σ done g p _ = p
discharge σ (require a u v gs) g p (eq , rest) = discharge σ gs g (p eq) rest

-- The motive may depend on both indices and the entire scrutinee.
module Selected {@0 y : Name} {d : NameData} (c : NameDataCon d)
  (pars : TermS mempty (dataParScope d))
  (args : TermS mempty (dataFieldScope c))
  (ret : Type (mempty ◂▸ dataIxScope d ▸ y))
  (body : Term (mempty ◂▸ dataFieldScope c)) where

  private
    @0 con : DataConstructor c
    con = sigCons sig d c
    @0 θ : (mempty ◂▸ dataFieldScope c) ⇒ mempty
    θ = extSubst SNil args
    @0 rhs : P.Goal (mempty ◂▸ dataFieldScope c)
    rhs = P.has body (branchReturnType CtxEmpty c con (sing (dataFieldScope c)) pars ret)

  @0 result : Type mempty
  result = caseReturnType CtxEmpty (TDataCon {d = d} c args) (instConIx con pars args) ret

  @0 iota : (gs : Guards (mempty ◂▸ dataFieldScope c))
    → P.Valid (branchCtx CtxEmpty con pars) (guard gs rhs)
    → (fields : CtxEmpty ⊢ˢ args ∶ instConIndTel con pars) → DirectTyS fields
    → Satisfied θ gs → CtxEmpty ⊢ substTerm θ body ∶ result
  iota gs p fields h eqs =
    transport (λ a → CtxEmpty ⊢ substTerm θ body ∶ a)
      (substType-branchReturnType-closed c (sing (dataFieldScope c)) pars args ret)
      (discharge θ gs rhs (P.later p (constructor-subst fields h)) eqs)

  @0 result-conversion : ∀ {u} (ixs : TermS mempty (dataIxScope d))
    → EvalC u (TDataCon {d = d} c args)
    → TCM (CtxEmpty ⊢ result ≅ᵀ caseReturnType CtxEmpty u ixs ret)
  result-conversion ixs ev = do
    js ← SCG.compare-args CtxEmpty (instConIx con pars args) ixs (instDataIxTel (sigData sig d) pars)
    I {{fl}} ← tcmFuel
    case TS.compare-images fl ret (SCG.motive-inputs {x = y} {d = d} {c = c} js ev) of λ where
      Nothing → tcError "Unsupported case motive"
      (Just cv) → return cv

  @0 check : (gs : Guards (mempty ◂▸ dataFieldScope c))
    → P.Valid (branchCtx CtxEmpty con pars) (guard gs rhs)
    → (fields : CtxEmpty ⊢ˢ args ∶ instConIndTel con pars) → DirectTyS fields
    → (a : Type mempty) → TCM (CtxEmpty ⊢ substTerm θ body ∶ a)
  check gs p fields h a = do
    cv ← DT.bridge CtxEmpty result a
    eqs ← solve θ gs
    return (DT.retype cv (iota gs p fields h eqs))

  -- A successful guarded derivation also constructs a kernel branch.
  opaque
    unfolding ScopeThings RScope subToSubst
    @0 branch : ∀ {u ixs}
      → ReducesTo CtxEmpty u (TDataCon {d = d} c args)
      → CtxEmpty ⊢ substTerm θ body ∶ caseReturnType CtxEmpty u ixs ret
      → TyBranch {x = y} CtxEmpty (sigData sig d) pars ixs u ret
          (BBranch (sing c) (sing (dataFieldScope c)) body)
    branch red t = TyBBranchRed c body red t
