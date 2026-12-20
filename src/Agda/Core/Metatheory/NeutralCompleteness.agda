{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Checkers.Converter using (reduceTo)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Above; Checks)

open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.EliminationCompleteness as E
import Agda.Core.Metatheory.IndexOutcome as I
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.IndexFallback as L
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
module Agda.Core.Metatheory.NeutralCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig
open E.Helpers

@0 then-ok : ∀ {A : Set} {ρ : TCEnv} {b : Bool} {@0 t : @0 {{ b ≡ True }} → TCM A} {@0 f : @0 {{ b ≡ False }} → TCM A} →
  (e : b ≡ True) → TCMOk ρ (t {{e}}) → TCMOk ρ (if b then t else f)
then-ok refl p = p

@0 else-ok : ∀ {A : Set} {ρ : TCEnv} {b : Bool} {@0 t : @0 {{ b ≡ True }} → TCM A} {@0 f : @0 {{ b ≡ False }} → TCM A} →
  (e : b ≡ False) → TCMOk ρ (f {{e}}) → TCMOk ρ (if b then t else f)
else-ok refl p = p

@0 chain : ∀ {A B : Set} {z : Either String A} {w : A} {f : A → Either String B} →
  z ≡ Right w → (Σ[ v ∈ B ] f w ≡ Right v) → (Σ[ v ∈ B ] either Left f z ≡ Right v)
chain refl p = p

module @0 Split {Γ : Context α} {x : Name} {d : NameData}
  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} {u : Term α}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} {c : NameDataCon d} where
  private
    con = sigCons sig d c
    r : Singleton (dataFieldScope {d = d} c)
    r = sing (dataFieldScope {d = d} c)
    dt = sigData sig d
  Δ = branchCtx Γ con ps
  goal = branchReturnType Γ c con r ps rt
  eqs = branchIndexEq Γ dt con r ps ix

  @0 unindexed : ∀ {y} {rhs : Term (α ◂▸ dataFieldScope {d = d} c)} →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ True → Checks rs Δ rhs goal →
    E.BranchOK rs Γ (BBranch (sing c) r rhs) ps ix u rt
  unindexed {rs = rs} {y} {rhs} red empty body =
    let n , h = pair (reduce-ok {rs = rs} red) body
    in n , λ i j l k →
      let (p , ep) , w , ew = h i j l k
      in go rs i j p w ep ew
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y)) (w : Δ ⊢ rhs ∶ goal) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (checkTypeF {{fl = j}} Δ rhs goal) ρ ≡ Right w →
      TCMOk ρ (checkBranchF {{fl = j}} Γ (BBranch (sing c) r rhs) dt ps ix u rt)
    go (sing .sig) i j p w ep ew rewrite ep = then-ok empty (chain ew (_ , refl))

  @0 index-clash : ∀ {y} → ReducesTo Γ u (TVar y) → I.Conflict rs Δ eqs →
    E.BranchOK rs Γ (BAbsurd (sing c) r) ps ix u rt
  index-clash {rs = rs} {y} red clash =
    let n , h = pair (reduce-ok {rs = rs} red) clash
    in n , λ i j l k →
      let (p , ep) , stop , eu = h i j l k
      in go rs i j p stop ep eu
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y)) (stop : UnificationStops Δ eqs) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (unify {{fl = j}} Δ eqs) ρ ≡ Right (UnifyAbsurd stop) →
      TCMOk ρ (checkBranchF {{fl = j}} Γ (BAbsurd (sing c) r) dt ps ix u rt)
    go (sing .sig) i j p stop ep eu rewrite ep | eu = _ , refl

  -- Factor the branch proof through the actual context and substitution
  -- computed by the unifier. Either may depend on the solution.
  @0 solved : ∀ {y β} {rhs : Term (α ◂▸ dataFieldScope {d = d} c)}
    {Θ : Context β} {σ : (α ◂▸ dataFieldScope {d = d} c) ⇒ β} →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    Above (V.Result rs Δ eqs Θ σ) → Checks rs Θ (subst σ rhs) (subst σ goal) →
    E.BranchOK rs Γ (BBranch (sing c) r rhs) ps ix u rt
  solved {rs = rs} {y} {rhs = rhs} {Θ} {σ} red nonempty solution body =
    let n , h = pair (reduce-ok {rs = rs} red) (pair solution body)
    in n , λ i j l k →
      let (p , ep) , (steps , eu , es) , w , ew = h i j l k
      in go rs i j p steps w ep eu es ew
    where
    @0 branch-check : ∀ {i j} (steps : UnificationSteps Δ eqs Θ (TelEq TSNil TSNil EmptyTel)) →
      (let τ = unifStepsSubst (singScope Δ) steps
           ρ = MkTCEnv (sing sig) i) →
      τ ≡ σ →
      TCMOk ρ (checkTypeF {{fl = j}} Θ (subst σ rhs) (subst σ goal)) →
      TCMOk ρ (checkTypeF {{fl = j}} Θ (subst τ rhs) (subst τ goal))
    branch-check steps h ok rewrite h = ok

    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y))
      (steps : UnificationSteps Δ eqs Θ (TelEq TSNil TSNil EmptyTel)) (w : Θ ⊢ subst σ rhs ∶ subst σ goal) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (unify {{fl = j}} Δ eqs) ρ ≡ Right (UnifySolved Θ steps) →
      unifStepsSubst (singScope Δ) steps ≡ σ →
      runTCM (checkTypeF {{fl = j}} Θ (subst σ rhs) (subst σ goal)) ρ ≡ Right w →
      TCMOk ρ (checkBranchF {{fl = j}} Γ (BBranch (sing c) r rhs) dt ps ix u rt)
    go (sing .sig) i j p steps w ep eu es ew rewrite ep =
      else-ok nonempty (chain eu (chain (snd (branch-check {i} {j} steps es (w , ew))) (_ , refl)))

  @0 index-match : ∀ {y} {rhs : Term (α ◂▸ dataFieldScope {d = d} c)} →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False → I.Match Δ eqs →
    Checks rs Δ rhs goal → E.BranchOK rs Γ (BBranch (sing c) r rhs) ps ix u rt
  index-match {rs = rs} {rhs = rhs} red nonempty tree body =
    solved {rs = rs} {rhs = rhs} {Θ = Δ} {σ = idSubst (singScope Δ)}
      red nonempty (I.solve {rs = rs} tree) unchanged
    where
    @0 unchanged : Checks rs Δ (subst (idSubst (singScope Δ)) rhs) (subst (idSubst (singScope Δ)) goal)
    unchanged rewrite substTerm-id (singScope Δ) rhs | substType-id (singScope Δ) goal = body

  -- A stable stuck outcome leaves an ordinary branch in the original
  -- branch context. It can never discharge an absurd annotation.
  @0 index-stuck : ∀ {y} {rhs : Term (α ◂▸ dataFieldScope {d = d} c)} →
    ReducesTo Γ u (TVar y) → isEmptyTermS ix ≡ False →
    L.Stuck rs Δ eqs → Checks rs Δ rhs goal →
    E.BranchOK rs Γ (BBranch (sing c) r rhs) ps ix u rt
  index-stuck {rs = rs} {y} {rhs} red nonempty stuck body =
    let n , h = pair (reduce-ok {rs = rs} red) (pair stuck body)
    in n , λ i j l k →
      let (p , ep) , (err , eu) , w , ew = h i j l k
      in go rs i j p err w ep eu ew
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y)) err (w : Δ ⊢ rhs ∶ goal) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (unify {{fl = j}} Δ eqs) ρ ≡ Right (UnifyStuck err) →
      runTCM (checkTypeF {{fl = j}} Δ rhs goal) ρ ≡ Right w →
      TCMOk ρ (checkBranchF {{fl = j}} Γ (BBranch (sing c) r rhs) dt ps ix u rt)
    go (sing .sig) i j p err w ep eu ew rewrite ep =
      else-ok nonempty (chain eu (chain ew (_ , refl)))

  @0 reject-stuck : ∀ {y} → ReducesTo Γ u (TVar y) → L.Stuck rs Δ eqs →
    Above (λ i j → Σ[ msg ∈ String ]
      runTCM (checkBranchF {{fl = j}} Γ (BAbsurd (sing c) r) dt ps ix u rt) (MkTCEnv rs i) ≡ Left msg)
  reject-stuck {rs = rs} {y} red stuck =
    let n , h = pair (reduce-ok {rs = rs} red) stuck
    in n , λ i j l k →
      let (p , ep) , err , eu = h i j l k
      in go rs i j p err ep eu
    where
    @0 go : (rs : Singleton sig) → ∀ i j (p : ReducesTo Γ u (TVar y)) err →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TVar y ⟨ p ⟩) →
      runTCM (unify {{fl = j}} Δ eqs) ρ ≡ Right (UnifyStuck err) →
      Σ[ msg ∈ String ] runTCM (checkBranchF {{fl = j}} Γ (BAbsurd (sing c) r) dt ps ix u rt) ρ ≡ Left msg
    go (sing .sig) i j p err ep eu rewrite ep | eu = _ , refl
