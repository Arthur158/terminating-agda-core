{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-weaken-lift)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substStack; substTerm-unStack)
open import Agda.Core.Metatheory.ReductionSubst
open import Agda.Core.Metatheory.ClosureLookup
open import Agda.Core.Metatheory.NeutralImages using (missing)

module Agda.Core.Metatheory.ClosureMirror
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β γ γ₁ γ₂ : Scope Name
  @0 rγ : RScope Name
  @0 r : Singleton α

data Pair (r : Singleton α) : State α → State α → Set where
  pair : ∀ {@0 γ₁ γ₂} {e₁ : Environment α γ₁} {e₂ : Environment α γ₂} {τ}
    {v : Term γ₁} {st : Stack γ₁} → Mirror r e₁ e₂ τ →
    Pair r (MkState e₁ v st) (MkState e₂ (substTerm τ v) (substStack τ st))

@0 global : (r : Singleton α) (e : Environment α β) (u : Term α) →
  substTerm (envToSubst r e) (weakenTerm (envToSub e) u) ≡ u
global r EnvNil u = trans (substTerm-id r _) (weakenTerm-id u)
global r (EnvCons e x v) u =
  trans (cong (substTerm (envToSubst r (EnvCons e x v))) (weakenTerm-subBindDrop-eq {w = x} (envToSub e) u))
    (trans (substTerm-cons-weaken {y = x} (envToSubst r e) (substTerm (envToSubst r e) v) (weakenTerm (envToSub e) u)) (global r e u))

@0 outer : ∀ {e : Environment α β} {f : Environment α γ} {τ} →
  Mirror r e f τ → (u : Term α) →
  substTerm τ (weakenTerm (envToSub e) u) ≡ weakenTerm (envToSub f) u
outer {r = r} (start e) u = trans (global r e u) (sym (weakenTerm-id u))
outer (keep {e = e} {f} {σ = τ} m x v) u =
  trans (cong (substTerm (liftBindSubst {x = x} {y = x} τ)) (weakenTerm-subBindDrop-eq {w = x} (envToSub e) u))
    (trans (substTerm-weaken-lift {x = x} τ (weakenTerm (envToSub e) u))
      (trans (cong wk (outer m u)) (sym (weakenTerm-subBindDrop-eq {w = x} (envToSub f) u))))

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep _≈S_
            extendEnvironment extendEnvironmentAux
  @0 collapse : ∀ {e : Environment α β} {f : Environment α γ} {τ} →
    Mirror r e f τ → composeSubst τ (envToSubst r f) ≈S envToSubst r e
  collapse {r = r} (start e) w k =
    trans (lookup-composeSubst (envToSubst r e) (idSubst r) w k) (substTerm-id r _)
  collapse {r = r} (keep {e = e} {f} {σ = τ} m x v) _ (Zero ⟨ IsZero refl ⟩) =
    trans (lookup-composeSubst (liftBindSubst {x = x} {y = x} τ) (envToSubst r (EnvCons f x (substTerm τ v))) x inHere)
      (trans (substTerm-comp τ (envToSubst r f) v) (substTerm-ext (collapse m) v))
  collapse {r = r} (keep {e = e} {f} {σ = τ} m x v) w (Suc n ⟨ IsSuc k ⟩) =
    let i = n ⟨ k ⟩
        ρ = envToSubst r (EnvCons f x (substTerm τ v))
    in trans (lookup-composeSubst (liftBindSubst {x = x} {y = x} τ) ρ w (inThere i))
      (trans (cong (substTerm ρ) (trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop {y = x} subRefl) τ)
        (TVar (⟨ x ⟩ inHere)) w i) (lookupSubst-weaken-c (subBindDrop {y = x} subRefl) τ w i)))
      (trans (substTerm-cons-weaken (envToSubst r f) (substTerm (envToSubst r f) (substTerm τ v)) (lookupSubst τ w i))
      (trans (sym (lookup-composeSubst τ (envToSubst r f) w i))
      (trans (collapse m w i) (sym (lookupSubst-cons-there-c {y = x} (envToSubst r e) (substTerm (envToSubst r e) v) w i))))))

  @0 readback : ∀ {s t} → Pair r s t → unState r t ≡ unState r s
  readback {r = r} (pair {e₂ = f} {τ} {v} {st} m) =
    trans (cong (substTerm (envToSubst r f)) (sym (substTerm-unStack τ st v)))
      (trans (substTerm-comp τ (envToSubst r f) (unStack st v)) (substTerm-ext (collapse m) (unStack st v)))
  @0 extend
    : ∀ {scope : Singleton α} {e₁ : Environment α γ₁} {e₂ : Environment α γ₂} {τ : γ₁ ⇒ γ₂}
        (r : Singleton rγ) (vs : TermS γ₁ rγ)
    → Mirror scope e₁ e₂ τ
    → Mirror scope (extendEnvironmentAux r vs e₁)
                    (extendEnvironmentAux r (substTermS τ vs) e₂)
                    (substExtScopeKeep r τ)
  extend ([] ⟨ refl ⟩) TSNil mirror = mirror
  extend {τ = τ} ((Erased w ∷ r₀) ⟨ refl ⟩) (TSCons v vs) mirror =
    transport (λ ws → Mirror _ (extendEnvironmentAux (r₀ ⟨ refl ⟩) (weakenTermS (subBindDrop {y = w} subRefl) vs) _)
                                    (extendEnvironmentAux (r₀ ⟨ refl ⟩) ws _)
                                    (substExtScopeKeep (r₀ ⟨ refl ⟩) (liftBindSubst {x = w} {y = w} τ)))
              (substTermS-weaken-lift {w' = w} τ vs)
              (extend (r₀ ⟨ refl ⟩) (weakenTermS (subBindDrop {y = w} subRefl) vs) (keep mirror w v))
    where
      @0 substTermS-weaken-lift : {@0 w' : Name} (τ : γ₁ ⇒ γ₂) (ts : TermS γ₁ rγ)
                                → substTermS (liftBindSubst {x = w'} {y = w'} τ) (weakenTermS (subBindDrop {y = w'} subRefl) ts)
                                  ≡ weakenTermS (subBindDrop {y = w'} subRefl) (substTermS τ ts)
      substTermS-weaken-lift _ TSNil         = refl
      substTermS-weaken-lift {w' = w'} τ (TSCons u us) = cong₂ TSCons (substTerm-weaken-lift {x = w'} τ u) (substTermS-weaken-lift {w' = w'} τ us)

@0 Ready : ∀ {s t} → Pair r s t → Set
Ready (pair {e₁ = e} {f} {τ} {v} m) = Visible e f τ v

data Next (Γ : Context α) (rs : Singleton sig) (s t : State α) : Set where
  moves : (t′ : State α) → step Γ rs t ≡ Just t′ → Pair (singScope Γ) s t′ → Next Γ rs s t

-- After resolving old variable lookups, visible steps run in lockstep.
opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep _≈S_
            extendEnvironment extendEnvironmentAux
  @0 transport₂ : ∀ {A B : Set} {x1 y1 : A} {x2 y2 : B} (P : A → B → Set)
                → x1 ≡ y1 → x2 ≡ y2 → P x1 x2 → P y1 y2
  transport₂ _ refl refl q = q

  @0 advance : ∀ {Γ : Context α} {rsig s t s′} (p : Pair (singScope Γ) s t) →
    Ready p → step Γ rsig s ≡ Just s′ → Next Γ rsig s′ t
  advance {Γ = Γ} {rsig} (pair {e₁ = e} {f} {τ} {TVar (⟨ w ⟩ k)} {st} m)
    (sync j h l) q rewrite h with lookupEnvironment e k
  ... | Right v = moves _ (cong (stepVarEnv Γ f (substStack τ st)) l)
    (transport (λ z → Pair (singScope Γ) z _) (just-inj q) (pair m))
  ... | Left i with lookupLet Γ i in g
  ...   | Nothing = case q of λ ()
  ...   | Just body = moves _
    (trans (cong (stepVarEnv Γ f (substStack τ st)) l)
      (trans (cong (stepVarLet f (substStack τ st)) g)
        (cong (λ u → Just (MkState f u (substStack τ st))) (sym (outer m body)))))
    (transport (λ z → Pair (singScope Γ) z _) (just-inj q) (pair m))
  advance (pair {v = TApp _ _} mirror) _ refl =
    moves _ refl (pair mirror)
  advance (pair {v = TProj _ _} mirror) _ refl =
    moves _ refl (pair mirror)
  advance (pair {v = TCase _ _ _ _ _} mirror) _ refl =
    moves _ refl (pair mirror)
  advance (pair {e₂ = e₂} {τ = τ} {v = TLam x b} {st = FApp w ∷ st} mirror) _ refl =
    moves (MkState (e₂ , x ↦ substTerm τ w) (substTerm (liftBindSubst {x = x} {y = x} τ) b)
                    (substStack (liftBindSubst {x = x} {y = x} τ) (weakenStack (subBindDrop {y = x} subRefl) st)))
           (cong (λ s → Just (MkState (e₂ , x ↦ substTerm τ w) (substTerm (liftBindSubst {x = x} {y = x} τ) b) s))
                 (sym (substStack-weaken-lift {w = x} τ st)))
           (pair (keep mirror x w))
  advance (pair {v = TLam _ _} {st = []} _) _ ()
  advance (pair {v = TLam _ _} {st = FProj _ ∷ _} _) _ ()
  advance (pair {v = TLam _ _} {st = FCase _ _ _ _ ∷ _} _) _ ()
  advance (pair {e₂ = e₂} {τ = τ} {v = TLet x u w} {st = st} mirror) _ refl =
    moves (MkState (e₂ , x ↦ substTerm τ u) (substTerm (liftBindSubst {x = x} {y = x} τ) w)
                    (substStack (liftBindSubst {x = x} {y = x} τ) (weakenStack (subBindDrop {y = x} subRefl) st)))
           (cong (λ s → Just (MkState (e₂ , x ↦ substTerm τ u) (substTerm (liftBindSubst {x = x} {y = x} τ) w) s))
                 (sym (substStack-weaken-lift {w = x} τ st)))
           (pair (keep mirror x u))
  advance {rsig = sing sig} (pair {e₂ = e₂} {τ = τ} {v = TDef f} {st = st} mirror) _ eqStep
    with getBody sig f in eqDef
  ... | Nothing with eqStep
  ...   | ()
  advance {rsig = sing sig} (pair {e₂ = e₂} {τ = τ} {v = TDef f} {st = st} mirror) _ eqStep
    | Just body with just-inj eqStep
  ...   | refl =
      moves (MkState e₂ (substTerm τ (weakenTerm subEmpty body)) (substStack τ st))
             (trans (cong (stepDefBody e₂ (substStack τ st)) eqDef)
                    (cong (λ t → Just (MkState e₂ t (substStack τ st))) (sym (substTerm-closed-weaken τ body))))
             (pair mirror)
  advance {Γ = Γ} (pair {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} mirror) _ eqStep
    with decNamesIn d' d in eqDec
  ... | False ⟨ _ ⟩ with eqStep
  ...   | ()
  advance {Γ = Γ} (pair {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} mirror) _ eqStep
    | True ⟨ refl ⟩ with lookupBranch bs c in eqBr
  ... | Nothing with eqStep
  ...   | ()
  advance {Γ = Γ} (pair {e₁ = e₁} {e₂ = e₂} {τ = τ} {v = TDataCon {d = d'} c vs} {st = FCase d r bs m ∷ st} mirror) _ eqStep
    | True ⟨ refl ⟩ | Just (rf , body) with just-inj eqStep
  ...   | refl =
      let eqSing₁ : singTermS vs ≡ rf
          eqSing₁ = singIrrel (singTermS vs) rf
          eqSing₂ : singTermS (substTermS τ vs) ≡ rf
          eqSing₂ = singIrrel (singTermS (substTermS τ vs)) rf
          extended : Mirror (singScope Γ) (extendEnvironment vs e₁) (extendEnvironment (substTermS τ vs) e₂) (substExtScopeKeep rf τ)
          extended = transport₂ (λ r₁ r₂ → Mirror (singScope Γ) (extendEnvironmentAux r₁ vs e₁) (extendEnvironmentAux r₂ (substTermS τ vs) e₂) (substExtScopeKeep rf τ))
                              (sym eqSing₁) (sym eqSing₂) (extend rf vs mirror)
          eqStepΔ : stepCaseDec c e₂ (substTermS τ vs) (substBranches τ bs) (substStack τ st) (decNamesIn d' d)
                    ≡ Just (MkState (extendEnvironment (substTermS τ vs) e₂)
                                    (substTerm (substExtScopeKeep rf τ) body)
                                    (substStack (substExtScopeKeep rf τ) (weakenStack (subExtScope rf subRefl) st)))
          eqStepΔ = trans (cong (stepCaseDec c e₂ (substTermS τ vs) (substBranches τ bs) (substStack τ st)) eqDec)
                          (trans (cong (stepCaseBranch e₂ (substTermS τ vs) (substStack τ st)) (lookupBranch-subst-just τ bs c rf body eqBr))
                                 (cong (λ s → Just (MkState (extendEnvironment (substTermS τ vs) e₂) (substTerm (substExtScopeKeep rf τ) body) s))
                                       (sym (substStack-weaken-ext rf τ st))))
      in moves _ eqStepΔ (pair extended)
  advance (pair {v = TDataCon _ _} {st = []} _) _ ()
  advance (pair {v = TDataCon _ _} {st = FApp _ ∷ _} _) _ ()
  advance (pair {v = TDataCon _ _} {st = FProj _ ∷ _} _) _ ()
  advance (pair {e₂ = e₂} {τ = τ} {v = TRecCon rn' args} {st = FProj {rn = rn} f ∷ st} mirror) _ eqStep
    with decNamesIn rn' rn in eqDec
  ... | False ⟨ _ ⟩ with eqStep
  ...   | ()
  advance (pair {e₂ = e₂} {τ = τ} {v = TRecCon rn' args} {st = FProj {rn = rn} f ∷ st} mirror) _ eqStep
    | True ⟨ refl ⟩ with just-inj eqStep
  ...   | refl =
      moves (MkState e₂ (substTerm τ (lookupNameRinTermS args f)) (substStack τ st))
             (trans (cong (stepProjDec e₂ (substTermS τ args) f (substStack τ st)) eqDec)
                    (cong (λ t → Just (MkState e₂ t (substStack τ st))) (lookupNameRinTermS-subst τ args f)))
             (pair mirror)
  advance (pair {v = TRecCon _ _} {st = []} _) _ ()
  advance (pair {v = TRecCon _ _} {st = FApp _ ∷ _} _) _ ()
  advance (pair {v = TRecCon _ _} {st = FCase _ _ _ _ ∷ _} _) _ ()
  advance (pair {v = TAnn _ _} mirror) _ refl =
    moves _ refl (pair mirror)
  advance (pair {v = TData _ _ _} _) _ ()
  advance (pair {v = TRec _ _} _) _ ()
  advance (pair {v = TPi _ _ _ _} _) _ ()
  advance (pair {v = TSort _} _) _ ()
  advance (pair {v = TLevel} _) _ ()
  advance (pair {v = TLZero} _) _ ()
  advance (pair {v = TLSuc _} _) _ ()
  advance (pair {v = TLMax _ _} _) _ ()
  advance (pair {v = TPrimTy _} _) _ ()
  advance (pair {v = TLit _} _) _ ()


  @0 stuck : ∀ {Γ : Context α} {rsig s t} (p : Pair (singScope Γ) s t) →
    Ready p → step Γ rsig s ≡ Nothing → step Γ rsig t ≡ Nothing
  stuck {Γ = Γ} (pair {e₁ = e} {f} {τ} {TVar (⟨ w ⟩ k)} {st} m)
    (sync j h l) p rewrite h with lookupEnvironment e k
  ... | Right _ = case p of λ ()
  ... | Left i with lookupLet Γ i in g
  ...   | Nothing = trans (cong (stepVarEnv Γ f (substStack τ st)) l) (cong (stepVarLet f (substStack τ st)) g)
  ...   | Just _ = case p of λ ()
  stuck {rsig = sing sig} (pair {v = TDef d} _) _ p with getBody sig d
  ... | Just _ = case p of λ ()
  ... | Nothing = refl
  stuck (pair {e₂ = f} {τ} {TDataCon {d = d′} c vs} {FCase d r bs m ∷ st} _) _ p
    with decNamesIn d′ d
  ... | False ⟨ _ ⟩ = refl
  ... | True ⟨ refl ⟩ with lookupBranch bs c in b
  ...   | Just _ = case p of λ ()
  ...   | Nothing = cong (stepCaseBranch f (substTermS τ vs) (substStack τ st)) (missing τ bs c b)
  stuck (pair {v = TRecCon rn′ args} {FProj {rn = rn} f ∷ st} _) _ p
    with decNamesIn rn′ rn
  ... | True ⟨ refl ⟩ = case p of λ ()
  ... | False ⟨ _ ⟩ = refl
  stuck (pair {v = TDataCon _ _} {[]} _) _ _ = refl
  stuck (pair {v = TDataCon _ _} {FApp _ ∷ _} _) _ _ = refl
  stuck (pair {v = TDataCon _ _} {FProj _ ∷ _} _) _ _ = refl
  stuck (pair {v = TRecCon _ _} {[]} _) _ _ = refl
  stuck (pair {v = TRecCon _ _} {FApp _ ∷ _} _) _ _ = refl
  stuck (pair {v = TRecCon _ _} {FCase _ _ _ _ ∷ _} _) _ _ = refl
  stuck (pair {v = TLam _ _} {[]} _) _ _ = refl
  stuck (pair {v = TLam _ _} {FProj _ ∷ _} _) _ _ = refl
  stuck (pair {v = TLam _ _} {FCase _ _ _ _ ∷ _} _) _ _ = refl
  stuck (pair {v = TData _ _ _} _) _ _ = refl
  stuck (pair {v = TRec _ _} _) _ _ = refl
  stuck (pair {v = TPi _ _ _ _} _) _ _ = refl
  stuck (pair {v = TSort _} _) _ _ = refl
  stuck (pair {v = TLevel} _) _ _ = refl
  stuck (pair {v = TLZero} _) _ _ = refl
  stuck (pair {v = TLSuc _} _) _ _ = refl
  stuck (pair {v = TLMax _ _} _) _ _ = refl
  stuck (pair {v = TPrimTy _} _) _ _ = refl
  stuck (pair {v = TLit _} _) _ _ = refl
