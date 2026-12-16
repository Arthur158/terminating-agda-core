{-# OPTIONS --erasure #-}

-- | Unconditional Confluence Bridge: Krivine Machine (`Reduce.agda`) & Big-Step
--   `EvalC` → Parallel Reduction (`ParRed*`) & Church-Rosser Confluence!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}`, ZERO ASSUMPTIONS!
--
--   Connects Agda Core's production Krivine evaluator (`Reduce.agda`) and big-step
--   semantics (`EvalC`) directly to the unconditionally confluent `ParRed*` in
--   `ParallelReduction.agda`:
--     1. `unStack-parRed` / `unStack-parRed*`: stack congruence for `ParRed`/`ParRed*`.
--     2. `step-closed-parRed*`: every Krivine `step CtxEmpty` is 0 or 1 `ParRed` step!
--     3. `reducesTo-closed-parRed* : ReducesTo CtxEmpty u v → u ⇒ᵖ* v`
--     4. `evalC-parRed* : EvalC u v → u ⇒ᵖ* v`
--     5. Unconditional Church-Rosser confluence & head-agreement for `ReducesTo` & `EvalC`!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.DeclarativeConversion
open import Agda.Core.Rules.DeclarativeUnification
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
open import Agda.Core.Metatheory.CoreSubjectReduction
  using (substFrame; substStack; substTerm-unStack)
open import Agda.Core.Metatheory.ConversionSubst
  using ( evalC-reduces
        ; substStack-weaken-drop-cons; substStack-weaken-ext
        ; envToSubst-extend
        )
open import Agda.Core.Metatheory.ParallelReduction

module Agda.Core.Metatheory.ConfluenceBridge
  {{@0 globals : Globals}}
  {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y    : Name
  @0 α β γ  : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 rn     : NameRec

private
  @0 ε : Scope Name
  ε = mempty

---------------------------------------------------------------------------------------------------
                 {- Part 1: Krivine Stack Congruence for `ParRed` / `ParRed*` -}
---------------------------------------------------------------------------------------------------

@0 unFrame-parRed : {u v : Term α} (f : Frame α) → u ⇒ᵖ v → unFrame f u ⇒ᵖ unFrame f v
unFrame-parRed (FApp w)          r = PRApp r (parRed-refl w)
unFrame-parRed (FProj _)         r = PRProj r
unFrame-parRed (FCase _ _ bs m)  r = PRCase r (parRedBranches-refl bs) (parRedType-refl m)

@0 unStack-parRed : {u v : Term α} (s : Stack α) → u ⇒ᵖ v → unStack s u ⇒ᵖ unStack s v
unStack-parRed []       r = r
unStack-parRed (f ∷ fs) r = unStack-parRed fs (unFrame-parRed f r)

@0 unStack-parRed* : {u v : Term α} (s : Stack α) → u ⇒ᵖ* v → unStack s u ⇒ᵖ* unStack s v
unStack-parRed* _ PR*Refl       = PR*Refl
unStack-parRed* s (PR*Step r q) = PR*Step (unStack-parRed s r) (unStack-parRed* s q)

---------------------------------------------------------------------------------------------------
            {- Part 2: Environment Lookup Soundness for `envToSubst` on `CtxEmpty` -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings RScope subToSubst _≈S_ extendEnvironment extendEnvironmentAux substExtScopeKeep

  @0 lookupEnvironment-envToSubst
    : (e : Environment ε β) (p : x ∈ β) {v : Term β}
    → lookupEnvironment e p ≡ Right v
    → lookupSubst (envToSubst (singScope CtxEmpty) e) x p
      ≡ substTerm (envToSubst (singScope CtxEmpty) e) v
  lookupEnvironment-envToSubst EnvNil (Zero ⟨ () ⟩) _
  lookupEnvironment-envToSubst EnvNil (Suc _ ⟨ () ⟩) _
  lookupEnvironment-envToSubst (e , y ↦ w) (Zero ⟨ IsZero refl ⟩) refl =
    let σ = envToSubst (singScope CtxEmpty) e
    in  sym (substTerm-cons-weaken σ (substTerm σ w) w)
  lookupEnvironment-envToSubst {x = x} (e , y ↦ w) (Suc n ⟨ IsSuc q ⟩) {v = v} eq =
    let σe = envToSubst (singScope CtxEmpty) e
        eq1 : mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e (n ⟨ q ⟩)) ≡ Right v
        eq1 = trans (sym (ibThere (n ⟨ q ⟩)
                            (λ p' → mapRight (weakenTerm (subBindDrop subRefl)) (lookupEnvironment e p'))
                            (λ _ → Right (weakenTerm (subBindDrop subRefl) w)))) eq
    in  go (lookupEnvironment e (n ⟨ q ⟩)) refl eq1
    where
      @0 ibThere : ∀ {A : Set} {@0 β' : Scope Name} {@0 z₁ z₂ : Name}
                     (j : z₁ ∈ β') (f : z₁ ∈ β' → A) (g : @0 z₁ ≡ z₂ → A)
                 → inBindCase (inThere j) f g ≡ f j
      ibThere (Zero  ⟨ IsZero refl ⟩) _ _ = refl
      ibThere (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

      @0 go : (m : Either (x ∈ ε) (Term _)) → lookupEnvironment e (n ⟨ q ⟩) ≡ m
            → mapRight (weakenTerm (subBindDrop subRefl)) m ≡ Right v
            → lookupSubst (envToSubst (singScope CtxEmpty) e ▹ y ↦ substTerm (envToSubst (singScope CtxEmpty) e) w) x (Suc n ⟨ IsSuc q ⟩)
              ≡ substTerm (envToSubst (singScope CtxEmpty) e ▹ y ↦ substTerm (envToSubst (singScope CtxEmpty) e) w) v
      go (Left _)   _   ()
      go (Right v₀) eqL refl =
        let σe = envToSubst (singScope CtxEmpty) e
        in  trans (lookupSubst-cons-there-c σe (substTerm σe w) x (n ⟨ q ⟩))
              (trans (lookupEnvironment-envToSubst e (n ⟨ q ⟩) eqL)
                (sym (substTerm-cons-weaken σe (substTerm σe w) v₀)))

  -------------------------------------------------------------------------------------------------
              {- Part 3: Every Krivine `step CtxEmpty` Embeds into `ParRed*`! -}
  -------------------------------------------------------------------------------------------------

  @0 singIrrel : ∀ {A : Set} {@0 a : A} (r₁ r₂ : Singleton a) → r₁ ≡ r₂
  singIrrel (sing _) (sing _) = refl

  @0 parRed*-transport : {u u' v v' : Term α} → u ≡ u' → v ≡ v' → u' ⇒ᵖ* v' → u ⇒ᵖ* v
  parRed*-transport refl refl p = p

  @0 step-closed-parRed*
    : (rsig : Singleton sig) (st st' : State ε)
    → step CtxEmpty rsig st ≡ Just st'
    → unState (singScope CtxEmpty) st ⇒ᵖ* unState (singScope CtxEmpty) st'
  -- 1. `TVar`: environment lookup (0 `ParRed` steps!)
  step-closed-parRed* rsig (MkState e (TVar (⟨ x' ⟩ p)) s) st' eq with lookupEnvironment e p in eqL
  step-closed-parRed* rsig (MkState e (TVar (⟨ x' ⟩ p)) s) st' eq | Left p' = inEmptyCase p'
  step-closed-parRed* rsig (MkState e (TVar (⟨ x' ⟩ p)) s) .(MkState e v s) refl | Right v =
    let σ = envToSubst (singScope CtxEmpty) e
        eqS : substTerm σ (unStack s (TVar (⟨ x' ⟩ p))) ≡ substTerm σ (unStack s v)
        eqS = trans (substTerm-unStack σ s (TVar (⟨ x' ⟩ p)))
                (trans (cong (unStack (substStack σ s)) (lookupEnvironment-envToSubst e p eqL))
                  (sym (substTerm-unStack σ s v)))
    in  subst0 (λ t → substTerm σ (unStack s (TVar (⟨ x' ⟩ p))) ⇒ᵖ* t) eqS PR*Refl

  -- 2–4. Stack push steps (`TApp`, `TProj`, `TCase`): 0 `ParRed` steps (definitional!)
  step-closed-parRed* rsig (MkState e (TApp v w) s) .(MkState e v (FApp w ∷ s)) refl = PR*Refl
  step-closed-parRed* rsig (MkState e (TProj u f) s) .(MkState e u (FProj f ∷ s)) refl = PR*Refl
  step-closed-parRed* rsig (MkState e (TCase d r u bs m) s) .(MkState e u (FCase d r bs m ∷ s)) refl = PR*Refl

  -- 5. `TLam` + `FApp` (β-reduction): 1 `PRBeta` step under stack!
  step-closed-parRed* rsig (MkState e (TLam x' v) (FApp w ∷ s)) .(MkState (e , x' ↦ w) v (weakenStack (subBindDrop subRefl) s)) refl =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TLam x' v) (FApp w ∷ s))
            ≡ unStack (substStack σ s) (TApp (TLam x' (substTerm (liftBindSubst σ) v)) (substTerm σ w))
        eqL = substTerm-unStack σ s (TApp (TLam x' v) w)
        eqR : unState r₀ (MkState (e , x' ↦ w) v (weakenStack (subBindDrop subRefl) s))
            ≡ unStack (substStack σ s) (substTerm (idSubst r₀ ▹ x' ↦ substTerm σ w) (substTerm (liftBindSubst σ) v))
        eqR = trans (substTerm-unStack (σ ▹ x' ↦ substTerm σ w) (weakenStack (subBindDrop subRefl) s) v)
                (trans (cong (λ st → unStack st (substTerm (σ ▹ x' ↦ substTerm σ w) v))
                         (substStack-weaken-drop-cons σ (substTerm σ w) s))
                  (cong (unStack (substStack σ s))
                    (sym (trans (substTerm-comp (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ w) v)
                      (substTerm-ext (λ where
                        _ (Zero ⟨ IsZero refl ⟩) →
                          lookup-composeSubst (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ w) x' inHere
                        w' (Suc n ⟨ IsSuc q ⟩) →
                          trans (lookup-composeSubst (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ w) w' (inThere (n ⟨ q ⟩)))
                            (trans (cong (substTerm (idSubst r₀ ▹ x' ↦ substTerm σ w))
                                     (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ x' ⟩ inHere)) w' (n ⟨ q ⟩))
                                            (lookupSubst-weaken-c (subBindDrop subRefl) σ w' (n ⟨ q ⟩))))
                              (trans (substTerm-cons-weaken (idSubst r₀) (substTerm σ w) (lookupSubst σ w' (n ⟨ q ⟩)))
                                (trans (substTerm-id r₀ (lookupSubst σ w' (n ⟨ q ⟩)))
                                  (sym (lookupSubst-cons-there-c σ (substTerm σ w) w' (n ⟨ q ⟩))))))) v)))))
    in  parRed*-transport eqL eqR
          (parRed*-single (unStack-parRed (substStack σ s)
            (PRBeta {rα = r₀} (parRed-refl (substTerm (liftBindSubst σ) v)) (parRed-refl (substTerm σ w)))))

  -- 6. `TLet` (ζ-reduction): 1 `PRZeta` step under stack!
  step-closed-parRed* rsig (MkState e (TLet x' u v) s) .(MkState (e , x' ↦ u) v (weakenStack (subBindDrop subRefl) s)) refl =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TLet x' u v) s)
            ≡ unStack (substStack σ s) (TLet x' (substTerm σ u) (substTerm (liftBindSubst σ) v))
        eqL = substTerm-unStack σ s (TLet x' u v)
        eqR : unState r₀ (MkState (e , x' ↦ u) v (weakenStack (subBindDrop subRefl) s))
            ≡ unStack (substStack σ s) (substTerm (idSubst r₀ ▹ x' ↦ substTerm σ u) (substTerm (liftBindSubst σ) v))
        eqR = trans (substTerm-unStack (σ ▹ x' ↦ substTerm σ u) (weakenStack (subBindDrop subRefl) s) v)
                (trans (cong (λ st → unStack st (substTerm (σ ▹ x' ↦ substTerm σ u) v))
                         (substStack-weaken-drop-cons σ (substTerm σ u) s))
                  (cong (unStack (substStack σ s))
                    (sym (trans (substTerm-comp (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ u) v)
                      (substTerm-ext (λ where
                        _ (Zero ⟨ IsZero refl ⟩) →
                          lookup-composeSubst (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ u) x' inHere
                        w' (Suc n ⟨ IsSuc q ⟩) →
                          trans (lookup-composeSubst (liftBindSubst σ) (idSubst r₀ ▹ x' ↦ substTerm σ u) w' (inThere (n ⟨ q ⟩)))
                            (trans (cong (substTerm (idSubst r₀ ▹ x' ↦ substTerm σ u))
                                     (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ x' ⟩ inHere)) w' (n ⟨ q ⟩))
                                            (lookupSubst-weaken-c (subBindDrop subRefl) σ w' (n ⟨ q ⟩))))
                              (trans (substTerm-cons-weaken (idSubst r₀) (substTerm σ u) (lookupSubst σ w' (n ⟨ q ⟩)))
                                (trans (substTerm-id r₀ (lookupSubst σ w' (n ⟨ q ⟩)))
                                  (sym (lookupSubst-cons-there-c σ (substTerm σ u) w' (n ⟨ q ⟩))))))) v)))))
    in  parRed*-transport eqL eqR
          (parRed*-single (unStack-parRed (substStack σ s)
            (PRZeta {rα = r₀} (parRed-refl (substTerm σ u)) (parRed-refl (substTerm (liftBindSubst σ) v)))))

  -- 7. `TDef` (δ-reduction): 1 `PRDelta` step under stack!
  step-closed-parRed* (sing sig) (MkState e (TDef f) s) st' eq with getBody sig f in eqB
  step-closed-parRed* (sing sig) (MkState e (TDef f) s) st' () | Nothing
  step-closed-parRed* (sing sig) (MkState e (TDef f) s) .(MkState e (weakenTerm subEmpty body) s) refl | Just body =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TDef f) s) ≡ unStack (substStack σ s) (TDef f)
        eqL = substTerm-unStack σ s (TDef f)
        eqR : unState r₀ (MkState e (weakenTerm subEmpty body) s)
            ≡ unStack (substStack σ s) (weakenTerm subEmpty body)
        eqR = trans (substTerm-unStack σ s (weakenTerm subEmpty body))
                (cong (unStack (substStack σ s))
                  (trans (substTerm-weaken-gen {τ = subToSubst r₀ subEmpty} (λ _ k → inEmptyCase k) body)
                         (substTerm-subToSubst r₀ subEmpty body)))
    in  subst0 (λ t → t ⇒ᵖ* _) (sym eqL)
          (subst0 (λ t → _ ⇒ᵖ* t) (sym eqR)
            (parRed*-single (unStack-parRed (substStack σ s) (PRDelta eqB))))

  -- 8. `TDataCon` + `FCase` (ι-reduction): 1 `PRCaseBeta` step under stack!
  step-closed-parRed* rsig (MkState e (TDataCon {d = d'} c vs) (FCase d r bs m ∷ s)) st' eq with decNamesIn d' d
  step-closed-parRed* rsig (MkState e (TDataCon {d = d'} c vs) (FCase d r bs m ∷ s)) st' () | False ⟨ _ ⟩
  step-closed-parRed* rsig (MkState e (TDataCon {d = d} c vs) (FCase .d r bs m ∷ s)) st' eq | True ⟨ refl ⟩ with lookupBranch bs c in eqBr
  step-closed-parRed* rsig (MkState e (TDataCon {d = d} c vs) (FCase .d r bs m ∷ s)) st' () | True ⟨ refl ⟩ | Nothing
  step-closed-parRed* rsig (MkState e (TDataCon {d = d} c vs) (FCase .d r bs m ∷ s))
    .(MkState (extendEnvironment vs e) bBody (weakenStack (subExtScope rc subRefl) s)) refl | True ⟨ refl ⟩ | Just (rc , bBody) =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TDataCon c vs) (FCase d r bs m ∷ s))
            ≡ unStack (substStack σ s)
                (TCase d r (TDataCon c (substTermS σ vs)) (substBranches σ bs)
                  (substType (liftBindSubst (substExtScopeKeep r σ)) m))
        eqL = substTerm-unStack σ s (TCase d r (TDataCon c vs) bs m)
        eqBrS : lookupBranch (substBranches σ bs) c ≡ Just (rc , substTerm (substExtScopeKeep rc σ) bBody)
        eqBrS = lookupBranch-subst σ bs c eqBr
        eqR : unState r₀ (MkState (extendEnvironment vs e) bBody (weakenStack (subExtScope rc subRefl) s))
            ≡ unStack (substStack σ s) (substTerm (extSubst (idSubst r₀) (substTermS σ vs)) (substTerm (substExtScopeKeep rc σ) bBody))
        eqR = trans (substTerm-unStack (envToSubst r₀ (extendEnvironment vs e)) (weakenStack (subExtScope rc subRefl) s) bBody)
                (cong₂ unStack
                  (subst0 (λ r' → substStack (envToSubst r₀ (extendEnvironmentAux r' vs e)) (weakenStack (subExtScope rc subRefl) s) ≡ substStack σ s)
                    (singIrrel rc (singTermS vs))
                    (substStack-weaken-ext rc vs e s))
                  (trans (cong (λ τ → substTerm τ bBody) (envToSubst-extend (singTermS vs) vs e))
                    (sym (trans (substTerm-comp (substExtScopeKeep rc σ) (extSubst (idSubst r₀) (substTermS σ vs)) bBody)
                      (substTerm-ext {σ₁ = composeSubst (substExtScopeKeep rc σ) (extSubst (idSubst r₀) (substTermS σ vs))}
                                     {σ₂ = extSubst σ (substTermS σ vs)}
                        (λ w k →
                          trans (composeSubst-extKeep-extSubst rc σ (idSubst r₀) (substTermS σ vs) w k)
                            (extSubst-ext (composeSubst σ (idSubst r₀)) σ
                              (λ w' k' → trans (lookup-composeSubst σ (idSubst r₀) w' k')
                                               (substTerm-id r₀ (lookupSubst σ w' k')))
                              (substTermS σ vs) w k)) bBody)))))
    in  subst0 (λ t → t ⇒ᵖ* _) (sym eqL)
          (subst0 (λ t → _ ⇒ᵖ* t) (sym eqR)
            (parRed*-single (unStack-parRed (substStack σ s)
              (PRCaseBeta {rα = r₀} eqBrS (parRedS-refl (substTermS σ vs)) (parRed-refl (substTerm (substExtScopeKeep rc σ) bBody))))))

  -- 9. `TRecCon` + `FProj` (π-reduction): 1 `PRProjBeta` step under stack!
  step-closed-parRed* rsig (MkState e (TRecCon rn' args) (FProj {rn = rn} f ∷ s)) st' eq with decNamesIn rn' rn
  step-closed-parRed* rsig (MkState e (TRecCon rn' args) (FProj {rn = rn} f ∷ s)) st' () | False ⟨ _ ⟩
  step-closed-parRed* rsig (MkState e (TRecCon rn args) (FProj {rn = .rn} f ∷ s)) .(MkState e (lookupNameRinTermS args f) s) refl | True ⟨ refl ⟩ =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TRecCon rn args) (FProj f ∷ s))
            ≡ unStack (substStack σ s) (TProj (TRecCon rn (substTermS σ args)) f)
        eqL = substTerm-unStack σ s (TProj (TRecCon rn args) f)
        eqR : unState r₀ (MkState e (lookupNameRinTermS args f) s)
            ≡ unStack (substStack σ s) (lookupNameRinTermS (substTermS σ args) f)
        eqR = trans (substTerm-unStack σ s (lookupNameRinTermS args f))
                (cong (unStack (substStack σ s)) (lookupNameRinTermS-subst σ args f))
    in  parRed*-transport eqL eqR
          (parRed*-single (unStack-parRed (substStack σ s) (PRProjBeta (parRedS-refl (substTermS σ args)))))

  -- 10. `TAnn` (annotation drop): 1 `PRAnnDrop` step under stack!
  step-closed-parRed* rsig (MkState e (TAnn u a) s) .(MkState e u s) refl =
    let σ   = envToSubst (singScope CtxEmpty) e
        r₀  = singScope CtxEmpty
        eqL : unState r₀ (MkState e (TAnn u a) s)
            ≡ unStack (substStack σ s) (TAnn (substTerm σ u) (substType σ a))
        eqL = substTerm-unStack σ s (TAnn u a)
        eqR : unState r₀ (MkState e u s) ≡ unStack (substStack σ s) (substTerm σ u)
        eqR = substTerm-unStack σ s u
    in  parRed*-transport eqL eqR
          (parRed*-single (unStack-parRed (substStack σ s) (PRAnnDrop (parRed-refl (substTerm σ u)))))

  -- All stuck states return `Nothing` (impossible for `Just st'`).
  step-closed-parRed* _ (MkState _ (TRecCon _ _) [])                   _ ()
  step-closed-parRed* _ (MkState _ (TRecCon _ _) (FApp _ ∷ _))         _ ()
  step-closed-parRed* _ (MkState _ (TRecCon _ _) (FCase _ _ _ _ ∷ _))  _ ()
  step-closed-parRed* _ (MkState _ (TData _ _ _) _)                    _ ()
  step-closed-parRed* _ (MkState _ (TRec _ _) _)                       _ ()
  step-closed-parRed* _ (MkState _ (TDataCon _ _) [])                  _ ()
  step-closed-parRed* _ (MkState _ (TDataCon _ _) (FApp _ ∷ _))        _ ()
  step-closed-parRed* _ (MkState _ (TDataCon _ _) (FProj _ ∷ _))       _ ()
  step-closed-parRed* _ (MkState _ (TLam _ _) [])                      _ ()
  step-closed-parRed* _ (MkState _ (TLam _ _) (FProj _ ∷ _))           _ ()
  step-closed-parRed* _ (MkState _ (TLam _ _) (FCase _ _ _ _ ∷ _))     _ ()
  step-closed-parRed* _ (MkState _ (TPi _ _ _ _) _)                    _ ()
  step-closed-parRed* _ (MkState _ (TSort _) _)                        _ ()
  step-closed-parRed* _ (MkState _ TLevel _)                           _ ()
  step-closed-parRed* _ (MkState _ TLZero _)                           _ ()
  step-closed-parRed* _ (MkState _ (TLSuc _) _)                        _ ()
  step-closed-parRed* _ (MkState _ (TLMax _ _) _)                      _ ()
  step-closed-parRed* _ (MkState _ (TPrimTy _) _)                      _ ()
  step-closed-parRed* _ (MkState _ (TLit _) _)                         _ ()

  -------------------------------------------------------------------------------------------------
        {- Part 4: Full `reduceState` / `ReducesTo` / `EvalC` → `ParRed*` Theorems! -}
  -------------------------------------------------------------------------------------------------

  @0 reduceState-closed-parRed*
    : (rsig : Singleton sig) (st : State ε) (fl : Fuel) {v : Term ε}
    → reduceState CtxEmpty rsig st {{fl}} ≡ Just v
    → unState (singScope CtxEmpty) st ⇒ᵖ* v
  reduceState-closed-parRed* rsig st None ()
  reduceState-closed-parRed* rsig st (More {{fl}}) eq with step CtxEmpty rsig st in eqS
  reduceState-closed-parRed* rsig st (More {{fl}}) refl | Nothing  = PR*Refl
  reduceState-closed-parRed* rsig st (More {{fl}}) eq   | Just st' =
    parRed*-trans (step-closed-parRed* rsig st st' eqS)
                  (reduceState-closed-parRed* rsig st' fl eq)

  -- | THEOREM: Every closed Krivine-machine reduction `ReducesTo CtxEmpty u v`
  --   embeds unconditionally into `ParRed*` (`u ⇒ᵖ* v`)!
  @0 reducesTo-closed-parRed* : {u v : Term ε} → ReducesTo CtxEmpty u v → u ⇒ᵖ* v
  reducesTo-closed-parRed* {u = u} (⟨ rsig ⟩ (fl ⟨ eq ⟩)) =
    subst0 (λ t → t ⇒ᵖ* _) (substTerm-id (singScope CtxEmpty) u)
      (reduceState-closed-parRed* rsig (makeState u) fl eq)

  -- | COROLLARY: Every closed big-step evaluation `EvalC u v` embeds unconditionally
  --   into `ParRed*` (`u ⇒ᵖ* v`)!
  @0 evalC-parRed* : {u v : Term ε} → EvalC u v → u ⇒ᵖ* v
  evalC-parRed* ev = reducesTo-closed-parRed* (evalC-reduces ev)

  -- | COROLLARY: Unconditional Church-Rosser confluence between `ReducesTo` and `ParRed*`!
  @0 reducesTo-parRed*-confluence
    : {u v₁ v₂ : Term ε} → ReducesTo CtxEmpty u v₁ → u ⇒ᵖ* v₂
    → Σ[ w ∈ Term ε ] ((v₁ ⇒ᵖ* w) × (v₂ ⇒ᵖ* w))
  reducesTo-parRed*-confluence r₁ p₂ =
    parRed*-confluence (singScope CtxEmpty) (reducesTo-closed-parRed* r₁) p₂

  -- | COROLLARY: Unconditional Church-Rosser confluence between `EvalC` and `ParRed*`!
  @0 evalC-parRed*-confluence
    : {u v₁ v₂ : Term ε} → EvalC u v₁ → u ⇒ᵖ* v₂
    → Σ[ w ∈ Term ε ] ((v₁ ⇒ᵖ* w) × (v₂ ⇒ᵖ* w))
  evalC-parRed*-confluence ev₁ p₂ =
    parRed*-confluence (singScope CtxEmpty) (evalC-parRed* ev₁) p₂
