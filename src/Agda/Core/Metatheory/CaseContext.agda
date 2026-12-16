{-# OPTIONS --erasure #-}

-- A closed case frame can wait below the entire Krivine computation
-- of its scrutinee, even as the machine extends the environment.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.ReductionSubst using (stuck-whnf-focus; IsStableWHNF)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)

module Agda.Core.Metatheory.CaseContext
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β : Scope Name

@0 Runs : State mempty → Term mempty → Set
Runs st v = Σ[ f ∈ Fuel ] reduceState CtxEmpty (sing sig) st {{f}} ≡ Just v

module Under (k : ∀ {@0 α} → Frame α)
  (natural : ∀ {@0 α β} (p : α ⊆ β) → weakenFrame p k ≡ k) where

  private
    @0 push : Stack α → Stack α
    push [] = k ∷ []
    push (x ∷ s) = x ∷ push s

    @0 lift-stack : (p : α ⊆ β) (s : Stack α)
      → weakenStack p (push s) ≡ push (weakenStack p s)
    lift-stack p [] = cong (λ x → x ∷ []) (natural p)
    lift-stack p (x ∷ s) = cong (λ t → weakenFrame p x ∷ t) (lift-stack p s)

    @0 add : State mempty → State mempty
    add (MkState e u s) = MkState e u (push s)

    @0 advance : (st : State mempty) {st' : State mempty}
      → step CtxEmpty (sing sig) st ≡ Just st'
      → step CtxEmpty (sing sig) (add st) ≡ Just (add st')
    advance (MkState e (TVar (⟨ x ⟩ p)) s) h with lookupEnvironment e p
    ... | Left q with lookupLet CtxEmpty q
    ...   | Nothing with h
    ...     | ()
    advance (MkState e (TVar _) s) refl | Left q | Just u = refl
    advance (MkState e (TVar _) s) refl | Right u = refl
    advance (MkState e (TApp _ _) s) refl = refl
    advance (MkState e (TProj _ _) s) refl = refl
    advance (MkState e (TCase _ _ _ _ _) s) refl = refl
    advance (MkState e (TAnn _ _) s) refl = refl
    advance (MkState e (TLam _ _) []) ()
    advance (MkState e (TLam x v) (FApp w ∷ s)) refl =
      cong (λ t → Just (MkState (e , x ↦ w) v t)) (lift-stack (subBindDrop subRefl) s)
    advance (MkState e (TLam _ _) (FProj _ ∷ _)) ()
    advance (MkState e (TLam _ _) (FCase _ _ _ _ ∷ _)) ()
    advance (MkState e (TLet x v w) s) refl =
      cong (λ t → Just (MkState (e , x ↦ v) w t)) (lift-stack (subBindDrop subRefl) s)
    advance (MkState e (TDef f) s) h with getBody sig f
    ... | Nothing with h
    ...   | ()
    advance (MkState e (TDef f) s) refl | Just _ = refl
    advance (MkState e (TDataCon {d = d} c vs) (FCase d' r bs m ∷ s)) h
      with decNamesIn d d'
    ... | False ⟨ _ ⟩ with h
    ...   | ()
    advance (MkState e (TDataCon c vs) (FCase _ r bs m ∷ s)) h | True ⟨ refl ⟩
      with lookupBranch bs c
    ... | Nothing with h
    ...   | ()
    advance (MkState e (TDataCon c vs) (FCase _ r bs m ∷ s)) refl
      | True ⟨ refl ⟩ | Just (rc , v) =
      cong (λ t → Just (MkState (extendEnvironment vs e) v t)) (lift-stack (subExtScope rc subRefl) s)
    advance (MkState e (TRecCon rn args) (FProj {rn = sn} f ∷ s)) h with decNamesIn rn sn
    ... | False ⟨ _ ⟩ with h
    ...   | ()
    advance (MkState e (TRecCon rn args) (FProj f ∷ s)) refl | True ⟨ refl ⟩ = refl
    advance (MkState _ (TDataCon _ _) []) ()
    advance (MkState _ (TDataCon _ _) (FApp _ ∷ _)) ()
    advance (MkState _ (TDataCon _ _) (FProj _ ∷ _)) ()
    advance (MkState _ (TRecCon _ _) []) ()
    advance (MkState _ (TRecCon _ _) (FApp _ ∷ _)) ()
    advance (MkState _ (TRecCon _ _) (FCase _ _ _ _ ∷ _)) ()
    advance (MkState _ (TData _ _ _) _) ()
    advance (MkState _ (TRec _ _) _) ()
    advance (MkState _ (TPi _ _ _ _) _) ()
    advance (MkState _ (TSort _) _) ()
    advance (MkState _ (TLevel) _) ()
    advance (MkState _ (TLZero) _) ()
    advance (MkState _ (TLSuc _) _) ()
    advance (MkState _ (TLMax _ _) _) ()
    advance (MkState _ (TPrimTy _) _) ()
    advance (MkState _ (TLit _) _) ()

  module Select (d : NameData) (c : NameDataCon d) (w : Term mempty)
    (finish : ∀ {@0 α} (e : Environment mempty α) (us : TermS α (dataFieldScope c))
       → Runs (MkState e (TDataCon c us) (k ∷ [])) w) where

    private
      @0 resume : ∀ {vs} (e : Environment mempty α) (u : Term α)
        → IsStableWHNF u
        → substTerm (envToSubst (singScope CtxEmpty) e) u ≡ TDataCon c vs
        → Runs (MkState e u (k ∷ [])) w
      resume e (TVar _) () _
      resume e (TDataCon _ us) _ refl = finish e us
      resume e (TDef _) _ ()
      resume e (TApp _ _) _ ()
      resume e (TProj _ _) _ ()
      resume e (TCase _ _ _ _ _) _ ()
      resume e (TLet _ _ _) _ ()
      resume e (TAnn _ _) _ ()
      resume e (TLam _ _) _ ()
      resume e (TRecCon _ _) _ ()
      resume e (TData _ _ _) _ ()
      resume e (TRec _ _) _ ()
      resume e (TPi _ _ _ _) _ ()
      resume e (TSort _) _ ()
      resume e (TLevel) _ ()
      resume e (TLZero) _ ()
      resume e (TLSuc _) _ ()
      resume e (TLMax _ _) _ ()
      resume e (TPrimTy _) _ ()
      resume e (TLit _) _ ()

      @0 run : ∀ {vs} (f : Fuel) (st : State mempty)
        → reduceState CtxEmpty (sing sig) st {{f}} ≡ Just (TDataCon c vs)
        → Runs (add st) w
      run None _ ()
      run (More {{f}}) st h with step CtxEmpty (sing sig) st in eq
      ... | Just st' with run f st' h
      ...   | n , q = More {{n}} , trans
        (cong (λ ms → reduceStep CtxEmpty (sing sig) (add st) ms {{n}}) (advance st eq)) q
      run (More {{f}}) st@(MkState e u s) h | Nothing
        with stuck-whnf-focus {Γ = CtxEmpty} {rsig = sing sig} {e₁ = e} {v₁ = u} {st₁ = s}
          eq (transport IsStableWHNF (sym (just-inj h)) tt)
      ... | refl , stable = resume e u stable (just-inj h)

    @0 select : ∀ {v vs} → ReducesTo CtxEmpty v (TDataCon c vs)
      → Runs (MkState EnvNil v (k ∷ [])) w
    select {v} (⟨ sing sig₀ ⟩ (f ⟨ h ⟩)) = run f (makeState {{sig = sig₀}} v) h
