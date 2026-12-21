{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.CoreSubjectReduction using (substStack; inBindCase-there; ctxWk-drop-extend)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (wkLet)
open import Agda.Core.Metatheory.ReductionSubst
open import Agda.Core.Metatheory.ResumedConversion using (trace; simulate; readback; prepend)

module Agda.Core.Metatheory.NeutralImages
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α β γ : Scope Name

-- Definitions may still be inlined. An unbound variable must remain
-- unbound, though its name and position can both change.
record Free (σ : α ⇒ β) (Γ : Context α) (Δ : Context β) : Set where
  constructor free
  field
    @0 image : ∀ {@0 w} (k : w ∈ _) → lookupLet Γ k ≡ Nothing →
      Σ0[ z ∈ Name ] Σ[ j ∈ (z ∈ _) ] (lookupSubst σ w k ≡ TVar (⟨ z ⟩ j) × lookupLet Δ j ≡ Nothing)
open Free public

@0 unit : (Γ : Context α) → Free (idSubst (singScope Γ)) Γ Γ
image (unit Γ) {w} k p = ⟨ w ⟩ (k , substTerm-id (singScope Γ) (TVar (⟨ w ⟩ k)) , p)

@0 compose : ∀ {σ : α ⇒ β} {τ : β ⇒ γ} {Γ Δ Θ} →
  Free σ Γ Δ → Free τ Δ Θ → Free (composeSubst σ τ) Γ Θ
image (compose {σ = σ} {τ} h l) {w} k p =
  let ⟨ z ⟩ (j , a , b) = image h k p
      ⟨ y ⟩ (i , c , d) = image l j b
  in ⟨ y ⟩ (i , trans (lookup-composeSubst σ τ w k) (trans (cong (substTerm τ) a) c) , d)

opaque
  unfolding ScopeThings RScope
  @0 lift : ∀ {@0 x y} {σ : α ⇒ β} {Γ Δ} (a : Type α) (b : Type β) →
    Free σ Γ Δ → Free (liftBindSubst {x = x} {y = y} σ) (Γ , x ∶ a) (Δ , y ∶ b)
  image (lift {y = y} a b h) (Zero ⟨ IsZero refl ⟩) _ = ⟨ y ⟩ (inHere , refl , refl)
  image (lift {α = α} {x = x} {y} {σ} {Γ} {Δ} a b h) {w} (Suc n ⟨ IsSuc k ⟩) p =
    let i = n ⟨ k ⟩
        old = trans (sym (inBindCase-there i (λ q → weakenTerm (subBindDrop subRefl) <$> lookupLet Γ q) (λ _ → Nothing))) p
        ⟨ z ⟩ (j , u , v) = image h i (unmap {m = lookupLet Γ i} old)
        r = subBindDrop {y = y} subRefl
        t = trans (lookupSubst-cons-there-c {y = x} (weakenSubst r σ) (TVar (⟨ y ⟩ inHere)) w i)
              (trans (lookupSubst-weaken-c r σ w i) (cong (weakenTerm r) u))
    in ⟨ z ⟩ (coerce r j , t , trans (wkLet (ctxWk-drop-extend {x = y} Δ b) j) (cong (fmap (weakenTerm r)) v))
    where
    @0 unmap : ∀ {m : Maybe (Term α)} → fmap (weakenTerm (subBindDrop {y = x} subRefl)) m ≡ Nothing → m ≡ Nothing
    unmap {Nothing} _ = refl
    unmap {Just _} ()

  @0 missing : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} (σ : α ⇒ β) (bs : Branches α d cs) (c : NameDataCon d) →
    lookupBranch bs c ≡ Nothing → lookupBranch (substBranches σ bs) c ≡ Nothing
  missing σ BsNil c _ = refl
  missing σ (BsCons (BBranch (sing c′) r t) bs) c p with decNamesInR c′ c
  ... | True ⟨ refl ⟩ = case p of λ ()
  ... | False ⟨ _ ⟩ = missing σ bs c p
  missing σ (BsCons (BAbsurd (sing c′) r) bs) c p with decNamesInR c′ c
  ... | True ⟨ refl ⟩ = refl
  ... | False ⟨ _ ⟩ = missing σ bs c p

  -- A completed run can end with pending eliminations and local bindings.
  -- Transport stuckness of that state before reading it back.
  @0 stuck : ∀ {σ : α ⇒ β} {Γ Δ r s t} → Free σ Γ Δ → StateSubstRel σ s t →
    step Γ r s ≡ Nothing → step Δ r t ≡ Nothing
  stuck {Γ = Γ} {Δ} {r} h (MkStateSubst {e₁ = e} {e₂ = f} {τ}
    {TVar (⟨ w ⟩ k)} {st} rel) p with lookupEnvironment e k in eq
  ... | Right _ = case p of λ ()
  ... | Left j with lookupLet Γ j in l
  ...   | Just _ = case p of λ ()
  ...   | Nothing =
    let ⟨ z ⟩ (i , v , q) = image h j l
        a = trans (envSubst-lookup-left rel k j eq) (cong (weakenTerm (envToSub f)) v)
        b = substStack τ st
    in trans (cong (λ u → step Δ r (MkState f u b)) a)
         (trans (cong (stepVarEnv Δ f b) (lookupEnvironment-envToSub f i))
           (cong (stepVarLet f b) q))
  stuck {r = sing sig} _ (MkStateSubst {v = TDef d} _) p with getBody sig d
  ... | Just _ = case p of λ ()
  ... | Nothing = refl
  stuck _ (MkStateSubst {e₂ = f} {τ} {TDataCon {d = d′} c vs} {FCase d r bs m ∷ st} _) p
    with decNamesIn d′ d
  ... | False ⟨ _ ⟩ = refl
  ... | True ⟨ refl ⟩ with lookupBranch bs c in b
  ...   | Just _ = case p of λ ()
  ...   | Nothing = cong (stepCaseBranch f (substTermS τ vs) (substStack τ st)) (missing τ bs c b)
  stuck _ (MkStateSubst {v = TRecCon rn′ args} {FProj {rn = rn} f ∷ st} _) p
    with decNamesIn rn′ rn
  ... | True ⟨ refl ⟩ = case p of λ ()
  ... | False ⟨ _ ⟩ = refl
  stuck _ (MkStateSubst {v = TDataCon _ _} {[]} _) _ = refl
  stuck _ (MkStateSubst {v = TDataCon _ _} {FApp _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TDataCon _ _} {FProj _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TRecCon _ _} {[]} _) _ = refl
  stuck _ (MkStateSubst {v = TRecCon _ _} {FApp _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TRecCon _ _} {FCase _ _ _ _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TLam _ _} {[]} _) _ = refl
  stuck _ (MkStateSubst {v = TLam _ _} {FProj _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TLam _ _} {FCase _ _ _ _ ∷ _} _) _ = refl
  stuck _ (MkStateSubst {v = TData _ _ _} _) _ = refl
  stuck _ (MkStateSubst {v = TRec _ _} _) _ = refl
  stuck _ (MkStateSubst {v = TPi _ _ _ _} _) _ = refl
  stuck _ (MkStateSubst {v = TSort _} _) _ = refl
  stuck _ (MkStateSubst {v = TLevel} _) _ = refl
  stuck _ (MkStateSubst {v = TLZero} _) _ = refl
  stuck _ (MkStateSubst {v = TLSuc _} _) _ = refl
  stuck _ (MkStateSubst {v = TLMax _ _} _) _ = refl
  stuck _ (MkStateSubst {v = TPrimTy _} _) _ = refl
  stuck _ (MkStateSubst {v = TLit _} _) _ = refl

@0 preserve : ∀ {σ : α ⇒ β} {Γ Δ u v} → Equations σ Γ Δ → Free σ Γ Δ →
  ReducesTo Γ u v → ReducesTo Δ (substTerm σ u) (substTerm σ v)
preserve {σ = σ} {Γ} {Δ} eq h (⟨ r ⟩ (n ⟨ p ⟩)) =
  let (s , path , stop , out) = trace n p
      (t , moves , rel) = simulate eq path (MkStateSubst ESRNil)
      end = trans (readback Γ Δ rel) (cong (substTerm σ) out)
      done = trans (cong (λ m → reduceStep Δ r t m {{None}}) (stuck {r = r} h rel stop)) (cong Just end)
  in ⟨ r ⟩ (prepend moves (More {{None}} ⟨ done ⟩))
