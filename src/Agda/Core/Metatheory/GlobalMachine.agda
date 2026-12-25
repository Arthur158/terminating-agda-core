{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalMachine
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Reduce as R
import Agda.Core.Metatheory.GlobalSubstitution as SubMap
open SubMap p ds rs

module Machine (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = R {{src}} {{old}}
  module B = R {{dst}} {{new}}
  private variable
    @0 β : Scope Name

  opaque
    unfolding term images Globals.AllNameCon ScopeThings RScope extScope R.extendEnvironmentAux
    @0 env : A.Environment α β → B.Environment α β
    env A.EnvNil = B.EnvNil
    env (A.EnvCons e x u) = B.EnvCons (env e) x (term u)

    @0 frame : A.Frame α → B.Frame α
    frame (A.FApp u) = B.FApp (term u)
    frame (A.FProj {rn} f) = B.FProj {rn = rn} f
    frame (A.FCase {x} d r bs a) = B.FCase {x = x} d r (branches bs) (ty a)

    @0 stack : A.Stack α → B.Stack α
    stack [] = []
    stack (f ∷ s) = frame f ∷ stack s

    @0 state : A.State α → B.State α
    state (A.MkState e u s) = B.MkState (env e) (term u) (stack s)

    @0 env-images : (r : Singleton α) (e : A.Environment α β) →
      images (A.envToSubst r e) ≡ B.envToSubst r (env e)
    env-images r A.EnvNil = renaming-images r subRefl
    env-images r (A.EnvCons e x u) rewrite commute (A.envToSubst r e) u | env-images r e = refl

    @0 plug : (f : A.Frame α) (u : Term {{src}} α) →
      term (A.unFrame f u) ≡ B.unFrame (frame f) (term u)
    plug (A.FApp v) u = refl
    plug (A.FProj f) u = refl
    plug (A.FCase d r bs a) u = refl

    @0 plugs : (s : A.Stack α) (u : Term {{src}} α) →
      term (A.unStack s u) ≡ B.unStack (stack s) (term u)
    plugs [] u = refl
    plugs (f ∷ s) u rewrite plugs s (A.unFrame f u) | plug f u = refl

    @0 read-state : (r : Singleton α) (s : A.State α) →
      term (A.unState r s) ≡ B.unState r (state s)
    read-state r (A.MkState e u s)
      rewrite commute (A.envToSubst r e) (A.unStack s u) | env-images r e | plugs s u = refl

    @0 wk-frame : (w : α ⊆ β) (f : A.Frame α) →
      frame (A.weakenFrame w f) ≡ B.weakenFrame w (frame f)
    wk-frame w (A.FApp v) rewrite wk w v = refl
    wk-frame w (A.FProj f) = refl
    wk-frame w (A.FCase {x} d r bs a)
      rewrite wk-branches w bs | wk-ty (subBindKeep {y = x} (subExtScopeKeep r w)) a = refl

    @0 wk-stack : (w : α ⊆ β) (s : A.Stack α) →
      stack (A.weakenStack w s) ≡ B.weakenStack w (stack s)
    wk-stack w [] = refl
    wk-stack w (f ∷ s) rewrite wk-frame w f | wk-stack w s = refl

    @0 inclusion : (e : A.Environment α β) → A.envToSub e ≡ B.envToSub (env e)
    inclusion A.EnvNil = refl
    inclusion (A.EnvCons e x u) rewrite inclusion e = refl

    @0 env-wk : ∀ {X : Set} (w : α ⊆ β) (z : Either X (Term {{src}} α)) →
      mapRight term (mapRight (weakenTerm {{src}} w) z) ≡
      mapRight (weakenTerm {{dst}} w) (mapRight term z)
    env-wk w (Left i) = refl
    env-wk w (Right u) = cong Right (wk w u)

    @0 env-lookup : ∀ {@0 x} (e : A.Environment α β) (i : x ∈ β) →
      mapRight term (A.lookupEnvironment e i) ≡ B.lookupEnvironment (env e) i
    env-lookup A.EnvNil i = refl
    env-lookup (A.EnvCons e x u) (Zero ⟨ IsZero refl ⟩) =
      cong Right (wk (subBindDrop subRefl) u)
    env-lookup (A.EnvCons e x u) (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) =
      trans (env-wk (subBindDrop {y = x} subRefl) (A.lookupEnvironment e (Zero ⟨ IsZero refl ⟩)))
        (cong (mapRight (weakenTerm {{dst}} (subBindDrop subRefl))) (env-lookup e (Zero ⟨ IsZero refl ⟩)))
    env-lookup (A.EnvCons e x u) (Suc (Suc n) ⟨ IsSuc (IsSuc k) ⟩) =
      trans (env-wk (subBindDrop {y = x} subRefl) (A.lookupEnvironment e (Suc n ⟨ IsSuc k ⟩)))
        (cong (mapRight (weakenTerm {{dst}} (subBindDrop subRefl))) (env-lookup e (Suc n ⟨ IsSuc k ⟩)))

    @0 field-lookup : ∀ {@0 r} (us : TermS {{src}} α r) (f : NameInR r) →
      term (lookupNameRinTermS {{src}} us f) ≡ lookupNameRinTermS {{dst}} (args us) f
    field-lookup TSNil (⟨ _ ⟩ (_ ⟨ () ⟩))
    field-lookup (TSCons u us) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) = refl
    field-lookup (TSCons u us) (⟨ y ⟩ (Suc Zero ⟨ IsSucR (IsZeroR refl) ⟩)) =
      field-lookup us (⟨ y ⟩ (Zero ⟨ IsZeroR refl ⟩))
    field-lookup (TSCons u us) (⟨ y ⟩ (Suc (Suc n) ⟨ IsSucR (IsSucR k) ⟩)) =
      field-lookup us (⟨ y ⟩ (Suc n ⟨ IsSucR k ⟩))

    @0 branch-result : ∀ {@0 r} → Maybe (Singleton r × Term {{src}} (α ◂▸ r)) →
      Maybe (Singleton r × Term {{dst}} (α ◂▸ r))
    branch-result Nothing = Nothing
    branch-result (Just (r , u)) = Just (r , term u)

    @0 branch-lookup : ∀ {@0 d cs} (bs : Branches {{src}} α d cs) (c : NameDataCon d) →
      branch-result {α = α} (A.lookupBranch bs c) ≡ B.lookupBranch (branches bs) c
    branch-lookup BsNil c = refl
    branch-lookup (BsCons (BBranch (sing c′) r u) bs) c with decNamesInR c′ c
    ... | True ⟨ refl ⟩ = refl
    ... | False ⟨ _ ⟩ = branch-lookup bs c
    branch-lookup (BsCons (BAbsurd (sing c′) r) bs) c with decNamesInR c′ c
    ... | True ⟨ refl ⟩ = refl
    ... | False ⟨ _ ⟩ = branch-lookup bs c

    @0 extend-aux : ∀ {@0 r} (t : Singleton r) (us : TermS {{src}} β r) (e : A.Environment α β) →
      env (A.extendEnvironmentAux t us e) ≡ B.extendEnvironmentAux t (args us) (env e)
    extend-aux (sing []) TSNil e = refl
    extend-aux (sing (Erased x ∷ xs)) (TSCons u us) e
      rewrite extend-aux (sing xs) (weakenTermS {{src}} (subBindDrop {y = x} subRefl) us) (A.EnvCons e x u)
            | wk-args (subBindDrop {y = x} subRefl) us = refl

    @0 arg-scope : ∀ {@0 r} (us : TermS {{src}} β r) →
      singTermS {{src}} us ≡ singTermS {{dst}} (args us)
    arg-scope TSNil = refl
    arg-scope (TSCons u us) rewrite arg-scope us = refl

    @0 extend-env : ∀ {@0 r} (us : TermS {{src}} β r) (e : A.Environment α β) →
      env (A.extendEnvironment us e) ≡ B.extendEnvironment (args us) (env e)
    extend-env us e rewrite extend-aux (singTermS {{src}} us) us e | arg-scope us = refl

    @0 next : Maybe (A.State α) → Maybe (B.State α)
    next = fmap {{iFunctorMaybe}} state

    @0 result-term : Maybe (Term {{src}} α) → Maybe (Term {{dst}} α)
    result-term = fmap {{iFunctorMaybe}} term

    @0 var-let : (e : A.Environment α β) (s : A.Stack β) (m : Maybe (Term {{src}} α)) →
      next (A.stepVarLet e s m) ≡ B.stepVarLet (env e) (stack s) (result-term m)
    var-let e s Nothing = refl
    var-let e s (Just u) rewrite wk (A.envToSub e) u | inclusion e = refl

    @0 var-env : ∀ {@0 x} (Γ : Context {{src}} α) (e : A.Environment α β) (s : A.Stack β)
      (z : Either (x ∈ α) (Term {{src}} β)) →
      next (A.stepVarEnv Γ e s z) ≡ B.stepVarEnv (context Γ) (env e) (stack s) (mapRight term z)
    var-env Γ e s (Right u) = refl
    var-env Γ e s (Left i) rewrite var-let e s (lookupLet {{src}} Γ i) | let-value Γ i = refl

    @0 def-body : (e : A.Environment α β) (s : A.Stack β) (m : Maybe (Term {{src}} mempty)) →
      next (A.stepDefBody e s m) ≡ B.stepDefBody (env e) (stack s) (result-term m)
    def-body e s Nothing = refl
    def-body {β = β} e s (Just u) rewrite wk (subEmpty {α = β}) u = refl

    @0 select : ∀ {@0 d} {@0 c : NameDataCon d} (e : A.Environment α β)
      (us : TermS {{src}} β (dataFieldScope c)) (s : A.Stack β)
      (m : Maybe (Singleton (dataFieldScope c) × Term {{src}} (β ◂▸ dataFieldScope c))) →
      next (A.stepCaseBranch {d = d} {c = c} e us s m) ≡
      B.stepCaseBranch {d = d} {c = c} (env e) (args us) (stack s) (branch-result {α = β} m)
    select e us s Nothing = refl
    select {β = β} e us s (Just (r , u))
      rewrite extend-env us e | wk-stack (subExtScope r (subRefl {α = β})) s = refl

    @0 cases : ∀ {@0 d} → Branches {{src}} β d (AllNameCon d) → Branches {{dst}} β d (Globals.AllNameCon dst d)
    cases bs = branches bs

    @0 case-dec : ∀ {@0 d′ d} (c : NameDataCon d′) (e : A.Environment α β)
      (us : TermS {{src}} β (dataFieldScope c)) (bs : Branches {{src}} β d (AllNameCon d))
      (s : A.Stack β) (dec : Dec (d′ ≡ d)) →
      next (A.stepCaseDec c e us bs s dec) ≡ B.stepCaseDec c (env e) (args us) (cases bs) (stack s) dec
    case-dec c e us bs s (False ⟨ _ ⟩) = refl
    case-dec c e us bs s (True ⟨ refl ⟩)
      rewrite select {c = c} e us s (A.lookupBranch bs c) | branch-lookup bs c = refl

    @0 proj-dec : ∀ {@0 r′ r} (e : A.Environment α β) (us : TermS {{src}} β (recFieldScope r′))
      (f : NameProj r) (s : A.Stack β) (dec : Dec (r′ ≡ r)) →
      next (A.stepProjDec e us f s dec) ≡ B.stepProjDec (env e) (args us) f (stack s) dec
    proj-dec e us f s (False ⟨ _ ⟩) = refl
    proj-dec e us f s (True ⟨ refl ⟩) rewrite field-lookup us f = refl

    @0 Bodies : Set
    Bodies = (f : NameIn defScope) →
      result-term (getBody {{src}} old f) ≡ getBody {{dst}} new (embed p f)

    @0 advance : Bodies → (Γ : Context {{src}} α) (s : A.State α) →
      next (A.step Γ (sing old) s) ≡ B.step (context Γ) (sing new) (state s)
    advance h Γ (A.MkState e (TVar (⟨ x ⟩ i)) s)
      rewrite var-env Γ e s (A.lookupEnvironment e i) | env-lookup e i = refl
    advance h Γ (A.MkState e (TDef f) s)
      rewrite def-body e s (getBody {{src}} old f) | h f = refl
    advance h Γ (A.MkState e (TApp u v) s) = refl
    advance h Γ (A.MkState e (TProj u f) s) = refl
    advance h Γ (A.MkState e (TCase d r u bs a) s) = refl
    advance h Γ (A.MkState e (TLam x u) (A.FApp v ∷ s))
      rewrite wk-stack (subBindDrop {y = x} subRefl) s = refl
    advance h Γ (A.MkState e (TLet x v u) s)
      rewrite wk-stack (subBindDrop {y = x} subRefl) s = refl
    advance h Γ (A.MkState e (TDataCon {d′} c us) (A.FCase d r bs a ∷ s)) =
      case-dec c e us bs s (decNamesIn d′ d)
    advance h Γ (A.MkState e (TRecCon r′ us) (A.FProj {r} f ∷ s)) =
      proj-dec e us f s (decNamesIn r′ r)
    advance h Γ (A.MkState e (TLam x u) []) = refl
    advance h Γ (A.MkState e (TLam x u) (A.FProj f ∷ s)) = refl
    advance h Γ (A.MkState e (TLam x u) (A.FCase d r′ bs a ∷ s)) = refl
    advance h Γ (A.MkState e (TDataCon c us) []) = refl
    advance h Γ (A.MkState e (TDataCon c us) (A.FApp v ∷ s)) = refl
    advance h Γ (A.MkState e (TDataCon c us) (A.FProj f ∷ s)) = refl
    advance h Γ (A.MkState e (TRecCon r us) []) = refl
    advance h Γ (A.MkState e (TRecCon r us) (A.FApp v ∷ s)) = refl
    advance h Γ (A.MkState e (TRecCon r us) (A.FCase d r′ bs a ∷ s)) = refl
    advance h Γ (A.MkState e (TData d ps is) s) = refl
    advance h Γ (A.MkState e (TRec r ps) s) = refl
    advance h Γ (A.MkState e (TPi q x a b) s) = refl
    advance h Γ (A.MkState e (TSort k) s) = refl
    advance h Γ (A.MkState e (TLevel) s) = refl
    advance h Γ (A.MkState e (TLZero) s) = refl
    advance h Γ (A.MkState e (TLSuc l) s) = refl
    advance h Γ (A.MkState e (TLMax l k) s) = refl
    advance h Γ (A.MkState e (TPrimTy t) s) = refl
    advance h Γ (A.MkState e (TLit l) s) = refl
    advance h Γ (A.MkState e (TAnn u a) s) = refl

    @0 scope : (Γ : Context {{src}} α) → singScope {{src}} Γ ≡ singScope {{dst}} (context Γ)
    scope CtxEmpty = refl
    scope (CtxExtend Γ x a) rewrite scope Γ = refl
    scope (CtxLet Γ x u a) rewrite scope Γ = refl

    @0 evaluate : Bodies → (fl : Fuel) (Γ : Context {{src}} α) (s : A.State α) →
      result-term (A.reduceState Γ (sing old) s {{fl}}) ≡
      B.reduceState (context Γ) (sing new) (state s) {{fl}}
    @0 resume : Bodies → (fl : Fuel) (Γ : Context {{src}} α) (s : A.State α) (m : Maybe (A.State α)) →
      result-term (A.reduceStep Γ (sing old) s m {{fl}}) ≡
      B.reduceStep (context Γ) (sing new) (state s) (next m) {{fl}}
    evaluate h None Γ s = refl
    evaluate h (More {{fl}}) Γ s
      rewrite resume h fl Γ s (A.step Γ (sing old) s) | advance h Γ s = refl
    resume h fl Γ s (Just t) = evaluate h fl Γ t
    resume h fl Γ s Nothing rewrite read-state (singScope {{src}} Γ) s | scope Γ = refl

    @0 reduce-exact : Bodies → (fl : Fuel) (Γ : Context {{src}} α) (u : Term {{src}} α) →
      result-term (A.reduce Γ (sing old) u {{fl}}) ≡
      B.reduce (context Γ) (sing new) (term u) {{fl}}
    reduce-exact h fl Γ u = evaluate h fl Γ (A.makeState u)

    @0 preserves : Bodies → {Γ : Context {{src}} α} {u v : Term {{src}} α} →
      A.ReducesTo Γ u v → B.ReducesTo (context Γ) (term u) (term v)
    preserves h {Γ} {u} (⟨ sing .old ⟩ (fl ⟨ eq ⟩)) =
      ⟨ sing new ⟩ (fl ⟨ trans (sym (reduce-exact h fl Γ u)) (cong result-term eq) ⟩)
