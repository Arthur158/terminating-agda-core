{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalUnification
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α β : Scope Name


open ScopeMap p ds rs

import Agda.Core.Metatheory.GlobalSubstitution as Sub
import Agda.Core.Metatheory.GlobalDeclarations as Decls
import Agda.Core.Metatheory.GlobalMachine as Machine
open Sub p ds rs
module D = Decls p ds rs

import Agda.Core.Metatheory.GlobalStrengthening as Strength
private module S = Strength p ds rs
import Agda.Core.Rules.Unification as U
import Agda.Core.Metatheory.GlobalTermConversion as Conv
import Agda.Core.Metatheory.GlobalCases as Cases
open Cases p ds rs using (repeat-args)
import Agda.Core.Metatheory.CoreSyntaxAlgebra as Algebra

-- Normalize the singleton-step optimization in unifStepsSubst. The tail
-- may be empty, and its context computes its own singleton witness.
module Chain {{@0 g : Globals}} {{@0 sig : Signature}} where
  open U {{g}} {{sig}}
  @0 unique : ∀ {a : Scope Name} (r s : Singleton a) → r ≡ s
  unique (v ⟨ refl ⟩) (.v ⟨ refl ⟩) = refl

  opaque
    unfolding ScopeThings
    @0 right-id : (σ : Subst α β) (r : Singleton β) → composeSubst σ (idSubst r) ≡ σ
    right-id SNil r = refl
    right-id (SCons σ u) r rewrite right-id σ r | Algebra.substTerm-id {{g}} r u = refl

  @0 chain : ∀ {@0 γ r t} {Γ : Context α} {Δ : Context β} {Θ : Context γ}
    {e : TelescopicEq α r} {f : TelescopicEq γ t}
    (q : SwapPos α β) (s : CtxSwap q Γ Δ)
    (z : UnificationSteps Δ (substTelescopicEq (swapPosSubst (singScope Γ) q) e) Θ f) →
    unifStepsSubst (singScope Γ) (UStepsCons (USwap {Ξ = e} q s) z) ≡
      composeSubst (swapPosSubst (singScope Γ) q) (unifStepsSubst (singScope Δ) z)
  chain {Γ = Γ} {Δ} q s UStepsNil = sym (right-id (swapPosSubst (singScope Γ) q) (singScope Δ))
  chain {Γ = Γ} {Δ} q s (UStepsCons _ _) rewrite unique (swapPosSing (singScope Γ) q) (singScope Δ) = refl


module Lift (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = U {{src}} {{old}}
  module B = U {{dst}} {{new}}
  module M = Machine.Machine p ds rs old new
  module L = D.Tables old new

  @0 equations : ∀ {@0 r} → A.TelescopicEq α r → B.TelescopicEq α r
  equations (A.TelEq us vs Δ) = B.TelEq (args us) (args vs) (tel Δ)

  opaque
    unfolding term context tel ScopeThings RScope extScope
    @0 problem : (Γ : Context {{src}} α) (d : NameData) (c : NameDataCon d)
      (r : Singleton (dataFieldScope c)) (ps : TermS {{src}} α (dataParScope d))
      (is : TermS {{src}} α (dataIxScope d)) → L.Data d → L.Con d c →
      equations (A.branchIndexEq Γ (sigData {{src}} old d) (sigCons {{src}} old d c) r ps is) ≡
        B.branchIndexEq (context Γ) (sigData {{dst}} new d) (sigCons {{dst}} new d c) r (args ps) (args is)
    problem {α} Γ d c r ps is (_ , _ , di) (_ , _ , ci)
      rewrite D.indices (weakenTermS {{src}} (subExtScope r subRefl) ps) (termSrepeat {{src}} {α = α} r) ci
            | repeat-args {α} r | wk-args (subExtScope r subRefl) ps
            | wk-args (subExtScope r subRefl) is
            | wk-tel (subExtScope r subRefl) (instDataIxTel {{src}} (sigData {{src}} old d) ps)
            | D.fields ps di = refl

    @0 head-prop : ∀ {@0 r} (Δ : Telescope {{src}} α r) → A.headProp Δ ≡ B.headProp (tel Δ)
    head-prop EmptyTel = refl
    head-prop (ExtendTel _ _ (El (STyp _) _) _) = refl
    head-prop (ExtendTel _ _ (El (SProp _) _) _) = refl
    head-prop (ExtendTel _ _ (El (SSSet _) _) _) = refl
    head-prop (ExtendTel _ _ (El (SInf _) _) _) = refl
    head-prop (ExtendTel _ _ (El (SPropInf _) _) _) = refl
    head-prop (ExtendTel _ _ (El (SSSetInf _) _) _) = refl

    @0 free : ∀ {@0 x} {Γ : Context {{src}} α} {i : x ∈ α} → A.IsCtxVar Γ i → B.IsCtxVar (context Γ) i
    free A.IsVarHere = B.IsVarHere
    free (A.IsVarThereExt v) = B.IsVarThereExt (free v)
    free (A.IsVarThereLet v) = B.IsVarThereLet (free v)

    @0 member : ∀ {@0 r} {u : Term {{src}} α} {us : TermS {{src}} α r} →
      A.InTermS u us → B.InTermS (term u) (args us)
    member A.DirectInTermS = B.DirectInTermS
    member (A.RecInTermS i) = B.RecInTermS (member i)

    @0 occurs : ∀ {x} {u : Term {{src}} α} → A.CycleProof x u → B.CycleProof x (term u)
    occurs (A.BasicCycle c i) = B.BasicCycle c (member i)
    occurs (A.SubCycle c e i) = B.SubCycle c (occurs e) (member i)

    @0 stop : ∀ {@0 r} {Γ : Context {{src}} α} {e : A.TelescopicEq α r} →
      A.UnificationStop Γ e → B.UnificationStop (context Γ) (equations e)
    stop (A.UConflictCon d c k {Ξ = Δ} h ne) = B.UConflictCon d c k (trans (sym (head-prop Δ)) h) ne
    stop (A.UCycleL x v {Ξ = Δ} h i) = B.UCycleL x (free v) (trans (sym (head-prop Δ)) h) (occurs i)
    stop (A.UCycleR x v {Ξ = Δ} h i) = B.UCycleR x (free v) (trans (sym (head-prop Δ)) h) (occurs i)

  module W = Conv.Lift p ds rs old new

  -- Keep the substitution computed by the proof, including after changing
  -- the initial problem by propositional equality.
  record Replay {@0 r s} (Γ : Context {{dst}} α) (e : B.TelescopicEq α r)
    (Γ′ : Context {{dst}} β) (f : B.TelescopicEq β s) (σ : Subst {{dst}} α β) : Set where
    constructor replay
    field
      @0 steps : B.UnificationSteps Γ e Γ′ f
      @0 agrees : σ ≡ B.unifStepsSubst (singScope {{dst}} Γ) steps

  @0 align : ∀ {@0 r s} {Γ Δ : Context {{dst}} α} {e g : B.TelescopicEq α r}
    {Γ′ : Context {{dst}} β} {f : B.TelescopicEq β s} {σ} →
    Γ ≡ Δ → e ≡ g → Replay Γ e Γ′ f σ → Replay Δ g Γ′ f σ
  align refl refl z = z

  @0 position : A.SwapPos α β → B.SwapPos α β
  position A.SPTop = B.SPTop
  position (A.SPBind q) = B.SPBind (position q)

  opaque
    unfolding A.swapPosSubst B.swapPosSubst images term ScopeThings Scope context
    @0 exchange : (r : Singleton α) (q : A.SwapPos α β) →
      images (A.swapPosSubst r q) ≡ B.swapPosSubst r (position q)
    exchange (sing []) ()
    exchange (sing (_ ∷ [])) (A.SPBind ())
    exchange (sing (Erased x ∷ Erased y ∷ r)) A.SPTop
      rewrite wk-images (subBindDrop {y = y} (subBindDrop {y = x} subRefl)) (idSubst {{src}} (sing r))
            | renaming-images (sing r) subRefl = refl
    exchange (sing (Erased x ∷ Erased y ∷ r)) (A.SPBind q)
      rewrite lift-images {x = x} {y = x} (A.swapPosSubst (sing (Erased y ∷ r)) q)
            | exchange (sing (Erased y ∷ r)) q = refl

    @0 swap : ∀ {Γ : Context {{src}} α} {Δ : Context {{src}} β} {q : A.SwapPos α β} →
      A.CtxSwap q Γ Δ → B.CtxSwap (position q) (context Γ) (context Δ)
    swap (A.SwapTop {y = y} {x = x} {ay = a} {ax = b} e)
      rewrite wk-ty (subBindDrop {y = x} subRefl) a =
        B.SwapTop (trans (cong (fmap {{iFunctorMaybe}} ty) e) (S.str-ty (subBindDrop {y = y} subRefl) b))
    swap (A.SwapExt {Γ = Γ} {az = a} {pos = q} s)
      rewrite commute-ty (A.swapPosSubst (singScope {{src}} Γ) q) a
            | exchange (singScope {{src}} Γ) q | M.scope Γ = B.SwapExt (swap s)
    swap (A.SwapLet {Γ = Γ} {uz = u} {az = a} {pos = q} s)
      rewrite commute (A.swapPosSubst (singScope {{src}} Γ) q) u
            | commute-ty (A.swapPosSubst (singScope {{src}} Γ) q) a
            | exchange (singScope {{src}} Γ) q | M.scope Γ = B.SwapLet (swap s)

  opaque
    unfolding ScopeThings RScope
    @0 subst-equations : ∀ {@0 r} (σ : Subst {{src}} α β) (e : A.TelescopicEq α r) →
      equations (A.substTelescopicEq σ e) ≡ B.substTelescopicEq (images σ) (equations e)
    subst-equations σ (A.TelEq us vs Δ)
      rewrite commute-args σ us | commute-args σ vs | commute-tel σ Δ = refl

  @0 Steps : ∀ {@0 r s} {Γ : Context {{src}} α} {e : A.TelescopicEq α r}
    {Γ′ : Context {{src}} β} {f : A.TelescopicEq β s} →
    A.UnificationSteps Γ e Γ′ f → Set
  Steps A.UStepsNil = ⊤
  Steps (A.UStepsCons (A.UDeletion c) rest) = W.Supported c × Steps rest
  Steps (A.UStepsCons (A.URedL _) rest) = Steps rest
  Steps (A.UStepsCons (A.URedR _) rest) = Steps rest
  Steps (A.UStepsCons (A.UTyRed _) rest) = Steps rest
  Steps (A.UStepsCons (A.USwap _ _) rest) = Steps rest
  Steps (A.UStepsCons (A.USolutionL _ _ _ _ _) _) = ⊥
  Steps (A.UStepsCons (A.USolutionR _ _ _ _ _) _) = ⊥
  Steps (A.UStepsCons (A.UInjectivity _ _ _) _) = ⊥
  Steps (A.UStepsCons (A.UInjectivityRec _ _) _) = ⊥

  opaque
    unfolding term tel images A.telescopeDrop B.telescopeDrop ScopeThings RScope
    @0 play : M.Bodies → ∀ {@0 r s} {Γ : Context {{src}} α} {e : A.TelescopicEq α r}
      {Γ′ : Context {{src}} β} {f : A.TelescopicEq β s}
      (z : A.UnificationSteps Γ e Γ′ f) → Steps z →
      Replay (context Γ) (equations e) (context Γ′) (equations f)
        (images (A.unifStepsSubst (singScope {{src}} Γ) z))
    play h {Γ = Γ} A.UStepsNil _ = replay B.UStepsNil
      (trans (renaming-images (singScope {{src}} Γ) subRefl) (cong (idSubst {{dst}}) (M.scope Γ)))
    play h (A.UStepsCons (A.URedL red) rest) i with play h rest i
    ... | replay z eq = replay (B.UStepsCons (B.URedL (M.preserves h red)) z) eq
    play h (A.UStepsCons (A.URedR red) rest) i with play h rest i
    ... | replay z eq = replay (B.UStepsCons (B.URedR (M.preserves h red)) z) eq
    play h (A.UStepsCons (A.UTyRed red) rest) i with play h rest i
    ... | replay z eq = replay (B.UStepsCons (B.UTyRed (M.preserves h red)) z) eq
    play h {Γ = Γ} (A.UStepsCons (A.UDeletion {t₁ = u} {Δ = Δ} c) rest) (j , i) with play h rest i
    ... | replay z eq rewrite D.tail-type (singScope {{src}} Γ) u Δ | M.scope Γ =
      replay (B.UStepsCons (B.UDeletion (W.convert h c j)) z) eq
    play h {Γ = Γ} {e} (A.UStepsCons (A.USwap {Γ' = Δ} q s) rest) i
      rewrite Chain.chain {{src}} {{old}} {e = e} q s rest
            | compose-images (A.swapPosSubst (singScope {{src}} Γ) q) (A.unifStepsSubst (singScope {{src}} Δ) rest)
      with play h rest i
    ... | replay z eq
      rewrite subst-equations (A.swapPosSubst (singScope {{src}} Γ) q) e
            | exchange (singScope {{src}} Γ) q | M.scope Γ =
      replay (B.UStepsCons (B.USwap (position q) (swap s)) z)
        (trans (cong (composeSubst {{dst}} (B.swapPosSubst (singScope {{dst}} (context Γ)) (position q))) eq)
          (sym (Chain.chain {{dst}} {{new}} {e = equations e} (position q) (swap s) z)))
    play h (A.UStepsCons (A.USolutionL _ _ _ _ _) _) ()
    play h (A.UStepsCons (A.USolutionR _ _ _ _ _) _) ()
    play h (A.UStepsCons (A.UInjectivity _ _ _) _) ()
    play h (A.UStepsCons (A.UInjectivityRec _ _) _) ()

  @0 Stops : ∀ {@0 r} {Γ : Context {{src}} α} {e : A.TelescopicEq α r} →
    A.UnificationStops Γ e → Set
  Stops (A.UStop z _) = Steps z

  @0 blocked : M.Bodies → ∀ {@0 r} {Γ : Context {{src}} α} {e : A.TelescopicEq α r}
    {Δ : Context {{dst}} α} {g : B.TelescopicEq α r} →
    context Γ ≡ Δ → equations e ≡ g → (z : A.UnificationStops Γ e) → Stops z →
    B.UnificationStops Δ g
  blocked h refl refl (A.UStop z b) i with play h z i
  ... | replay z′ _ = B.UStop z′ (stop b)
