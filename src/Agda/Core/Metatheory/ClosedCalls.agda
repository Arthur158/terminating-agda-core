{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck using (buildGlobals)
open import Agda.Core.Metatheory.SizeDomain using (Domain)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
import Agda.Core.Metatheory.SelectedCalls as Selected
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.MeasuredArguments as MA

module Agda.Core.Metatheory.ClosedCalls (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Calls {{@0 sig : Signature}} where
  -- Substitution may expose new applications at a variable head. Only
  -- claim preservation of a spine already headed by a global definition.
  @0 spine : ∀ {α} (θ : Subst α mempty) (t : Term α) (us : List (Term α))
    {h args} → unAppsAcc t us ≡ (TDef h , args) →
    unAppsAcc (substTerm θ t) (map (substTerm θ) us) ≡ (TDef h , map (substTerm θ) args)
  spine θ (TApp a b) us eq = spine θ a (b ∷ us) eq
  spine θ (TDef _) us refl = refl
  spine _ (TVar _) _ ()
  spine _ (TData _ _ _) _ ()
  spine _ (TRec _ _) _ ()
  spine _ (TDataCon _ _) _ ()
  spine _ (TRecCon _ _) _ ()
  spine _ (TLam _ _) _ ()
  spine _ (TProj _ _) _ ()
  spine _ (TCase _ _ _ _ _) _ ()
  spine _ (TPi _ _ _ _) _ ()
  spine _ (TSort _) _ ()
  spine _ (TLevel) _ ()
  spine _ (TLZero) _ ()
  spine _ (TLSuc _) _ ()
  spine _ (TLMax _ _) _ ()
  spine _ (TPrimTy _) _ ()
  spine _ (TLit _) _ ()
  spine _ (TLet _ _ _) _ ()
  spine _ (TAnn _ _) _ ()

  module Interpret (D : Domain) {State : Set} (@0 name : State → Nat)
    (@0 measure : State → Measures.VecVal D) (@0 term : State → Term mempty)
    (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set) where
    module R = ST.Run rs {{sig}} D name measure
    module O = MA.Observe D Rank
    open Measures D

    -- Observe the closed invocation once per state. Extra arguments are
    -- preserved by spine equality, even when the matrix has no row for them.
    @0 Ranked : VecVal → Index → Index → List (Term mempty) → Set
    Ranked w i Zero args = ⊤
    Ranked w i (Suc n) [] = ⊤
    Ranked w i (Suc n) (a ∷ args) = Rank a [] (w i) × Ranked w (Suc i) n args

    @0 for-def : VecVal → SigDefinition → List (Term mempty) → Set
    for-def w (FunctionDef b) args = Ranked w (Suc Zero) (funArity b) args
    for-def w AxiomDef _ = ⊥

    @0 describes : State → Term mempty × List (Term mempty) → Set
    describes y (TDef h , args) = (nameInNat h ≡ name y) × for-def (measure y) (getDefinition sig h) args
    describes _ _ = ⊥

    @0 Ready : State → Set
    Ready y = describes y (unAppSpine (term y))

    module Local (g : List CallEdge) (x y : State) (ar : Index)
      {α : Scope Name} (gd : Order) (env : SizeEnv α) (ps : List (PatEq α)) (θ : Subst α mempty) where
      module P = R.At Rank g x y ar gd env ps θ
      module @0 S = P.S

      @0 Supports : Index → List (Term α) → Set
      Supports Zero _ = ⊤
      Supports (Suc _) [] = ⊤
      Supports (Suc n) (a ∷ args) = S.Supported a × Supports n args

      @0 combine : ∀ i n args → Supports n args →
        Ranked (measure y) i n (map (substTerm θ) args) → S.Arguments (measure y) i n args
      combine i Zero args _ _ = S.done
      combine i (Suc n) [] _ _ = S.missing
      combine i (Suc n) (a ∷ args) (p , ps') (r , rs') =
        S.arg p r (combine (Suc i) n args ps' rs')

      data LocalSite {t : Term α} : TermCallsCovered g (name x) ar gd env ps t → Set where
        direct : ∀ {h b def args sp hit rest} →
          O.Env (measure x) env θ → SatOrd gd (measure y Zero) (measure x Zero) →
          Supports (funArity b) args → LocalSite (TCFunCall h b def args sp hit rest)

      @0 realize : ∀ {t} (p : TermCallsCovered g (name x) ar gd env ps t) →
        substTerm θ t ≡ term y → Ready y → LocalSite p → R.G.Related g x y
      realize {t} p@(TCFunCall h b def args sp _ _) eq ready (direct ρ guard support) =
        let shape = trans (cong unAppSpine (sym eq)) (spine θ t [] sp)
            info = transport (describes y) shape ready
            ranks = transport (λ d → for-def (measure y) d (map (substTerm θ) args)) def (snd info)
        in P.realize p ρ guard (P.direct (fst info) (combine (Suc Zero) (funArity b) args support ranks))

    module Edge (g : List CallEdge) (x y : State) (ar : Index) where
      module @0 V = Selected.Select rs {{sig}} {g} {name x} {ar}

      -- Read the actual stored environment and substitution. The target
      -- must be the full invocation of y, including the untracked suffix.
      @0 Site : ∀ {target} → V.Closed target → Set
      Site (V.close {gd = gd} {env} {ps} p θ _) = Local.LocalSite g x y ar gd env ps θ p

      @0 connect : ∀ {target} (c : V.Closed target) →
        target ≡ term y → Ready y → Site c → R.G.Related g x y
      connect (V.close {gd = gd} {env} {ps} p θ same) eq =
        Local.realize g x y ar gd env ps θ p (trans same eq)
