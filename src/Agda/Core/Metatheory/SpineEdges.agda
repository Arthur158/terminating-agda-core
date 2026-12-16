{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck using (buildGlobals)
open import Agda.Core.Metatheory.SpineReplay using (apps; original; Same)
open import Agda.Core.Metatheory.CoreSubjectReduction using (list-append-nil)
open import Agda.Core.Metatheory.SizeDomain using (Domain)
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
import Agda.Core.Metatheory.ClosedCalls as Closed
import Agda.Core.Metatheory.SpineFrames as Frames

module Agda.Core.Metatheory.SpineEdges (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs

module Calls {{@0 sig : Signature}} where
  private
    @0 flatten : ∀ (t : Term mempty) xs ys →
      unAppsAcc (apps t xs) ys ≡ unAppsAcc t (xs ++ ys)
    flatten t [] ys = refl
    flatten t (a ∷ xs) ys = flatten (TApp t a) xs ys

  -- SCSDrop can leave arguments pending outside the covered call.
  -- They are part of the destination even when their rows are unknown.
  @0 full-spine : ∀ {α} (θ : Subst α mempty) (t : Term α) extra {h args} →
    unAppSpine t ≡ (TDef h , args) →
    unAppSpine (apps (substTerm θ t) extra) ≡ (TDef h , map (substTerm θ) args ++ extra)
  full-spine θ t extra {h} {args} sp =
    let prefix = map (substTerm θ) args
    in trans (cong (λ u → unAppSpine (apps u extra)) (sym (original θ t sp)))
        (trans (flatten (apps (TDef h) prefix) extra [])
          (trans (cong (unAppsAcc (apps (TDef h) prefix)) (list-append-nil extra))
                 (flatten (TDef h) prefix extra)))

  module Interpret (D : Domain) {State : Set} (@0 name : State → Nat)
    (@0 measure : State → Measures.VecVal D) (@0 term : State → Term mempty)
    (Rank : Term mempty → List (Term mempty) → Domain.Carrier D → Set) where
    module I = Closed.Calls.Interpret rs {{sig}} D name measure term Rank
    open Measures D

    @0 prefix-ranks : ∀ w i n args extra →
      I.Ranked w i n (args ++ extra) → I.Ranked w i n args
    prefix-ranks w i Zero args extra _ = tt
    prefix-ranks w i (Suc n) [] extra _ = tt
    prefix-ranks w i (Suc n) (a ∷ args) extra (r , rest) =
      r , prefix-ranks w (Suc i) n args extra rest

    module At (g : List CallEdge) (x y : State) (ar : Index) where
      module @0 F = Frames D Rank (measure x) g (name x) ar

      module Local {α} (gd : Order) (env : SizeEnv α) (ps : List (PatEq α))
        (θ : Subst α mempty) where
        module L = I.Local g x y ar gd env ps θ

        data Site {t : Term α} : TermCallsCovered g (name x) ar gd env ps t → Set where
          direct : ∀ {h b def args sp hit rest} →
            SatOrd gd (measure y Zero) (measure x Zero) →
            L.Supports (funArity b) args → Site (TCFunCall h b def args sp hit rest)

        @0 edge : ∀ {t} (p : TermCallsCovered g (name x) ar gd env ps t)
          (extra : List (Term mempty)) → apps (substTerm θ t) extra ≡ term y →
          I.Ready y → I.O.Env (measure x) env θ → Site p → I.R.G.Related g x y
        edge {t} p@(TCFunCall h b def args sp _ _) extra eq ready ρ (direct guard ok) =
          let shape = trans (cong unAppSpine (sym eq)) (full-spine θ t extra sp)
              info = transport (I.describes y) shape ready
              prefix = map (substTerm θ) args
              all = transport (λ d → I.for-def (measure y) d (prefix ++ extra)) def (snd info)
              ranks = prefix-ranks (measure y) (Suc Zero) (funArity b) prefix extra all
          in L.P.realize p ρ guard
            (L.P.direct (fst info) (L.combine (Suc Zero) (funArity b) args ok ranks))

      @0 target : ∀ {src gd} → F.Exit src gd → Term mempty
      target e = apps (substTerm (F.Exit.substitution e) (F.Exit.out-t e)) (F.Exit.args e)

      @0 Direct : ∀ {src gd} → F.Exit src gd → Set
      Direct e = Local.Site (F.Exit.guard e) (F.Exit.out-env e) (F.Exit.out-ps e)
        (F.Exit.substitution e) (F.Exit.coverage e)

      @0 connect : ∀ {src gd} (e : F.Exit src gd) → target e ≡ term y →
        I.Ready y → Direct e → Same src (term y) × I.R.G.Related g x y
      connect {src} e eq ready site =
        transport (Same src) eq (F.Exit.equivalent e) ,
        Local.edge (F.Exit.guard e) (F.Exit.out-env e) (F.Exit.out-ps e)
          (F.Exit.substitution e) (F.Exit.coverage e) (F.Exit.args e) eq ready (F.Exit.valid e) site
