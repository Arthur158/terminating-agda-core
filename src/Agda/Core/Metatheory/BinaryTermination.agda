{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; enter)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvCAppBeta; EvCDefSome; EvCLam)
open import Agda.Core.Metatheory.SpineReplay using (beta)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.FiniteCases as FC

import Agda.Core.Metatheory.UnaryTermination as U

module Agda.Core.Metatheory.BinaryTermination (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  one : Index
  one = Suc Zero

  two : Index
  two = Suc one

  -- Column zero is the guard. Parameter columns follow application
  -- order, even though the last binder has de Bruijn index zero.
  @0 vector : Nat × Nat → Index → Nat
  vector p Zero = zero
  vector p (Suc Zero) = fst p
  vector p (Suc (Suc _)) = snd p

  @0 call : ∀ {@0 α} → NameIn defScope → Term α → Term α → Term α
  call h a b = TApp (TApp (TDef h) a) b

open module Shared = U rs public using (Listed; first; later; find)

module Group {{@0 sig : Signature}} (d : NameData) (fs : List (NameIn defScope)) where
  module D = FC.Family {{ig}} {{sig}} d
  module @0 R = ST.Run rs {{sig}} natural {NameIn defScope × (Nat × Nat)}
    (λ s → nameInNat (fst s)) (λ s → vector (snd s))

  module In (g : List CallEdge) (f : NameIn defScope) where
    private variable
      @0 α : Scope Name

    -- Check the matrix of the actual call against the accepted graph.
    -- No premise about evaluation, decrease or accessibility at the call.
    @0 linked : NameIn defScope → SizeEnv α → List (PatEq α) → Term α → Term α → Bool
    linked h env ps e a = edgeInBool (MkCallEdge (nameInNat f) (Suc two) (nameInNat h)
      (buildCallMat OLe two two env ps (e ∷ a ∷ []))) g

    private
      @0 yes? : (b : Bool) → Maybe (b ≡ True)
      yes? True = Just refl
      yes? False = Nothing

    data Call {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) : Term α → Set where
      recur : ∀ {h e a} → Listed h fs → D.Expr e → D.Expr a → linked h env ps e a ≡ True →
        Call env ps (TApp (TApp (TDef h) e) a)

    @0 inspect-call : (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Call env ps e)
    inspect-call env ps (TApp (TApp (TDef h) e) a) =
      recur <$> find h fs <*> D.inspect e <*> D.inspect a <*> yes? (linked h env ps e a)
    inspect-call _ _ _ = Nothing

    open Shared.Traversal {{sig}} d two Call inspect-call public hiding (module D)

    module Step (n : Nat × Nat)
        (@0 descend : ∀ h → Listed h fs → ∀ k → R.G.Related g (f , n) (h , k) →
          ∀ t u → D.Tree t (fst k) → D.Tree u (snd k) → FI.Data (call h t u)) where
        @0 resume : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
          H.Frame env ps θ (vector n) → D.Inputs θ → ∀ e → Call env ps e → FI.Data (substTerm θ e)
        resume {env = env} {ps} θ F ρ (TApp (TApp _ e) a) (recur {h} member p q hit)
          with D.close θ ρ e p | D.close θ ρ a q
        ... | k , t | l , u = descend h member (k , l)
          (R.G.realize (Suc two) (buildCallMat OLe two two env ps (e ∷ a ∷ [])) hit
            (H.At.matrix two env ps θ (vector n) F (vector (k , l)) OLe two (e ∷ a ∷ [])
              ≤ℕ-refl (D.finite t , D.finite u , tt)))
          (substTerm θ e) (substTerm θ a) t u

        open Walk (vector n) resume public

    @0 start : ∀ {@0 x y} → SizeEnv ((mempty ▸ x) ▸ y)
    start = SEExtend (unitRow one two) (SEExtend (unitRow Zero two) SEEmpty)

    data MemberBody : Set where
      stored : ∀ {x y} {b : Term ((mempty ▸ x) ▸ y)} →
        getBody sig f ≡ Just (TLam x (TLam y b)) → Body start [] b → MemberBody

    @0 read-definition : Maybe MemberBody
    read-definition with getBody sig f in def
    ... | Just (TLam x (TLam y b)) = stored def <$> inspect start [] b
    ... | _ = Nothing

  module Table (g : List CallEdge) where
    -- Only the remaining list shrinks. Forward and backward calls both
    -- use the original fs, so this lookup is independent of list order.
    @0 Entries : List (NameIn defScope) → Set
    Entries names = ∀ h → Listed h names → In.MemberBody g h

    @0 collect : ∀ names → Maybe (Entries names)
    collect [] = Just (λ h ())
    collect (h ∷ rest) = do
      p ← In.read-definition g h
      ps ← collect rest
      Just (λ where .h first → p ; k (later i) → ps k i)

    @0 execute : Entries fs → ∀ f → In.MemberBody g f → ∀ k →
      Access (R.G.Related g) (f , k) → ∀ t u →
      D.Tree t (fst k) → D.Tree u (snd k) → FI.Data (call f t u)
    execute table f (In.stored {x} {y} {b} def p) k (enter rec) t u a c =
      let θ = SNil ▹ x ↦ t
          v = vector k
          frame = H.At.parameter two SEEmpty [] SNil v (H.empty v) {x = x} Zero t (D.finite a)
          inputs = D.extend {θ = SNil} {x = x} D.empty (fst k , a)
          out = In.Step.run g f k
            (λ h i j edge → execute table h (table h i) j (rec (h , j) edge))
            (θ ▹ y ↦ u)
            (H.At.parameter two (SEExtend (unitRow Zero two) SEEmpty) [] θ v frame one u (D.finite c))
            (D.extend {θ = θ} {x = y} inputs (snd k , c)) b p
      in finish (FI.rewind (beta θ b u) out)
      where
        @0 finish : FI.Data (TApp (substTerm (SNil ▹ x ↦ t) (TLam y b)) u) → FI.Data (call f t u)
        finish (h , H.node (EvCAppBeta EvCLam ev) kids) =
          h , H.node (EvCAppBeta (EvCAppBeta (EvCDefSome def EvCLam) EvCLam) ev) kids

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    @0 graph : List CallEdge
    graph = R.graph (R.certificate s)
    module @0 T = Table graph

    @0 Total : Set
    Total = ∀ f → Listed f fs → ∀ t u → D.Value t → D.Value u → FI.Data (call f t u)

    @0 total : T.Entries fs → Total
    total table f i t u (k , a) (l , b) = T.execute table f (table f i) (k , l)
      (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) (f , k , l)) t u a b

    @0 certify : Maybe Total
    certify = total <$> T.collect fs

    -- Given the group certificate, check both the requested entry point
    -- and the closed argument. No user-supplied height or evaluation.
    @0 invoke : Total → ∀ f t u → Maybe (FI.Data (call f t u))
    invoke all f t u = do
      i ← find f fs
      p ← D.inspect t
      q ← D.inspect u
      Just (all f i t u (transport D.Value (substTerm-SNil-id t) (D.close SNil D.empty t p))
        (transport D.Value (substTerm-SNil-id u) (D.close SNil D.empty u q)))
