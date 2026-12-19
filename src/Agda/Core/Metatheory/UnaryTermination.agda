{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; enter)
open import Agda.Core.Metatheory.CoreMetatheory using (VecVal; maxNat)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (≤ℕ-refl)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDataCon; EvCAppBeta; EvCDefSome; EvCLam)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.SpineReplay using (open-case; local-let; annotation)
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.FiniteCases as FC

module Agda.Core.Metatheory.UnaryTermination (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  @0 one : Index
  one = Suc Zero

  @0 vector : Nat → Index → Nat
  vector n Zero = zero
  vector n (Suc _) = n

module Run {{@0 sig : Signature}} (d : NameData) (f : NameIn defScope) where
  module D = FC.Family {{ig}} {{sig}} d
  module @0 R = ST.Run rs {{sig}} natural (λ _ → nameInNat f) vector

  module In (g : List CallEdge) where
    private variable
      @0 α : Scope Name
      @0 β : RScope Name
      n : Nat

    -- Check the matrix of the actual call against the accepted graph.
    -- No premise about evaluation, decrease or accessibility at the call.
    @0 linked : SizeEnv α → List (PatEq α) → Term α → Bool
    linked env ps e = edgeInBool (MkCallEdge (nameInNat f) (Suc one) (nameInNat f)
      (buildCallMat OLe one one env ps (e ∷ []))) g

    mutual
      data Body {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) : Term α → Set where
        result : ∀ {e} → D.Expr e → Body env ps e
        recur : ∀ {e} → D.Expr e → linked env ps e ≡ True → Body env ps (TApp (TDef f) e)
        build : ∀ {h} {c : NameDataCon h} {ts} → Children env ps ts →
          Body env ps (TDataCon {d = h} c ts)
        cast : ∀ {e A} → Body env ps e → Body env ps (TAnn e A)
        local-bind : ∀ {x e b} → D.Expr e →
          Body (SEExtend (termSizeRow one env ps e) env)
            (weakenPatEqs (subBindDrop subRefl) ps) b → Body env ps (TLet x e b)
        split : ∀ {x r m i} {bs : Branches α d (AllNameCon d)} →
          Arms env ps i bs → Body env ps (TCase {x = x} d r (TVar i) bs m)

      data Children {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) :
        ∀ {@0 β} → TermS α β → Set where
        nil : Children env ps TSNil
        cons : ∀ {@0 x β} {e} {ts : TermS α β} → Body env ps e → Children env ps ts →
          Children env ps (TSCons {x = x} e ts)

      data Arms {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) (i : NameIn α) :
        ∀ {@0 cs : RScope (NameDataCon d)} → Branches α d cs → Set where
        end : Arms env ps i BsNil
        arm : ∀ {c : NameDataCon d} {@0 cs : RScope (NameDataCon d)}
          {r : Singleton (dataFieldScope c)} {b : Term (α ◂▸ dataFieldScope c)} {bs : Branches α d cs} →
          Body (extendSizeEnvR r (descRow (lookupSizeEnv env i)) env)
            (branchPatEqs d c r (Just i) ps) b →
          Arms env ps i bs → Arms env ps i (BsCons (BBranch (sing c) r b) bs)


    -- A successful inspection produces the structural program proof.
    -- A call must be to this definition and its exact matrix must occur.
    private
      @0 yes? : (b : Bool) → Maybe (b ≡ True)
      yes? True = Just refl
      yes? False = Nothing

    mutual
      @0 inspect : (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Body env ps e)
      inspect env ps (TApp (TDef h) e) with decNamesIn f h
      ... | False ⟨ _ ⟩ = Nothing
      ... | True ⟨ refl ⟩ = recur <$> D.inspect e <*> yes? (linked env ps e)
      inspect env ps (TDataCon c ts) = build <$> inspect-children env ps ts
      inspect env ps (TAnn e A) = cast <$> inspect env ps e
      inspect env ps (TLet x e b) = local-bind <$> D.inspect e <*>
        inspect (SEExtend (termSizeRow one env ps e) env)
          (weakenPatEqs (subBindDrop subRefl) ps) b
      inspect env ps (TCase h r (TVar i) bs m) with decNamesIn d h
      ... | False ⟨ _ ⟩ = Nothing
      ... | True ⟨ refl ⟩ = split <$> inspect-arms env ps i bs
      inspect env ps e = result <$> D.inspect e

      @0 inspect-children : (env : SizeEnv α) (ps : List (PatEq α)) (ts : TermS α β) →
        Maybe (Children env ps ts)
      inspect-children env ps TSNil = Just nil
      inspect-children env ps (TSCons e ts) = cons <$> inspect env ps e <*> inspect-children env ps ts

      @0 inspect-arms : ∀ {cs : RScope (NameDataCon d)} (env : SizeEnv α) (ps : List (PatEq α))
        (i : NameIn α) (bs : Branches α d cs) → Maybe (Arms env ps i bs)
      inspect-arms env ps i BsNil = Just end
      inspect-arms env ps i (BsCons (BAbsurd _ _) _) = Nothing
      inspect-arms env ps i (BsCons (BBranch (sing c) r b) bs) =
        arm <$> inspect (extendSizeEnvR r (descRow (lookupSizeEnv env i)) env)
          (branchPatEqs d c r (Just i) ps) b <*> inspect-arms env ps i bs

    module Step (n : Nat)
        (@0 descend : ∀ k → R.G.Related g n k → ∀ t → D.Tree t k → FI.Data (TApp (TDef f) t)) where
      mutual
        @0 run : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
          H.Frame env ps θ (vector n) → D.Inputs θ →
          ∀ e → Body env ps e → FI.Data (substTerm θ e)
        run θ F ρ e (result p) with D.close θ ρ e p
        ... | k , t = k , D.finite t
        run {env = env} {ps} θ F ρ (TApp _ e) (recur p hit) with D.close θ ρ e p
        ... | k , t = descend k
          (R.G.realize (Suc one) (buildCallMat OLe one one env ps (e ∷ [])) hit
            (H.At.matrix one env ps θ (vector n) F (vector k) OLe one (e ∷ [])
              ≤ℕ-refl (D.finite t , tt)))
          (substTerm θ e) t
        run θ F ρ (TDataCon c ts) (build cs) with children θ F ρ ts cs
        ... | k , kids = k , H.node EvCDataCon kids
        run θ F ρ (TAnn e A) (cast p) = FI.rewind annotation (run θ F ρ e p)
        run {env = env} {ps} θ F ρ (TLet x e b) (local-bind p q) with D.close θ ρ e p
        ... | k , t = FI.rewind (local-let θ e b)
          (run (θ ▹ x ↦ substTerm θ e) (H.At.let-body one env ps θ (vector n) F e (D.finite t))
            (D.extend {θ = θ} {x = x} ρ (k , t)) b q)
        run θ F ρ (TCase {x = x} _ r (TVar i) bs m) (split arms) with ρ i
        ... | k , D.node {c} {ts} ev kids =
          choose θ F ρ i c ts ev kids bs arms (FC.present c)
            (λ rf b hit → FI.rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ (TVar i) c ev hit))

        @0 children : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
          H.Frame env ps θ (vector n) → D.Inputs θ →
          (ts : TermS α β) → Children env ps ts → Σ[ k ∈ Nat ] H.Forest (substTermS θ ts) k
        children θ F ρ TSNil nil = zero , H.nil
        children θ F ρ (TSCons e es) (cons p ps) with run θ F ρ e p | children θ F ρ es ps
        ... | m , q | k , qs = maxNat (suc m) k , H.cons q qs

        @0 choose : ∀ {A : Set} {env : SizeEnv α} {ps k} {cs : RScope (NameDataCon d)}
          (θ : Subst α mempty) → H.Frame env ps θ (vector n) → D.Inputs θ →
          (i : NameIn α) (c : NameDataCon d) (ts : TermS mempty (dataFieldScope c)) →
          EvalC (substTerm θ (TVar i)) (TDataCon {d = d} c ts) → D.Trees ts k →
          (bs : Branches α d cs) → Arms env ps i bs → FC.Member c cs →
          (∀ rf b → lookupBranch bs c ≡ Just (rf , b) → FI.Data (substTerm (extSubst θ ts) b) → A) → A
        choose θ F ρ i c ts ev kids BsNil end member k = ⊥-elim (D.absent member)
        choose {env = env} {ps} θ F ρ i c ts ev kids (BsCons (BBranch (sing h) r b) bs)
          (arm p rest) member k with decNamesInR h c
        ... | False ⟨ neq ⟩ = choose θ F ρ i c ts ev kids bs rest (D.skip neq member) k
        ... | True ⟨ refl ⟩ = k r b refl (run (extSubst θ ts)
          (H.At.split one env ps θ (vector n) F d c r ts i ev (D.forest kids))
          (D.enter {θ = θ} r ts ρ kids) b p)


    @0 Program : ∀ {x} → Term (mempty ▸ x) → Set
    Program {x} b = Body (SEExtend {x = x} (unitRow Zero one) SEEmpty) [] b

    -- The only recursive dependency is accessibility of a graph edge.
    -- The step interpreter supplies both membership and matrix satisfaction.
    @0 execute : ∀ {x} {b : Term (mempty ▸ x)} → getBody sig f ≡ Just (TLam x b) →
      Program b → ∀ k → Access (R.G.Related g) k →
      ∀ t → D.Tree t k → FI.Data (TApp (TDef f) t)
    execute {x} {b} def p k (enter rec) t input
      with Step.run k (λ j edge → execute def p j (rec j edge))
        (SNil ▹ x ↦ t)
        (H.At.parameter one SEEmpty [] SNil (vector k) (H.empty (vector k)) Zero t (D.finite input))
        (D.extend {θ = SNil} {x = x} D.empty (k , input)) b p
    ... | h , H.node ev kids = h , H.node (EvCAppBeta (EvCDefSome def EvCLam) ev) kids

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    @0 graph : List CallEdge
    graph = R.graph (R.certificate s)
    module @0 B = In graph

    @0 total : ∀ {x} {b : Term (mempty ▸ x)} → getBody sig f ≡ Just (TLam x b) →
      B.Program b → ∀ t → D.Value t → FI.Data (TApp (TDef f) t)
    total def p t (k , input) = B.execute def p k
      (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) k) t input

    @0 Total : Set
    Total = ∀ t → D.Value t → FI.Data (TApp (TDef f) t)

    @0 certify : Maybe Total
    certify with getBody sig f in def
    ... | Just (TLam x b) = total def <$> B.inspect (SEExtend {x = x} (unitRow Zero one) SEEmpty) [] b
    ... | _ = Nothing
