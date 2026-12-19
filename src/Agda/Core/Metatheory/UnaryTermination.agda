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
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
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

  one : Index
  one = Suc Zero

  @0 vector : Nat → Index → Nat
  vector n Zero = zero
  vector n (Suc _) = n

-- A recursive call may only jump to a definition whose body will be
-- checked against the very same group. Names carry their scope index.
data Listed (f : NameIn defScope) : List (NameIn defScope) → Set where
  first : ∀ {fs} → Listed f (f ∷ fs)
  later : ∀ {h fs} → Listed f fs → Listed f (h ∷ fs)

@0 find : ∀ f fs → Maybe (Listed f fs)
find f [] = Nothing
find f (h ∷ fs) with decNamesIn f h
... | True ⟨ refl ⟩ = Just first
... | False ⟨ _ ⟩ = later <$> find f fs

module Traversal {{@0 sig : Signature}} (d : NameData) (ar : Index)
    (Call : ∀ {@0 α} → SizeEnv α → List (PatEq α) → Term α → Set)
    (@0 inspect-call : ∀ {@0 α} (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) →
      Maybe (Call env ps e)) where
  module D = FC.Family {{ig}} {{sig}} d
  private variable
    @0 α : Scope Name
    @0 β : RScope Name

  mutual
    data Body {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) : Term α → Set where
      result : ∀ {e} → D.Expr e → Body env ps e
      jump : ∀ {e} → Call env ps e → Body env ps e
      build : ∀ {h} {c : NameDataCon h} {ts} → Children env ps ts →
        Body env ps (TDataCon {d = h} c ts)
      cast : ∀ {e A} → Body env ps e → Body env ps (TAnn e A)
      local-bind : ∀ {x e b} → D.Expr e →
        Body (SEExtend (termSizeRow ar env ps e) env)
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
  -- Each call must stay in the group and its exact matrix must occur.
  mutual
    @0 inspect : (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Body env ps e)
    inspect env ps (TApp (TLam x b) e) = result <$> D.inspect (TApp (TLam x b) e)
    inspect env ps (TApp t e) = jump <$> inspect-call env ps (TApp t e)
    inspect env ps (TDef h) = jump <$> inspect-call env ps (TDef h)
    inspect env ps (TDataCon c ts) = build <$> inspect-children env ps ts
    inspect env ps (TAnn e A) = cast <$> inspect env ps e
    inspect env ps (TLet x e b) = local-bind <$> D.inspect e <*>
      inspect (SEExtend (termSizeRow ar env ps e) env)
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

  module Walk (@0 v : VecVal)
      (@0 resume : ∀ {@0 α} {env : SizeEnv α} {ps} (θ : Subst α mempty) →
        H.Frame env ps θ v → D.Inputs θ → ∀ e → Call env ps e → FI.Data (substTerm θ e)) where
    mutual
      @0 run : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
        H.Frame env ps θ v → D.Inputs θ →
        ∀ e → Body env ps e → FI.Data (substTerm θ e)
      run θ F ρ e (result p) with D.close θ ρ e p
      ... | k , t = k , D.finite t
      run θ F ρ e (jump p) = resume θ F ρ e p
      run θ F ρ (TDataCon c ts) (build cs) with children θ F ρ ts cs
      ... | k , kids = k , H.node EvCDataCon kids
      run θ F ρ (TAnn e A) (cast p) = FI.rewind annotation (run θ F ρ e p)
      run {env = env} {ps} θ F ρ (TLet x e b) (local-bind p q) with D.close θ ρ e p
      ... | k , t = FI.rewind (local-let θ e b)
        (run (θ ▹ x ↦ substTerm θ e) (H.At.let-body ar env ps θ v F e (D.finite t))
          (D.extend {θ = θ} {x = x} ρ (k , t)) b q)
      run θ F ρ (TCase {x = x} _ r (TVar i) bs m) (split arms) with ρ i
      ... | k , D.node {c} {ts} ev kids =
        choose θ F ρ i c ts ev kids bs arms (FC.present c)
          (λ rf b hit → FI.rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ (TVar i) c ev hit))

      @0 children : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
        H.Frame env ps θ v → D.Inputs θ →
        (ts : TermS α β) → Children env ps ts → Σ[ k ∈ Nat ] H.Forest (substTermS θ ts) k
      children θ F ρ TSNil nil = zero , H.nil
      children θ F ρ (TSCons e es) (cons p ps) with run θ F ρ e p | children θ F ρ es ps
      ... | m , q | k , qs = maxNat (suc m) k , H.cons q qs

      @0 choose : ∀ {A : Set} {env : SizeEnv α} {ps k} {cs : RScope (NameDataCon d)}
        (θ : Subst α mempty) → H.Frame env ps θ v → D.Inputs θ →
        (i : NameIn α) (c : NameDataCon d) (ts : TermS mempty (dataFieldScope c)) →
        EvalC (substTerm θ (TVar i)) (TDataCon {d = d} c ts) → D.Trees ts k →
        (bs : Branches α d cs) → Arms env ps i bs → FC.Member c cs →
        (∀ rf b → lookupBranch bs c ≡ Just (rf , b) → FI.Data (substTerm (extSubst θ ts) b) → A) → A
      choose θ F ρ i c ts ev kids BsNil end member k = ⊥-elim (D.absent member)
      choose {env = env} {ps} θ F ρ i c ts ev kids (BsCons (BBranch (sing h) r b) bs)
        (arm p rest) member k with decNamesInR h c
      ... | False ⟨ neq ⟩ = choose θ F ρ i c ts ev kids bs rest (D.skip neq member) k
      ... | True ⟨ refl ⟩ = k r b refl (run (extSubst θ ts)
        (H.At.split ar env ps θ v F d c r ts i ev (D.forest kids))
        (D.enter {θ = θ} r ts ρ kids) b p)


module Group {{@0 sig : Signature}} (d : NameData) (fs : List (NameIn defScope)) where
  module D = FC.Family {{ig}} {{sig}} d
  module @0 R = ST.Run rs {{sig}} natural {NameIn defScope × Nat}
    (λ s → nameInNat (fst s)) (λ s → vector (snd s))

  module In (g : List CallEdge) (f : NameIn defScope) where
    private variable
      @0 α : Scope Name
      @0 β : RScope Name
      n : Nat

    -- Check the matrix of the actual call against the accepted graph.
    -- No premise about evaluation, decrease or accessibility at the call.
    @0 linked : NameIn defScope → SizeEnv α → List (PatEq α) → Term α → Bool
    linked h env ps e = edgeInBool (MkCallEdge (nameInNat f) (Suc one) (nameInNat h)
      (buildCallMat OLe one one env ps (e ∷ []))) g

    private
      @0 yes? : (b : Bool) → Maybe (b ≡ True)
      yes? True = Just refl
      yes? False = Nothing

    data Call {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) : Term α → Set where
      recur : ∀ {h e} → Listed h fs → D.Expr e → linked h env ps e ≡ True →
        Call env ps (TApp (TDef h) e)

    @0 inspect-call : (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Call env ps e)
    inspect-call env ps (TApp (TDef h) e) =
      recur <$> find h fs <*> D.inspect e <*> yes? (linked h env ps e)
    inspect-call _ _ _ = Nothing

    open Traversal {{sig}} d one Call inspect-call public hiding (module D)

    module Step (n : Nat)
        (@0 descend : ∀ h → Listed h fs → ∀ k → R.G.Related g (f , n) (h , k) →
          ∀ t → D.Tree t k → FI.Data (TApp (TDef h) t)) where
        @0 resume : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
          H.Frame env ps θ (vector n) → D.Inputs θ → ∀ e → Call env ps e → FI.Data (substTerm θ e)
        resume {env = env} {ps} θ F ρ (TApp _ e) (recur {h} member p hit) with D.close θ ρ e p
        ... | k , t = descend h member k
          (R.G.realize (Suc one) (buildCallMat OLe one one env ps (e ∷ [])) hit
            (H.At.matrix one env ps θ (vector n) F (vector k) OLe one (e ∷ [])
              ≤ℕ-refl (D.finite t , tt)))
          (substTerm θ e) t

        open Walk (vector n) resume public

    @0 Program : ∀ {x} → Term (mempty ▸ x) → Set
    Program {x} b = Body (SEExtend {x = x} (unitRow Zero one) SEEmpty) [] b

    data MemberBody : Set where
      stored : ∀ {x} {b : Term (mempty ▸ x)} →
        getBody sig f ≡ Just (TLam x b) → Program b → MemberBody

    @0 read-definition : Maybe MemberBody
    read-definition with getBody sig f in def
    ... | Just (TLam x b) = stored def <$> inspect (SEExtend {x = x} (unitRow Zero one) SEEmpty) [] b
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
      Access (R.G.Related g) (f , k) → ∀ t → D.Tree t k → FI.Data (TApp (TDef f) t)
    execute table f (In.stored {x} {b} def p) k (enter rec) t input
      with In.Step.run g f k
        (λ h i j edge → execute table h (table h i) j (rec (h , j) edge))
        (SNil ▹ x ↦ t)
        (H.At.parameter one SEEmpty [] SNil (vector k) (H.empty (vector k)) Zero t (D.finite input))
        (D.extend {θ = SNil} {x = x} D.empty (k , input)) b p
    ... | h , H.node ev kids = h , H.node (EvCAppBeta (EvCDefSome def EvCLam) ev) kids

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    @0 graph : List CallEdge
    graph = R.graph (R.certificate s)
    module @0 T = Table graph

    @0 Total : Set
    Total = ∀ f → Listed f fs → ∀ t → D.Value t → FI.Data (TApp (TDef f) t)

    @0 total : T.Entries fs → Total
    total table f i t (k , input) = T.execute table f (table f i) k
      (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) (f , k)) t input

    @0 certify : Maybe Total
    certify = total <$> T.collect fs

    -- Given the group certificate, check both the requested entry point
    -- and the closed argument. No user-supplied height or evaluation.
    @0 invoke : Total → ∀ f t → Maybe (FI.Data (TApp (TDef f) t))
    invoke all f t = do
      i ← find f fs
      p ← D.inspect t
      Just (all f i t (transport D.Value (substTerm-SNil-id t) (D.close SNil D.empty t p)))

-- The original one-function interface specializes the group theorem.
module Run {{@0 sig : Signature}} (d : NameData) (f : NameIn defScope) where
  module M = Group {{sig}} d (f ∷ [])
  module D = M.D
  module In (g : List CallEdge) = M.In g f

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    module @0 C = M.Checked fl s ok
    open C public using (graph)
    module @0 B = In graph

    @0 Total : Set
    Total = ∀ t → D.Value t → FI.Data (TApp (TDef f) t)

    @0 total : ∀ {x} {b : Term (mempty ▸ x)} → getBody sig f ≡ Just (TLam x b) →
      B.Program b → Total
    total def p = C.total (λ where .f first → B.stored def p ; _ (later ())) f first

    @0 certify : Maybe Total
    certify = (λ all → all f first) <$> C.certify
