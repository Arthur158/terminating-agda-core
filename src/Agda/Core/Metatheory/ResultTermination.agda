{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.SizeDomain using (Access; enter)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (z≤n)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDataCon; EvCLet)
open import Agda.Core.Metatheory.SpineReplay using
  (both; apps; rebuild; original; under; beta; annotation; local-let; open-case)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat; SatOrd)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteCases as FC
import Agda.Core.Metatheory.MixedTermination as M

module Agda.Core.Metatheory.ResultTermination (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  variable
    @0 α γ : Scope Name
    @0 β : RScope Name

-- Argument calls are collected with unknown guard. The outer call
-- retains its own guard and must have its own edge from the caller.
data Site : Set where
  direct argument : Site

@0 guardOf : {{@0 sig : Signature}} → Site → Order
guardOf direct = OLe
guardOf argument = OUn

module Whole {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  module @0 W = M.Whole rs {{sig}} fl s ok
  module @0 B = W.B
  module @0 D = B.D
  module @0 R = B.R
  open B using (arity; Inputs; vector; Aligned; column; Source; named; computed)
  open W.C using (graph)

  -- Traverse exactly as many function domains as there are stored
  -- lambdas. The residual type must have a uniform datatype head.
  @0 codomain : Type α → Index → Maybe NameData
  codomain A Zero = D.tag A
  codomain (El _ t) (Suc i) with D.expose t
  ... | Just (TPi _ _ _ A , _) = codomain A i
  ... | _ = Nothing

  @0 family : NameIn defScope → Maybe NameData
  family f = codomain (fst (sigDefs sig f)) (arity f)

  -- Guess only the expected head. The recursive inspection below must
  -- still certify the entire term, including all its calls and branches.
  @0 hint : D.Env α → Term α → Maybe NameData
  hint δ (TVar i) = D.lookupTag δ i
  hint δ (TDataCon {d = d} _ _) = Just d
  hint δ (TAnn e _) = hint δ e
  hint δ (TLet x e b) = hint (D.add {x = x} (hint δ e) δ) b
  hint δ (TCase _ _ _ _ m) = D.tag m
  hint δ e with unAppSpine e
  ... | TDef h , _ = family h
  ... | _ = D.infer δ e >>= fst

  @0 Output : NameIn defScope → List (Term mempty) → Set
  Output f ts = D.Value (family f) (apps (TDef f) ts)

  module In (f : NameIn defScope) where
    @0 ar : Index
    ar = arity f

    @0 Down : (Index → Nat) → Set
    Down v = ∀ h ts (as : Inputs h Zero (arity h) ts) →
      R.G.Related graph (f , v) (h , vector as) → Output h ts

    @0 Plan : D.Env α → SizeEnv α → List (PatEq α) → Maybe NameData → Term α → Set
    Plan δ env ps a e = ∀ v → Down v → ∀ θ → H.Frame env ps θ v → D.Inputs δ θ →
      D.Value a (substTerm θ e)

    @0 Args : D.Env α → SizeEnv α → List (PatEq α) → NameIn defScope →
      Index → Index → List (Term α) → Set
    Args δ env ps h i k es = ∀ v → Down v → ∀ θ → H.Frame env ps θ v → D.Inputs δ θ →
      Inputs h i k (map (substTerm θ) es)

    @0 linked : Site → NameIn defScope → SizeEnv α → List (PatEq α) → List (Term α) → Bool
    linked site h env ps es = edgeInBool (MkCallEdge (nameInNat f) (Suc ar) (nameInNat h)
      (buildCallMat (guardOf site) ar (arity h) env ps es)) graph

    @0 invoke-edge : ∀ {δ : D.Env α} {env ps a e h es} (site : Site) →
      unAppSpine e ≡ (TDef h , es) → family h ≡ a →
      Args δ env ps h Zero (arity h) es → linked site h env ps es ≡ True → Plan δ env ps a e
    invoke-edge {env = env} {ps} {e = e} {h} {es} site spine refl args hit v rec θ F ρ =
      let as = args v rec θ F ρ
          w = vector as
          obs = B.Observe.observe ar env ps θ v F {es = es} as w Zero (column w)
          edge = R.G.realize (Suc ar) (buildCallMat (guardOf site) ar (arity h) env ps es) hit
            (H.At.matrix ar env ps θ v F w (guardOf site) (arity h) es
              (guard-ok site) obs)
      in transport (D.Value (family h)) (original θ e {TDef h} {es} spine)
           (rec h (map (substTerm θ) es) as edge)
      where
        guard-ok : ∀ site → SatOrd (guardOf site) zero (v Zero)
        guard-ok direct = z≤n
        guard-ok argument = tt

    @0 Fields : D.Env α → SizeEnv α → List (PatEq α) → Telescope γ β → TermS α β → Set
    Fields δ env ps tel ts = ∀ v → Down v → ∀ θ → H.Frame env ps θ v → D.Inputs δ θ →
      Σ[ n ∈ Nat ] D.Trees tel (substTermS θ ts) n

    @0 Arms : ∀ {d} {cs : RScope (NameDataCon d)} → D.Env α → SizeEnv α →
      List (PatEq α) → Maybe NameData → Term α → Maybe (NameIn α) → Branches α d cs → Set
    Arms {d = d} {cs} δ env ps a e i bs = ∀ (c : NameDataCon d) → FC.Member c cs →
      Σ[ r ∈ Singleton (dataFieldScope c) ] Σ[ b ∈ Term (_ ◂▸ dataFieldScope c) ]
        (lookupBranch bs c ≡ Just (r , b)) ×
        Plan (D.push δ (D.fields c)) (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
          (branchPatEqs d c r i ps) a b

    @0 prepend : ∀ {d} {cs : RScope (NameDataCon d)} {δ : D.Env α} {env ps a e i}
      (h : NameDataCon d) (r : Singleton (dataFieldScope h)) (b : Term (α ◂▸ dataFieldScope h))
      (bs : Branches α d cs) →
      Plan (D.push δ (D.fields h)) (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
        (branchPatEqs d h r i ps) a b →
      Arms δ env ps a e i bs → Arms δ env ps a e i (BsCons (BBranch (sing h) r b) bs)
    prepend h r b bs p rest c member with decNamesInR h c
    ... | True ⟨ refl ⟩ = r , b , refl , p
    ... | False ⟨ neq ⟩ = rest c (FC.Family.skip _ neq member)

    @0 frame : ∀ {env : SizeEnv α} {ps v} (θ : Subst α mempty) →
      H.Frame env ps θ v → ∀ {d} (c : NameDataCon d) r ts {e i n} → Source e i →
      EvalC (substTerm θ e) (TDataCon {d = d} c ts) → H.Forest ts n →
      H.Frame (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env)
        (branchPatEqs d c r i ps) (extSubst θ ts) v
    frame {env = env} {ps} {v} θ F {d} c r ts (named i) = H.At.split ar env ps θ v F d c r ts i
    frame {env = env} {ps} {v} θ F {d} c r ts {e} computed = H.At.split-term ar env ps θ v F d c r ts e

    @0 split : ∀ {δ : D.Env α} {env ps a x d r e i} {bs : Branches α d (AllNameCon d)}
      {m : Type (α ◂▸ dataIxScope d ▸ x)} → Source e i → Plan δ env ps (Just d) e →
      Arms δ env ps a e i bs → Plan δ env ps a (TCase {x = x} d r e bs m)
    split {x = x} {r = r} {e} {bs = bs} {m} src scr arms v rec θ F ρ with scr v rec θ F ρ
    ... | n , D.node {c = c} {ts} ev kids with arms c (FC.present c)
    ... | rf , b , hit , p = D.rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ e c ev hit)
      (p v rec (extSubst θ ts) (frame θ F c rf ts src ev (D.forest kids))
        (D.enter {θ = θ} (D.fields c) ts ρ kids))

    @0 yes? : (b : Bool) → Maybe (b ≡ True)
    yes? True = Just refl
    yes? False = Nothing

    -- Depth bounds inspection of syntax, never execution of the program.
    -- The same caller and frame are used for each nested argument.
    opaque
      unfolding RScope
      mutual
        @0 inspect : Fuel → Site → (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α))
          (a : Maybe NameData) (e : Term α) → Maybe (Plan δ env ps a e)
        inspect None _ _ _ _ _ _ = Nothing
        inspect (More {{k}}) site δ env ps a (TDataCon {d = d} c ts) = do
          eq ← D.same (Just d) a
          p ← children k site δ env ps (D.fields c) ts
          Just (λ v rec θ F ρ → let kids = p v rec θ F ρ in
            transport (λ b → D.Value b (TDataCon {d = d} c (substTermS θ ts))) eq
              (fst kids , D.node EvCDataCon (snd kids)))
        inspect (More {{k}}) site δ env ps a (TAnn e A) = do
          p ← inspect k site δ env ps a e
          Just (λ v rec θ F ρ → D.rewind annotation (p v rec θ F ρ))
        inspect (More {{k}}) site δ env ps a (TLet x e b) = do
          d ← hint δ e
          let t = Just d
          p ← inspect k argument δ env ps t e
          q ← inspect k site (D.add t δ) (SEExtend (termSizeRow ar env ps e) env)
            (weakenPatEqs (subBindDrop subRefl) ps) a b
          Just (λ v rec θ F ρ → let u = p v rec θ F ρ in D.rewind (local-let θ e b)
            (q v rec (θ ▹ x ↦ substTerm θ e) (H.At.let-body ar env ps θ v F e (D.finite (snd u)))
              (D.extend {θ = θ} {x = x} ρ u)))
        inspect (More {{k}}) site δ env ps a (TCase {x = x} d r (TVar i) bs m) = do
          p ← inspect k argument δ env ps (Just d) (TVar i)
          qs ← arms k site δ env ps a (TVar i) (Just i) bs
          Just (split {δ = δ} {env} {ps} {a} {x} {d} {r} {bs = bs} {m} (named i) p qs)
        inspect (More {{k}}) site δ env ps a (TCase {x = x} d r e bs m) = do
          p ← inspect k argument δ env ps (Just d) e
          qs ← arms k site δ env ps a e Nothing bs
          Just (split {δ = δ} {env} {ps} {a} {x} {d} {r} {e = e} {bs = bs} {m} computed p qs)
        inspect (More {{k}}) site δ env ps a e with unAppSpine e in spine
        ... | TDef h , es = do
          eq ← D.same (family h) a
          hit ← yes? (linked site h env ps es)
          args ← arguments k δ env ps h Zero (arity h) es
          Just (invoke-edge {δ = δ} {env} {ps} {a} {e} {h} {es} site spine eq args hit)
        ... | _ = do
          p ← D.inspect δ a e
          Just (λ v rec θ F ρ → p θ ρ)

        @0 arguments : Fuel → (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α))
          (h : NameIn defScope) (i n : Index) (es : List (Term α)) → Maybe (Args δ env ps h i n es)
        arguments k δ env ps h i Zero [] = Just (λ _ _ _ _ _ → B.nil)
        arguments k δ env ps h i (Suc n) (e ∷ es) = do
          p ← inspect k argument δ env ps (D.slot h i) e
          qs ← arguments k δ env ps h (Suc i) n es
          Just (λ v rec θ F ρ → B.cons (p v rec θ F ρ) (qs v rec θ F ρ))
        arguments _ _ _ _ _ _ _ _ = Nothing

        @0 children : Fuel → Site → (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α))
          (tel : Telescope γ β) (ts : TermS α β) → Maybe (Fields δ env ps tel ts)
        children k site δ env ps EmptyTel TSNil = Just (λ _ _ _ _ _ → zero , D.nil)
        children k site δ env ps (ExtendTel q x A tel) (TSCons e ts) = do
          p ← inspect k site δ env ps (D.tag A) e
          qs ← children k site δ env ps tel ts
          Just (λ v rec θ F ρ →
            let t = p v rec θ F ρ
                us = qs v rec θ F ρ
            in maxNat (suc (fst t)) (fst us) , D.cons (snd t) (snd us))

        @0 arms : ∀ {d} {cs : RScope (NameDataCon d)} → Fuel → Site →
          (δ : D.Env α) (env : SizeEnv α) (ps : List (PatEq α)) (a : Maybe NameData)
          (e : Term α) (i : Maybe (NameIn α)) (bs : Branches α d cs) → Maybe (Arms δ env ps a e i bs)
        arms k site δ env ps a e i BsNil = Just (λ c member → ⊥-elim (FC.Family.absent _ member))
        arms k site δ env ps a e i (BsCons (BAbsurd _ _) _) = Nothing
        arms k site δ env ps a e i (BsCons (BBranch (sing h) r b) bs) = do
          p ← inspect k site (D.push δ (D.fields h))
            (extendSizeEnvR r (descRow (termSizeRow ar env ps e)) env) (branchPatEqs _ h r i ps) a b
          rest ← arms k site δ env ps a e i bs
          Just (prepend {δ = δ} {env} {ps} {a} {e} {i} h r b bs p rest)

    data Peel {@0 α : Scope Name} (δ : D.Env α) (env : SizeEnv α) (i : Index) : Index → Term α → Set where
      done : ∀ {b} → Plan δ env [] (family f) b → Peel δ env i Zero b
      binder : ∀ {k x b} → Peel (D.add (D.slot f i) δ) (SEExtend (unitRow i ar) env) (Suc i) k b →
        Peel δ env i (Suc k) (TLam x b)

    @0 peel : (δ : D.Env α) (env : SizeEnv α) (i k : Index) (b : Term α) → Maybe (Peel δ env i k b)
    peel δ env i Zero b = done <$> inspect fl direct δ env [] (family f) b
    peel δ env i (Suc k) (TLam x b) = do
      _ ← D.slot f i
      binder <$> peel (D.add (D.slot f i) δ) (SEExtend (unitRow i ar) env) (Suc i) k b
    peel δ env i (Suc k) _ = Nothing

    @0 apply : ∀ v → Down v → ∀ {env : SizeEnv α} {i k b ts δ} (θ : Subst α mempty) →
      H.Frame env [] θ v → D.Inputs δ θ → Peel δ env i k b →
      (as : Inputs f i k ts) → Aligned v i as → D.Value (family f) (apps (substTerm θ b) ts)
    apply v rec θ F ρ (done p) B.nil eq = p v rec θ F ρ
    apply v rec {env = env} {i} θ F ρ (binder {x = x} {b} p) (B.cons {t = t} {ts} a as) eq =
      D.rewind (under ts (beta θ b t))
        (apply v rec (θ ▹ x ↦ t)
          (H.At.parameter ar env [] θ v F i t
            (transport (H.Finite t) (trans (sym (eq Zero)) (sym (column v i))) (D.finite (snd a))))
          (D.extend {θ = θ} {x = x} ρ a) p as (λ j → eq (Suc j)))

  @0 Stored : NameIn defScope → Set
  Stored f = Σ[ b ∈ Term mempty ] (getBody sig f ≡ Just b) ×
    In.Peel f D.none SEEmpty Zero (arity f) b

  @0 fetch : ∀ f → Maybe (Stored f)
  fetch f = do
    _ ← family f
    build (getBody sig f) refl
    where
      build : ∀ mb → getBody sig f ≡ mb → Maybe (Stored f)
      build Nothing _ = Nothing
      build (Just b) def = (λ p → b , def , p) <$> In.peel f D.none SEEmpty Zero (arity f) b

  @0 Entries : List (NameIn defScope) → Set
  Entries names = ∀ h → M.Listed rs h names → Stored h

  @0 collect : ∀ names → Maybe (Entries names)
  collect [] = Just (λ h ())
  collect (h ∷ rest) = do
    p ← fetch h
    ps ← collect rest
    Just (λ where .h M.first → p ; k (M.later i) → ps k i)

  module @0 Calls = B.Induction graph Stored Output

  @0 step : (∀ h → Stored h) → Calls.Step
  step table f (b , def , p) ts as descend =
    let v = vector as
        out = In.apply f v
          (λ h us bs edge → descend h (table h) us bs edge)
          SNil (H.empty v) D.empty p as (column v)
    in D.rewind (under ts (B.unfold-def def))
         (transport (λ t → D.Value (family f) (apps t ts)) (substTerm-SNil-id b) out)

  @0 execute : (∀ h → Stored h) → ∀ f ts (as : Inputs f Zero (arity f) ts) →
    Access (R.G.Related graph) (f , vector as) → Output f ts
  execute table f = Calls.run (step table) f (table f)

  @0 Total : Set
  Total = ∀ f ts → Inputs f Zero (arity f) ts → Output f ts

  @0 total : Entries (fst (W.enumerate s)) → Total
  total table f ts as = execute (λ h → table h (snd (W.enumerate s) h)) f ts as
    (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) (f , vector as))

  @0 certify : Maybe Total
  certify = total <$> collect (fst (W.enumerate s))

  @0 forget : Total → W.Total
  forget all f ts as = fst (all f ts as) , D.finite (snd (all f ts as))

  -- Outside the recursive interpreter, the whole table is already
  -- certified. Compose its total functions by inspecting closed syntax.
  -- No graph edge is fabricated for an external caller.
  opaque
    unfolding RScope
    mutual
      @0 closed : Total → Fuel → ∀ a t → Maybe (D.Value a t)
      closed all None a t = Nothing
      closed all (More {{k}}) a (TDataCon {d = d} c ts) = do
        eq ← D.same (Just d) a
        n , kids ← closed-fields all k (D.fields c) ts
        Just (transport (λ b → D.Value b (TDataCon {d = d} c ts)) eq
          (n , D.node EvCDataCon kids))
      closed all (More {{k}}) a (TAnn t A) = D.rewind annotation <$> closed all k a t
      closed all (More {{k}}) a (TLet x e b) = do
        d ← hint D.none e
        _ ← closed all k (Just d) e
        p ← closed all k a (substTerm (SNil ▹ x ↦ e) b)
        Just (D.rewind (both (λ where (EvCLet q) → q) EvCLet) p)
      closed all (More {{k}}) a t with unAppSpine t | rebuild t []
      ... | TDef f , ts | eq = do
        hit ← D.same (family f) a
        as ← closed-args all k f Zero (arity f) ts
        Just (transport (D.Value a) eq
          (transport (λ b → D.Value b (apps (TDef f) ts)) hit (all f ts as)))
      ... | _ | _ = do
        p ← D.inspect D.none a t
        Just (transport (D.Value a) (substTerm-SNil-id t) (p SNil D.empty))

      @0 closed-args : Total → Fuel → ∀ f i n ts → Maybe (Inputs f i n ts)
      closed-args all k f i Zero [] = Just B.nil
      closed-args all k f i (Suc n) (t ∷ ts) =
        B.cons <$> closed all k (D.slot f i) t <*> closed-args all k f (Suc i) n ts
      closed-args _ _ _ _ _ _ = Nothing

      @0 closed-fields : Total → Fuel → (tel : Telescope γ β) (ts : TermS mempty β) →
        Maybe (Σ[ n ∈ Nat ] D.Trees tel ts n)
      closed-fields all k EmptyTel TSNil = Just (zero , D.nil)
      closed-fields all k (ExtendTel q x A tel) (TSCons t ts) = do
        m , h ← closed all k (D.tag A) t
        n , us ← closed-fields all k tel ts
        Just (maxNat (suc m) n , D.cons h us)

  @0 invoke : Total → ∀ f ts → Maybe (Output f ts)
  invoke all f ts = all f ts <$> closed-args all fl f Zero (arity f) ts
