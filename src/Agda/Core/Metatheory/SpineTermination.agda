{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SizeDomain using (natural; Access; enter)
open import Agda.Core.Metatheory.OptimizePassesCorrectness using (z≤n)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCDefSome; EvCDefNone)
open import Agda.Core.Metatheory.SpineReplay using (apps; beta; under; Same; both; original)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
import Agda.Core.Metatheory.SignatureTermination as ST
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.FiniteCases as FC

import Agda.Core.Metatheory.UnaryTermination as U

module Agda.Core.Metatheory.SpineTermination (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

  one : Index
  one = Suc Zero


open module Shared = U rs public using (Listed; first; later; find)

module Group {{@0 sig : Signature}} (d : NameData) (fs : List (NameIn defScope)) where
  module D = FC.Family {{ig}} {{sig}} d
  private variable
    @0 α : Scope Name

  @0 arity : NameIn defScope → Index
  arity f with getBody sig f
  ... | Just b = funArity b
  ... | Nothing = Zero

  -- Saturation is exact, including at the public entry point.
  data Inputs : Index → List (Term mempty) → Set where
    nil : Inputs Zero []
    cons : ∀ {k t ts} → D.Value t → Inputs k ts → Inputs (Suc k) (t ∷ ts)

  @0 read : ∀ {k ts} → Inputs k ts → Index → Nat
  read nil _ = zero
  read (cons a _) Zero = fst a
  read (cons _ as) (Suc j) = read as j

  @0 vector : ∀ {k ts} → Inputs k ts → Index → Nat
  vector as Zero = zero
  vector as (Suc j) = read as j

  module @0 R = ST.Run rs {{sig}} natural {NameIn defScope × (Index → Nat)}
    (λ s → nameInNat (fst s)) snd

  -- After i binders the remaining arguments start at column 1 + i.
  @0 Aligned : ∀ {k ts} → (Index → Nat) → Index → Inputs k ts → Set
  Aligned v i as = ∀ j → H.P.A.atColumn v (Suc i) j ≡ read as j

  @0 column : ∀ v j → H.P.A.atColumn v one j ≡ v (Suc j)
  column v Zero = refl
  column v (Suc j) = trans (shift v one j) (column (λ k → v (Suc k)) j)
    where
      shift : ∀ w i j → H.P.A.atColumn w (Suc i) j ≡ H.P.A.atColumn (λ k → w (Suc k)) i j
      shift w i Zero = refl
      shift w i (Suc j) = shift w (Suc i) j

  data Args {@0 α : Scope Name} : Index → List (Term α) → Set where
    end : Args Zero []
    next : ∀ {k e es} → D.Expr e → Args k es → Args (Suc k) (e ∷ es)

  @0 arguments : ∀ k (es : List (Term α)) → Maybe (Args k es)
  arguments Zero [] = Just end
  arguments (Suc k) (e ∷ es) = next <$> D.inspect e <*> arguments k es
  arguments _ _ = Nothing

  @0 close : ∀ {k es} (θ : Subst α mempty) → D.Inputs θ → Args k es →
    Inputs k (map (substTerm θ) es)
  close θ ρ end = nil
  close θ ρ (next {e = e} p ps) = cons (D.close θ ρ e p) (close θ ρ ps)

  module Observe (ar : Index) (env : SizeEnv α) (ps : List (PatEq α))
      (θ : Subst α mempty) (v : Index → Nat) (F : H.Frame env ps θ v) where
    module A = H.At ar env ps θ v F

    @0 observe : ∀ {k es} (as : Inputs k (map (substTerm θ) es)) w i →
      Aligned w i as → A.S.Observations w (Suc i) k es
    observe {Zero} {[]} nil w i eq = tt
    observe {Suc k} {e ∷ es} (cons a as) w i eq =
      transport (H.Finite (substTerm θ e)) (sym (eq Zero)) (D.finite (snd a)) ,
      observe {es = es} as w (Suc i) (λ j → eq (Suc j))
    observe {Zero} {_ ∷ _} () w i eq
    observe {Suc k} {[]} () w i eq

  module In (g : List CallEdge) (f : NameIn defScope) (ar : Index) where
    @0 linked : NameIn defScope → SizeEnv α → List (PatEq α) → List (Term α) → Bool
    linked h env ps es = edgeInBool (MkCallEdge (nameInNat f) (Suc ar) (nameInNat h)
      (buildCallMat OLe ar (arity h) env ps es)) g

    data Call {@0 α : Scope Name} (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) : Set where
      recur : ∀ {h es} → unAppSpine e ≡ (TDef h , es) → Listed h fs →
        Args (arity h) es → linked h env ps es ≡ True → Call env ps e

    @0 inspect-call : (env : SizeEnv α) (ps : List (PatEq α)) (e : Term α) → Maybe (Call env ps e)
    inspect-call env ps e with unAppSpine e in spine
    ... | TDef h , es = recur spine <$> find h fs <*> arguments (arity h) es <*> yes? (linked h env ps es)
      where
        yes? : (b : Bool) → Maybe (b ≡ True)
        yes? True = Just refl
        yes? False = Nothing
    ... | _ = Nothing

    open Shared.Traversal {{sig}} d ar Call inspect-call public hiding (module D)

    data Peel {@0 α : Scope Name} (env : SizeEnv α) (i : Index) : Index → Term α → Set where
      done : ∀ {b} → Body env [] b → Peel env i Zero b
      binder : ∀ {k x b} → Peel (SEExtend (unitRow i ar) env) (Suc i) k b →
        Peel env i (Suc k) (TLam x b)

    @0 peel : (env : SizeEnv α) (i k : Index) (b : Term α) → Maybe (Peel env i k b)
    peel env i Zero b = done <$> inspect env [] b
    peel env i (Suc k) (TLam x b) = binder <$> peel (SEExtend (unitRow i ar) env) (Suc i) k b
    peel env i (Suc k) _ = Nothing

    module Step (@0 v : Index → Nat)
        (@0 descend : ∀ h → Listed h fs → ∀ ts (as : Inputs (arity h) ts) →
          R.G.Related g (f , v) (h , vector as) → FI.Data (apps (TDef h) ts)) where
      @0 resume : ∀ {env : SizeEnv α} {ps} (θ : Subst α mempty) →
        H.Frame env ps θ v → D.Inputs θ → ∀ e → Call env ps e → FI.Data (substTerm θ e)
      resume {env = env} {ps} θ F ρ e (recur {h} {es} spine member p hit) =
        let as = close θ ρ p
            w = vector as
            obs = Observe.observe ar env ps θ v F {es = es} as w Zero (column w)
            edge = R.G.realize (Suc ar) (buildCallMat OLe ar (arity h) env ps es) hit
              (H.At.matrix ar env ps θ v F w OLe (arity h) es z≤n obs)
        in transport FI.Data (original θ e {TDef h} {es} spine)
          (descend h member (map (substTerm θ) es) as edge)

      open Walk v resume

      @0 apply : ∀ {env : SizeEnv α} {i k b ts} (θ : Subst α mempty) →
        H.Frame env [] θ v → D.Inputs θ → Peel env i k b →
        (as : Inputs k ts) → Aligned v i as → FI.Data (apps (substTerm θ b) ts)
      apply θ F ρ (done {b} p) nil eq = run θ F ρ b p
      apply {env = env} {i} θ F ρ (binder {x = x} {b} p) (cons {t = t} {ts} a as) eq =
        FI.rewind (under ts (beta θ b t))
          (apply (θ ▹ x ↦ t)
            (H.At.parameter ar env [] θ v F i t
              (transport (H.Finite t) (trans (sym (eq Zero)) (sym (column v i))) (D.finite (snd a))))
            (D.extend {θ = θ} {x = x} ρ a) p as (λ j → eq (Suc j)))

  @0 unfold-def : ∀ {f b} → getBody sig f ≡ Just b → Same (TDef f) b
  unfold-def {f} {b} def = both forward (EvCDefSome def)
    where
      forward : ∀ {z} → EvalC (TDef f) z → EvalC b z
      forward {z} (EvCDefSome eq ev) =
        transport (λ t → EvalC t z) (just-inj (trans (sym eq) def)) ev
      forward (EvCDefNone eq) with trans (sym eq) def
      ... | ()

  module Table (g : List CallEdge) where
    @0 Stored : NameIn defScope → Set
    Stored f = Σ[ b ∈ Term mempty ] (getBody sig f ≡ Just b) ×
      In.Peel g f (arity f) SEEmpty Zero (arity f) b

    @0 fetch : ∀ f → Maybe (Stored f)
    fetch f with getBody sig f
    ... | Nothing = Nothing
    ... | Just b = (λ p → b , refl , p) <$> In.peel g f (funArity b) SEEmpty Zero (funArity b) b

    @0 Entries : List (NameIn defScope) → Set
    Entries names = ∀ h → Listed h names → Stored h

    @0 collect : ∀ names → Maybe (Entries names)
    collect [] = Just (λ h ())
    collect (h ∷ rest) = do
      p ← fetch h
      ps ← collect rest
      Just (λ where .h first → p ; k (later i) → ps k i)

    @0 execute : Entries fs → ∀ f → Stored f → ∀ ts (as : Inputs (arity f) ts) →
      Access (R.G.Related g) (f , vector as) → FI.Data (apps (TDef f) ts)
    execute table f (b , def , p) ts as (enter rec) =
      let v = vector as
          out = In.Step.apply g f (arity f) v
            (λ h i us bs edge → execute table h (table h i) us bs (rec (h , vector bs) edge))
            SNil (H.empty v) D.empty p as (column v)
      in FI.rewind (under ts (unfold-def def))
           (transport (λ t → FI.Data (apps t ts)) (substTerm-SNil-id b) out)

  module Checked (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
      (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
    @0 graph : List CallEdge
    graph = R.graph (R.certificate s)
    module @0 T = Table graph

    @0 Total : Set
    Total = ∀ f → Listed f fs → ∀ ts → Inputs (arity f) ts → FI.Data (apps (TDef f) ts)

    @0 total : T.Entries fs → Total
    total table f i ts as = T.execute table f (table f i) ts as
      (R.from-raw fl s ok (R.G.Related graph) (λ _ _ h → h) (f , vector as))

    @0 certify : Maybe Total
    certify = total <$> T.collect fs

    @0 inputs : ∀ k ts → Maybe (Inputs k ts)
    inputs Zero [] = Just nil
    inputs (Suc k) (t ∷ ts) = do
      p ← D.inspect t
      cons (transport D.Value (substTerm-SNil-id t) (D.close SNil D.empty t p)) <$> inputs k ts
    inputs _ _ = Nothing

    @0 invoke : Total → ∀ f ts → Maybe (FI.Data (apps (TDef f) ts))
    invoke all f ts = (λ i → all f i ts) <$> find f fs <*> inputs (arity f) ts

-- A successful whole-signature check needs no hand-written list of
-- functions. The termination table enumerates the real scope, including
-- zero-argument entries. Any missing body fails the entire inspection.
module Whole {{@0 sig : Signature}} (d : NameData) (fl : Fuel)
    (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) where
  open SC.Scoped rs using (WfTermTab; WTTNil; WTTCons; MkWfTermination; MkWfFullSignature)

  @0 names : ∀ {g} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope} →
    WfTermTab sig g α f → List (NameIn defScope)
  names WTTNil = []
  names (WTTCons {x = x} {f} _ r) = f (⟨ x ⟩ inHere) ∷ names r

  opaque
    unfolding ScopeThings
    @0 covers : ∀ {g} {@0 α : Scope Name} {@0 f : NameIn α → NameIn defScope}
      (tab : WfTermTab sig g α f) (x : NameIn α) → Listed (f x) (names tab)
    covers WTTNil (⟨ _ ⟩ (_ ⟨ () ⟩))
    covers (WTTCons _ r) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = first
    covers (WTTCons _ r) (⟨ _ ⟩ (Suc n ⟨ IsSuc p ⟩)) = later (covers r (⟨ _ ⟩ (n ⟨ p ⟩)))

  @0 enumerate : SC.Scoped.WfFullSignature rs sig →
    Σ[ fs ∈ List (NameIn defScope) ] (∀ f → Listed f fs)
  enumerate (MkWfFullSignature _ _ _ _ _ _ (MkWfTermination _ tab _ _)) = names tab , covers tab

  module @0 B = Group {{sig}} d (fst (enumerate s))
  module @0 C = B.Checked fl s ok

  @0 Total : Set
  Total = ∀ f ts → B.Inputs (B.arity f) ts → FI.Data (apps (TDef f) ts)

  @0 certify : Maybe Total
  certify = (λ p f → p f (snd (enumerate s) f)) <$> C.certify

  @0 invoke : Total → ∀ f ts → Maybe (FI.Data (apps (TDef f) ts))
  invoke all f ts = all f ts <$> C.inputs (B.arity f) ts
