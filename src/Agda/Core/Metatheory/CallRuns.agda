{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
import Agda.Core.Metatheory.CertificateWidths as CW
import Agda.Core.Metatheory.CheckedCalls as CC

module Agda.Core.Metatheory.CallRuns (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig
  variable
    @0 α : Scope Name

@0 Success : ∀ {A : Set} → Either String A → Set
Success {A} r = Σ[ a ∈ A ] r ≡ Right a

module Runs {{@0 sig : Signature}} (fl : Fuel) where
  module @0 W = CW.Table rs {{sig}}

  @0 env : TCEnv
  env = MkTCEnv (sing sig) fl

  @0 Ran : ∀ {A : Set} → TCM A → Set
  Ran m = Success (runTCM m env)

  opaque
    unfolding ScopeThings ScopeCheckThings
    @0 entry : ∀ g (sc : Singleton α) f → Success (checkAllDefCalls sig fl g sc f) →
      ∀ i → Ran (checkDefCalls g (f i))
    entry g ([] ⟨ refl ⟩) f _ (⟨ _ ⟩ (_ ⟨ () ⟩))
    entry g ((Erased x ∷ xs) ⟨ refl ⟩) f
      with runTCM (checkDefCalls g (f (⟨ x ⟩ inHere))) env in hd
    ... | Left _ = λ where (_ , ())
    ... | Right p with checkAllDefCalls sig fl g (xs ⟨ refl ⟩)
          (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) in tl
    ...   | Left _ = λ where (_ , ())
    ...   | Right q = λ where
      _ (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → p , hd
      _ (⟨ _ ⟩ (Suc n ⟨ IsSuc k ⟩)) → entry g (xs ⟨ refl ⟩)
        (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y))) (q , tl) (⟨ _ ⟩ (n ⟨ k ⟩))

  @0 table : ∀ {t} → checkWfTermination sig fl ≡ Right t →
    Success (checkAllDefCalls sig fl (W.graph t) singDefScope id)
  table with collectAllDefCalls sig fl singDefScope id []
  ... | Left _ = λ ()
  ... | Right direct with runTCM (closeGraphF {{fl = fl}} direct) env
  ...   | Left _ = λ ()
  ...   | Right g with runTCM (checkClosedGraph g) env
  ...     | Left _ = λ ()
  ...     | Right (Erased _) with runTCM (checkTerminatingGraph g) env
  ...       | Left _ = λ ()
  ...       | Right (Erased _) with checkAllDefCalls sig fl g singDefScope id in eq
  ...         | Left _ = λ ()
  ...         | Right tab = λ where refl → tab , eq

  @0 definition : ∀ s → checkRawSignature fl ≡ Right (sig , s) →
    ∀ f → Ran (checkDefCalls (W.graph (W.certificate s)) f)
  definition s ok = entry _ singDefScope id (table (CW.raw-termination rs fl ok))

  @0 body : ∀ g f b → getDefinition sig f ≡ FunctionDef b →
    Ran (checkDefCalls g f) →
    Ran (checkPeelCallsF {{fl = fl}} g (nameInNat f) (funArity b) Zero SEEmpty b)
  body g f b def with CC.Head.observedDef rs f
  ... | AxiomDef ⟨ eq ⟩ with trans {z = AxiomDef} (sym def) eq
  ...   | ()
  body g f b def | FunctionDef u ⟨ eq ⟩ with trans {z = FunctionDef u} (sym def) eq
  ... | refl with runTCM (checkPeelCallsF {{fl = fl}} g (nameInNat f) (funArity u) Zero SEEmpty u) env
  ...   | Left _ = λ where (_ , ())
  ...   | Right d = λ _ → d , refl

  @0 mapped : ∀ {A B : Set} (k : A → B) (m : TCM A) → Ran (k <$> m) → Ran m
  mapped k m with runTCM m env
  ... | Left _ = λ where (_ , ())
  ... | Right a = λ _ → a , refl

  @0 split : ∀ {A B C : Set} (k : A → B → C) (m : TCM A) (n : TCM B) →
    Ran (k <$> m <*> n) → Ran m × Ran n
  split k m n with runTCM m env | runTCM n env
  ... | Left _ | _ = λ where (_ , ())
  ... | Right _ | Left _ = λ where (_ , ())
  ... | Right a | Right b = λ _ → (a , refl) , (b , refl)

  module At (g : List CallEdge) (caller : Nat) (ar : Index) where
    @0 Peel : Index → SizeEnv α → Term α → Set
    Peel i δ b = Ran (checkPeelCallsF {{fl = fl}} g caller ar i δ b)

    @0 TermRun : Fuel → Order → SizeEnv α → List (PatEq α) → Term α → Set
    TermRun k gd δ ps t = Ran (checkTermCallsF {{fl = k}} g caller ar gd δ ps t)

    @0 binder : ∀ {x} i (δ : SizeEnv α) (b : Term (α ▸ x)) →
      Peel i δ (TLam x b) → Peel (Suc i) (SEExtend (unitRow i ar) δ) b
    binder i δ b = mapped PLLam
      (checkPeelCallsF {{fl = fl}} g caller ar (Suc i) (SEExtend (unitRow i ar) δ) b)

    @0 let-body : ∀ {x} i (δ : SizeEnv α) u (v : Term (α ▸ x)) →
      Peel i δ (TLet x u v) → TermRun fl OLe δ [] (TLet x u v)
    let-body {x = x} i δ u v = mapped (PLBody {cur = i})
      (checkTermCallsF {{fl = fl}} g caller ar OLe δ [] (TLet x u v))

    @0 app-body : ∀ i (δ : SizeEnv α) u v →
      Peel i δ (TApp u v) → TermRun fl OLe δ [] (TApp u v)
    app-body i δ u v = mapped (PLBody {cur = i})
      (checkTermCallsF {{fl = fl}} g caller ar OLe δ [] (TApp u v))

    @0 binding : ∀ {x} k gd (δ : SizeEnv α) ps u (v : Term (α ▸ x)) →
      TermRun (More {{k}}) gd δ ps (TLet x u v) →
      TermRun k OUn δ ps u × TermRun k gd (SEExtend (termSizeRow ar δ ps u) δ)
        (weakenPatEqs (subBindDrop subRefl) ps) v
    binding k gd δ ps u v = split TCLet
      (checkTermCallsF {{fl = k}} g caller ar OUn δ ps u)
      (checkTermCallsF {{fl = k}} g caller ar gd (SEExtend (termSizeRow ar δ ps u) δ)
        (weakenPatEqs (subBindDrop subRefl) ps) v)

    @0 BranchRun : ∀ {d} {cs : RScope (NameDataCon d)} → Fuel → Order →
      SizeEnv α → List (PatEq α) → SizeRow → Maybe (NameIn α) → Branches α d cs → Set
    BranchRun k gd δ ps row i bs = Ran (checkBranchesCallsF {{fl = k}} g caller ar gd δ ps row i bs)

    @0 case-body : ∀ {x} j (δ : SizeEnv α) d r i bs (m : Type (α ◂▸ dataIxScope d ▸ x)) →
      Peel j δ (TCase d r (TVar i) bs m) → TermRun fl OLe δ [] (TCase d r (TVar i) bs m)
    case-body j δ d r i bs m = mapped (PLBody {cur = j})
      (checkTermCallsF {{fl = fl}} g caller ar OLe δ [] (TCase d r (TVar i) bs m))

    @0 branches : ∀ {x} k gd (δ : SizeEnv α) ps d r i bs (m : Type (α ◂▸ dataIxScope d ▸ x)) →
      TermRun (More {{k}}) gd δ ps (TCase d r (TVar i) bs m) →
      BranchRun k gd δ ps (lookupSizeEnv δ i) (Just i) bs
    branches k gd δ ps d r i bs m p = snd (split (TCCaseVar d r i)
      (checkTypeCallsF {{fl = k}} g caller ar
        (SEExtend (unknownRow ar) (extendSizeEnvR r (unknownRow ar) δ))
        (weakenPatEqs (subBindDrop (subExtScope r subRefl)) ps) m)
      (checkBranchesCallsF {{fl = k}} g caller ar gd δ ps (lookupSizeEnv δ i) (Just i) bs) p)

    @0 branch : ∀ {d} {cs : RScope (NameDataCon d)} k gd (δ : SizeEnv α) ps row i
      (c : NameDataCon d) r (rhs : Term (α ◂▸ dataFieldScope c)) (bs : Branches α d cs) →
      BranchRun k gd δ ps row i (BsCons (BBranch (sing c) r rhs) bs) →
      TermRun k gd (extendSizeEnvR r (descRow row) δ) (branchPatEqs d c r i ps) rhs ×
      BranchRun k gd δ ps row i bs
    branch {d = d} k gd δ ps row i c r rhs bs p =
      let m = checkTermCallsF {{fl = k}} g caller ar gd (extendSizeEnvR r (descRow row) δ)
                (branchPatEqs d c r i ps) rhs
          q = split TCBsCons (TCBBranch c r <$> m)
                (checkBranchesCallsF {{fl = k}} g caller ar gd δ ps row i bs) p
      in mapped (TCBBranch c r) m (fst q) , snd q

-- The selected caller and graph are fixed by the accepted raw signature.
module FromRaw {{@0 sig : Signature}} (fl : Fuel) (s : WfFullSignature sig)
    (@0 ok : checkRawSignature fl ≡ Right (sig , s)) (f : NameIn defScope) where
  module @0 B = CC.FromCheck rs {{sig}} fl s ok f
  module @0 R = Runs {{sig}} fl
  module @0 I = B.I
  open B.C.W.C using (graph)
  module @0 A = R.At graph (nameInNat f) I.ar

  @0 start : ∀ b → getDefinition sig f ≡ FunctionDef b → A.Peel Zero SEEmpty b
  start b def = transport
    (λ n → R.At.Peel graph (nameInNat f) n Zero SEEmpty b) (sym (B.width f b def))
    (R.body graph f b def (R.definition s ok f))

  -- For a visible binary application the production dispatcher reduces
  -- to checkDefHeadCallF. No edge lookup or local success equality is needed.
  @0 binary : ∀ k (site : B.M.Site) {δ : B.C.D.Env α} env ps h u v b →
    getDefinition sig h ≡ FunctionDef b →
    A.TermRun (More {{k}}) (B.M.guardOf site) env ps (TApp (TApp (TDef h) u) v) →
    I.Args δ env ps h Zero (B.C.B.arity h) (u ∷ v ∷ []) →
    I.Plan δ env ps (B.C.family h) (TApp (TApp (TDef h) u) v)
  binary k site {δ} env ps h u v b def (p , run) =
    B.plan k fl site {δ} env ps (TApp (TApp (TDef h) u) v) h (u ∷ v ∷ []) refl b def {p} run
