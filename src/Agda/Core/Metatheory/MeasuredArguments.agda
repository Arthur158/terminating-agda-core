{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
import Agda.Core.Metatheory.MeasuredCalls as MC
open import Agda.Core.Metatheory.SizeDomain
open import Agda.Core.Metatheory.CoreMetatheory using (module Measures)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)

module Agda.Core.Metatheory.MeasuredArguments
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain) where

open Domain D
open Measures D

private variable
  @0 α : Scope Name
  @0 x : Name
  v w : VecVal
  a b : Carrier
  r : SizeRow
  t u : Term mempty
  env : SizeEnv α
  θ : Subst α mempty

-- Column zero is reserved for guardedness.
@0 atColumn : VecVal → Index → Index → Carrier
atColumn v j Zero = v j
atColumn v j (Suc i) = atColumn v (Suc j) i

@0 parameter-row : ∀ j i ar (v : VecVal) →
  SatRowFrom j (unitRow i ar) (atColumn v j i) v
parameter-row j i Zero v = tt
parameter-row j Zero (Suc ar) v = reflexive , unknownRow-sound (Suc j) ar _ v
parameter-row j (Suc i) (Suc ar) v = tt , parameter-row (Suc j) i ar v

@0 field-row : ∀ j r → b ≺ a → SatRowFrom j r a v → SatRowFrom j (descRow r) b v
field-row j [] p _ = tt
field-row j (OUn ∷ r) p (_ , q) = tt , field-row (Suc j) r p q
field-row j (OLe ∷ r) p (h , q) = strict-weak p h , field-row (Suc j) r p q
field-row j (OLt ∷ r) p (h , q) = strict-weak p (forget h) , field-row (Suc j) r p q

@0 retain-strict : ∀ j r → b ≼ a → SatRowFrom j r a v → SatRowFrom j (appStrictRow r) b v
retain-strict j [] p _ = tt
retain-strict j (OUn ∷ r) p (_ , q) = tt , retain-strict (Suc j) r p q
retain-strict j (OLe ∷ r) p (_ , q) = tt , retain-strict (Suc j) r p q
retain-strict j (OLt ∷ r) p (h , q) = weak-strict p h , retain-strict (Suc j) r p q

@0 after : List (Term mempty) → SizeRow → SizeRow
after [] r = r
after (_ ∷ xs) r = after xs (appStrictRow r)

@0 more : ∀ xs j r → SatRowFrom j r b v → SatRowFrom j (after xs r) b v
more [] j r p = p
more (_ ∷ xs) j r p = more xs j (appStrictRow r) (retain-strict j r reflexive p)

@0 applied-input : ∀ j i ar b v → SatRowFrom j (appStrictRow (unitRow i ar)) b v
applied-input j i Zero b v = tt
applied-input j Zero (Suc ar) b v = tt , retain-strict (Suc j) (unknownRow ar) reflexive
  (unknownRow-sound (Suc j) ar b v)
applied-input j (Suc i) (Suc ar) b v = tt , applied-input (Suc j) i ar b v

@0 strict-min : ∀ o p → appStrictOrder (minOrder o p) ≡ minOrder (appStrictOrder o) (appStrictOrder p)
strict-min OLt _ = refl
strict-min OLe OLt = refl
strict-min OLe OLe = refl
strict-min OLe OUn = refl
strict-min OUn OLt = refl
strict-min OUn OLe = refl
strict-min OUn OUn = refl

@0 strict-join : ∀ r s → appStrictRow (joinRows r s) ≡ joinRows (appStrictRow r) (appStrictRow s)
strict-join [] s = refl
strict-join (_ ∷ _) [] = refl
strict-join (o ∷ r) (p ∷ s) rewrite strict-min o p | strict-join r s = refl

@0 join-after : ∀ xs r s → SatRowFrom (Suc Zero) (after xs r) b v →
  SatRowFrom (Suc Zero) (after xs s) b v → SatRowFrom (Suc Zero) (after xs (joinRows r s)) b v
join-after [] r s = joinRows-sound (Suc Zero) r s
join-after (_ ∷ xs) r s rewrite strict-join r s = join-after xs (appStrictRow r) (appStrictRow s)

-- A rank is observed at a closed head with a particular application spine.
-- There need not be any observation at the empty spine for a function field.
module Observe (Rank : Term mempty → List (Term mempty) → Carrier → Set) where
  @0 Sound : VecVal → SizeRow → Term mempty → Set
  Sound v r t = ∀ xs b → Rank t xs b → SatRowFrom (Suc Zero) (after xs r) b v

  @0 untracked : ∀ ar → Sound v (unknownRow ar) t
  untracked ar xs b _ = more xs (Suc Zero) (unknownRow ar) (unknownRow-sound (Suc Zero) ar b _)

  @0 input : ∀ i ar → (∀ b → Rank t [] b → b ≡ atColumn v (Suc Zero) i)
    → Sound v (unitRow i ar) t
  input i ar same [] b p rewrite same b p = parameter-row (Suc Zero) i ar _
  input i ar same (x ∷ xs) b p = more xs (Suc Zero) (appStrictRow (unitRow i ar))
    (applied-input (Suc Zero) i ar b _)

  @0 subterm : ∀ r → SatRowFrom (Suc Zero) r a v →
    (∀ xs b → Rank t xs b → b ≺ a) → Sound v (descRow r) t
  subterm r parent below xs b p = more xs (Suc Zero) (descRow r)
    (field-row (Suc Zero) r (below xs b p) parent)

  @0 application : (∀ xs b → Rank (TApp t u) xs b → Rank t (u ∷ xs) b)
    → Sound v r t → Sound v (appStrictRow r) (TApp t u)
  application {u = u} push h xs b p = h (u ∷ xs) b (push xs b p)

  record Env (v : VecVal) (env : SizeEnv α) (θ : Subst α mempty) : Set where
    field
      @0 binding : ∀ i → Sound v (lookupSizeEnv env i) (substTerm θ (TVar i))
  open Env public

  opaque
    unfolding ScopeThings lookupSizeEnv
    @0 empty : Env v SEEmpty SNil
    binding empty (⟨ _ ⟩ (_ ⟨ () ⟩))

    @0 extend : Env v env θ → Sound v r t →
      Env v (SEExtend r env) (θ ▹ x ↦ t)
    binding (extend ρ h) (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = h
    binding (extend {v = v} {env = env} {θ = θ} {t = t} {x = x} ρ h) (⟨ y ⟩ (Suc k ⟨ IsSuc p ⟩)) =
      transport (Sound v (lookupSizeEnv env (⟨ y ⟩ (k ⟨ p ⟩))))
        (sym (lookupSubst-cons-there-c {y = x} θ t y (k ⟨ p ⟩))) (binding ρ (⟨ y ⟩ (k ⟨ p ⟩)))

  -- A nullary value is below each witnessed row. The witness need not
  -- be the rank of the bare binder (a function might have no such rank).
  data Bounds (v : VecVal) (b : Carrier) : ∀ {@0 α} → SizeEnv α → Set where
    nil : Bounds v b SEEmpty
    add : ∀ {a r} {@0 α x} {env : SizeEnv α} → b ≼ a → SatRowFrom (Suc Zero) r a v →
      Bounds v b env → Bounds v b (SEExtend {x = x} r env)

  @0 nullary : ∀ ar → Bounds v b env → SatRowFrom (Suc Zero) (nullaryRow ar env) b v
  nullary ar nil = unknownRow-sound (Suc Zero) ar _ _
  nullary ar (add {r = r} {env = env} p h rest) =
    joinRows-sound (Suc Zero) (appStrictRow r) (nullaryRow ar env)
      (retain-strict (Suc Zero) r p h) (nullary ar rest)

  -- Every field is compared with the same scrutinee. Field observations
  -- can depend on the whole application spine, including later arguments.
  @0 Smaller : ∀ {@0 β} → Carrier → TermS mempty β → Set
  Smaller a TSNil = ⊤
  Smaller a (TSCons t ts) = (∀ xs b → Rank t xs b → b ≺ a) × Smaller a ts

  opaque
    unfolding ScopeThings RScope extScope extendSizeEnvR
    @0 fields : ∀ {@0 β} (scope : Singleton β) (ts : TermS mempty β) →
      Env v env θ → SatRowFrom (Suc Zero) r a v → Smaller a ts →
      Env v (extendSizeEnvR scope (descRow r) env) (extSubst θ ts)
    fields (sing []) TSNil ρ h _ = ρ
    fields (sing (Erased _ ∷ β)) (TSCons t ts) ρ h (small , rest) =
      fields (sing β) ts (extend ρ (subterm _ h small)) h rest

  module InScope {@0 α : Scope Name} (ar : Index) (env : SizeEnv α)
    (eqs : List (PatEq α)) (θ : Subst α mempty) (v : VecVal) where

    -- Reconstruction needs preservation of observations by the matched
    -- equation. A checker lookup alone does not assert semantic equality.
    @0 Matches : Term α → NameIn α → Set
    Matches e i = ∀ xs b → Rank (substTerm θ e) xs b → Rank (substTerm θ (TVar i)) xs b

    @0 Least : Term α → Set
    Least e = ∀ xs b → Rank (substTerm θ e) xs b → Bounds v b env

    -- The index must agree with the actual termSizeRow result. These
    -- cases can be selected by reduction for concrete pattern equations.
    data ConstructorRow (e : Term α) : SizeRow → Set where
      unmatched : ConstructorRow e (unknownRow ar)
      matched : ∀ i → Matches e i → ConstructorRow e (lookupSizeEnv env i)
      base : Least e → ConstructorRow e (nullaryRow ar env)
      base-match : ∀ i → Least e → Matches e i →
        ConstructorRow e (joinRows (nullaryRow ar env) (lookupSizeEnv env i))

    @0 constructor-sound : ∀ {e r} → Env v env θ → ConstructorRow e r →
      Sound v r (substTerm θ e)
    constructor-sound ρ unmatched = untracked ar
    constructor-sound ρ (matched i same) xs b p = binding ρ i xs b (same xs b p)
    constructor-sound ρ (base least) xs b p =
      more xs (Suc Zero) (nullaryRow ar env) (nullary ar (least xs b p))
    constructor-sound ρ (base-match i least same) xs b p =
      join-after xs (nullaryRow ar env) (lookupSizeEnv env i)
        (more xs (Suc Zero) (nullaryRow ar env) (nullary ar (least xs b p)))
        (binding ρ i xs b (same xs b p))

    @0 Supported : Term α → Set
    Supported (TApp f u) = Supported f ×
      (∀ xs b → Rank (substTerm θ (TApp f u)) xs b →
        Rank (substTerm θ f) (substTerm θ u ∷ xs) b)
    Supported (TAnn e A) = Supported e ×
      (∀ xs b → Rank (substTerm θ (TAnn e A)) xs b → Rank (substTerm θ e) xs b)
    Supported e@(TDataCon _ _) = ConstructorRow e (termSizeRow ar env eqs e)
    Supported _ = ⊤

    @0 sound : ∀ e → Env v env θ → Supported e →
      Sound v (termSizeRow ar env eqs e) (substTerm θ e)
    sound (TVar i) ρ _ = binding ρ i
    sound (TApp f u) ρ (h , push) = application push (sound f ρ h)
    sound (TAnn e A) ρ (h , strip) xs b p = sound e ρ h xs b (strip xs b p)
    sound (TDataCon c us) ρ h = constructor-sound ρ h
    sound (TDef _) ρ _ = untracked ar
    sound (TData _ _ _) ρ _ = untracked ar
    sound (TRec _ _) ρ _ = untracked ar
    sound (TRecCon _ _) ρ _ = untracked ar
    sound (TLam _ _) ρ _ = untracked ar
    sound (TProj _ _) ρ _ = untracked ar
    sound (TCase _ _ _ _ _) ρ _ = untracked ar
    sound (TPi _ _ _ _) ρ _ = untracked ar
    sound (TSort _) ρ _ = untracked ar
    sound TLevel ρ _ = untracked ar
    sound TLZero ρ _ = untracked ar
    sound (TLSuc _) ρ _ = untracked ar
    sound (TLMax _ _) ρ _ = untracked ar
    sound (TPrimTy _) ρ _ = untracked ar
    sound (TLit _) ρ _ = untracked ar
    sound (TLet _ _ _) ρ _ = untracked ar

    @0 let-body : ∀ {@0 x} e → Env v env θ → Supported e →
      Env v (SEExtend (termSizeRow ar env eqs e) env) (θ ▹ x ↦ substTerm θ e)
    let-body e ρ h = extend ρ (sound e ρ h)

    @0 branch : ∀ {@0 β} e (scope : Singleton β) (ts : TermS mempty β) →
      Env v env θ → Supported e → Rank (substTerm θ e) [] a → Smaller a ts →
      Env v (extendSizeEnvR scope (descRow (termSizeRow ar env eqs e)) env) (extSubst θ ts)
    branch e scope ts ρ h p = fields scope ts ρ (sound e ρ h [] _ p)

    data Arguments (w : VecVal) : Index → Index → List (Term α) → Set where
      done : ∀ {i args} → Arguments w i Zero args
      missing : ∀ {i n} → Arguments w i n []
      arg : ∀ {i n e es} → Supported e → Rank (substTerm θ e) [] (w i) →
        Arguments w (Suc i) n es → Arguments w i (Suc n) (e ∷ es)

    @0 rows : ∀ {i n args} → Env v env θ → Arguments w i n args →
      SatMatFrom i (buildArgRows ar n env eqs args) w v
    rows ρ done = tt
    rows {n = Zero} ρ missing = tt
    rows {n = Suc n} ρ missing =
      (tt , unknownRow-sound (Suc Zero) ar _ v) , rows {n = n} ρ missing
    rows ρ (arg {e = e} h p rest) = (tt , sound e ρ h [] _ p) , rows ρ rest

    @0 matrix-sound : ∀ gd {n args} → Env v env θ → SatOrd gd (w Zero) (v Zero) →
      Arguments w (Suc Zero) n args → SatMat (buildCallMat gd ar n env eqs args) w v
    matrix-sound gd ρ g args =
      (g , unknownRow-sound (Suc Zero) ar _ v) , rows ρ args

  -- Only direct function calls carry a certificate for this entire spine.
  -- An unrelated coverage proof (for example TCApp) cannot discharge Site.
  module Checked {State : Set} (step : State → State → Set) (@0 graph : List CallEdge)
    (@0 name : State → Nat) (@0 tracked : State → Index) (@0 measure : State → VecVal) where
    module C = MC D
    module E = C.Execution step graph name tracked measure

    module At (x y : State) {@0 α : Scope Name} (ar : Index) (gd : Order)
      (env : SizeEnv α) (eqs : List (PatEq α)) (θ : Subst α mempty) where
      module @0 S = InScope ar env eqs θ (measure x)

      data Site {t : Term α} :
        TermCallsCovered graph (name x) ar gd env eqs t → Set where
        direct : ∀ {h body def args spine hit rest} →
          nameInNat h ≡ name y →
          C.Strict (tracked x) Zero (tracked y) (buildCallMat gd ar (funArity body) env eqs args) →
          S.Arguments (measure y) (Suc Zero) (funArity body) args →
          Site (TCFunCall h body def args spine hit rest)

      @0 realize : ∀ {t} (p : TermCallsCovered graph (name x) ar gd env eqs t) →
        Env (measure x) env θ → SatOrd gd (measure y Zero) (measure x Zero) →
        Site p → E.Realizes x y
      realize (TCFunCall h body _ args _ hit _) ρ g (direct dest strict ranked) =
        E.via (Suc ar) (buildCallMat gd ar (funArity body) env eqs args)
          (transport (λ k → edgeInBool (MkCallEdge (name x) (Suc ar) k
            (buildCallMat gd ar (funArity body) env eqs args)) graph ≡ True) dest hit)
          strict (S.matrix-sound gd ρ g ranked)
