{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness

open import Agda.Core.Metatheory.ConversionReduction
open import Agda.Core.Metatheory.LevelComparison

module Agda.Core.Metatheory.ConversionArguments
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α

@0 same-name : (x : NameIn α) → decNamesIn x x ≡ (True ⟨ refl ⟩)
same-name x with decNamesIn x x
... | True ⟨ refl ⟩ = refl
... | False ⟨ bad ⟩ = case bad refl of λ ()

@0 var-result : (Γ : Context α) (x : NameIn α) (m : Maybe (Term α))
  (e : lookupLet Γ (proj₂ x) ≡ m) → m ≡ Nothing → ∀ env →
  Σ[ d ∈ (Γ ⊢ TVar x ~ TVar x ∶ lookupVar Γ x) ]
    runTCM (neutralLookup Γ x m e) env ≡ Right (lookupVar Γ x , d)
var-result Γ x .Nothing e refl env = CNVar e , refl

@0 neutral-var : (Γ : Context α) (x : NameIn α) → lookupLet Γ (proj₂ x) ≡ Nothing
  → ∀ fl env → Σ[ d ∈ (Γ ⊢ TVar x ~ TVar x ∶ lookupVar Γ x) ]
    runTCM (convertNeutral {{fl = More {{fl}}}} Γ (TVar x) (TVar x)) env ≡ Right (lookupVar Γ x , d)
neutral-var Γ x e fl env rewrite same-name x = var-result Γ x _ refl e env

@0 same-arg : (Γ : Context α) (u v : Term α) (s : Sort α) (t : Term α)
  → (e : u ≡ v) → synEqTerm u v ≡ Just (Erased e) → ∀ fl env
  → TCMOk env (convertTermCheck {{fl = More {{fl}}}} Γ u v (El s t))
same-arg Γ u v s t e h fl env with synEqTerm u v | h
... | Nothing | ()
... | Just (Erased refl) | _ with s
...   | STyp _ = CRefl , refl
...   | SProp _ = CPropIrrel refl , refl
...   | SSSet _ = CRefl , refl
...   | SInf _ = CRefl , refl
...   | SPropInf _ = CPropIrrel refl , refl
...   | SSSetInf _ = CRefl , refl

-- Terms in a telescope are compared at the type obtained by
-- substituting the preceding arguments from the left spine.
data Argument (Γ : Context α) : Term α → Term α → Type α → Set where
  identical : ∀ {u a} → synEqTerm u u ≡ Just (Erased refl) → Argument Γ u u a
  irrelevant : ∀ {u v s t} → isPropSort s ≡ True → Argument Γ u v (El s t)
  levels : ∀ {u v} → Below Γ u Zero v → Below Γ v Zero u → Argument Γ u v levelType

@0 level-arg : (rs : Singleton sig) (Γ : Context α) (u v : Term α) (fe fr : Fuel)
  → TCMOk (MkTCEnv rs (More {{fe}})) (checkLevelLeqF {{fl = fr}} Γ u Zero v)
  → TCMOk (MkTCEnv rs (More {{fe}})) (checkLevelLeqF {{fl = fr}} Γ v Zero u)
  → TCMOk (MkTCEnv rs (More {{fe}})) (convertTermCheck {{fl = More {{fr}}}} Γ u v levelType)
level-arg rs Γ u v fe fr p q with synEqTerm u v
... | Just (Erased refl) = CRefl , refl
... | Nothing =
  let cv , e = both _ (CLevel {k = levelSort}) (checkLevelLeqF {{fl = fr}} Γ u Zero v)
                 (checkLevelLeqF {{fl = fr}} Γ v Zero u) p q
  in _ , map-right _ e

@0 arg-ok : (rs : Singleton sig) (Γ : Context α) → ∀ {u v a} → Argument Γ u v a →
  EventuallyOkGen rs (λ fl → convertTermCheck {{fl = fl}} Γ u v a)
arg-ok rs Γ {u} {a = El s t} (identical eq) =
  More {{None}} , λ where fe (More {{fl}}) _ (FLeMore _) → same-arg Γ u u s t refl eq fl (MkTCEnv rs fe)
arg-ok rs Γ (irrelevant {s = SProp _} _) =
  More {{None}} , λ where fe (More {{fl}}) _ (FLeMore _) → CPropIrrel refl , refl
arg-ok rs Γ (irrelevant {s = SPropInf _} _) =
  More {{None}} , λ where fe (More {{fl}}) _ (FLeMore _) → CPropIrrel refl , refl
arg-ok rs Γ {u} {v} (levels p q) =
  let n , h = below-ok rs Γ p
      m , g = below-ok rs Γ q
      i = fLe-maxL n m
      j = fLe-maxR n m
  in More {{maxFuel n m}} , λ where
    (More {{fe}}) (More {{fr}}) (FLeMore le) (FLeMore lr) →
      let k = fLe-trans le (fLe-step fe)
      in level-arg rs Γ u v fe fr (h _ _ (fLe-trans i k) (fLe-trans i lr))
                                 (g _ _ (fLe-trans j k) (fLe-trans j lr))

data Arguments (Γ : Context α) : ∀ {@0 β : RScope Name} → TermS α β → TermS α β → Telescope α β → Set where
  done : Arguments Γ TSNil TSNil EmptyTel
  next : ∀ {@0 β : RScope Name} {x q a u v} {us vs : TermS α β} {tel : Telescope (α ▸ x) β}
    → Argument Γ u v a
    → Arguments Γ us vs (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel)
    → Arguments Γ (TSCons u us) (TSCons v vs) (ExtendTel q x a tel)

opaque
  unfolding caseTermSNil caseTermSCons
  @0 args-ok : (rs : Singleton sig) (Γ : Context α)
    → ∀ {@0 β : RScope Name} {us vs : TermS α β} {tel} → Arguments Γ us vs tel
    → EventuallyOkGen rs (λ fl → convertTermSs {{fl = fl}} Γ us vs tel)
  args-ok rs Γ done = None , λ _ _ _ _ → CSNil , refl
  args-ok rs Γ (next p ps) =
    let n , h = arg-ok rs Γ p
        m , g = args-ok rs Γ ps
        i = fLe-maxL n m
        j = fLe-maxR n m
    in maxFuel n m , λ fe fr le lr →
      let cv , e = h fe fr (fLe-trans i le) (fLe-trans i lr)
          cs , es = g fe fr (fLe-trans j le) (fLe-trans j lr)
      in CSCons cv cs , either-right e (either-right es refl)

private open module @0 G = Globals globals

-- Track the exact type synthesized by the neutral converter. In an
-- application, it is the left argument that instantiates the result.
data NeutralPath (Γ : Context α) : Term α → Term α → Type α → Set where
  variable-path : (x : NameIn α) → lookupLet Γ (proj₂ x) ≡ Nothing
    → NeutralPath Γ (TVar x) (TVar x) (lookupVar Γ x)
  axiom-path : (f : NameIn defScope) → getDefinition sig f ≡ AxiomDef
    → NeutralPath Γ (TDef f) (TDef f) (getType sig f)
  apply-path : ∀ {u v a q x dom cod l r}
    → NeutralPath Γ u v a → ReducesTo Γ (unType a) (TPi q x dom cod)
    → Argument Γ l r dom
    → NeutralPath Γ (TApp u l) (TApp v r) (substTop (singScope Γ) l cod)

@0 def-result : (Γ : Context α) (f : NameIn defScope) (d : SigDefinition)
  (e : getDefinition sig f ≡ d) → d ≡ AxiomDef → ∀ env →
  Σ[ t ∈ (Γ ⊢ TDef f ~ TDef f ∶ getType sig f) ]
    runTCM (neutralDefinition Γ f (getType sig f) refl d e) env ≡ Right (getType sig f , t)
def-result Γ f .AxiomDef e refl env = _ , refl

@0 neutral-def : (Γ : Context α) (f : NameIn defScope) → getDefinition sig f ≡ AxiomDef
  → ∀ fl fe → Σ[ d ∈ (Γ ⊢ TDef f ~ TDef f ∶ getType sig f) ]
    runTCM (convertNeutral {{fl = More {{fl}}}} Γ (TDef f) (TDef f)) (MkTCEnv (sing sig) fe)
      ≡ Right (getType sig f , d)
neutral-def Γ f e fl fe rewrite same-name f = def-result Γ f _ refl e _

@0 neutral-ok : (rs : Singleton sig) (Γ : Context α) → ∀ {u v a} → NeutralPath Γ u v a
  → Σ[ n ∈ Fuel ] (∀ fe fr → n ≤F fe → n ≤F fr → Σ[ d ∈ (Γ ⊢ u ~ v ∶ a) ]
      runTCM (convertNeutral {{fl = fr}} Γ u v) (MkTCEnv rs fe) ≡ Right (a , d))
neutral-ok rs Γ (variable-path x e) =
  More {{None}} , λ where fe (More {{fl}}) _ (FLeMore _) → neutral-var Γ x e fl (MkTCEnv rs fe)
neutral-ok (sing sig) Γ (axiom-path f e) =
  More {{None}} , λ where fe (More {{fl}}) _ (FLeMore _) → neutral-def Γ f e fl fe
neutral-ok (sing sig) Γ (apply-path {a = a} {q} {x} {dom} {cod} t (⟨ sing sig ⟩ (f ⟨ p ⟩)) arg) =
  let n , h = neutral-ok (sing sig) Γ t
      m , g = arg-ok (sing sig) Γ arg
      i = fLe-maxL n m
      j = fLe-maxR n m
      k = maxFuel n m
  in More {{maxFuel k f}} , λ where
    fe (More {{fl}}) le (FLeMore lr) →
      let en = fLe-trans (fLe-step (maxFuel k f)) le
          ev = fLe-trans (fLe-maxL k f) en
          rec = fLe-trans (fLe-maxL k f) lr
          d , ed = h fe fl (fLe-trans i ev) (fLe-trans i rec)
          c , ec = g fe fl (fLe-trans j ev) (fLe-trans j rec)
          pa = more-state Γ (sing sig) (makeState (unType a)) (fLe-trans (fLe-maxR k f) en) p
          ea = succeeds Γ (sing sig) fe (unType a) (TPi q x dom cod) pa
      in _ , either-right ed (either-right (either-right ea refl) (either-right ec refl))

@0 data-head : (rs : Singleton sig) (Γ : Context α) (d : NameData)
  (ps qs : TermS α (dataParScope d)) (is js : TermS α (dataIxScope d))
  → Arguments Γ ps qs (instDataParTel (sigData sig d))
  → Arguments Γ is js (instDataIxTel (sigData sig d) ps)
  → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ (TData d ps is) (TData d qs js))
data-head (sing sig) Γ d ps qs is js p i =
  let n , h = args-ok (sing sig) Γ p
      m , g = args-ok (sing sig) Γ i
      a = fLe-maxL n m
      b = fLe-maxR n m
  in maxFuel n m , λ fe fr le lr →
    go fe fr (h fe fr (fLe-trans a le) (fLe-trans a lr)) (g fe fr (fLe-trans b le) (fLe-trans b lr))
  where
    @0 go : ∀ fe fr → (let env = MkTCEnv (sing sig) fe)
      → TCMOk env (convertTermSs {{fl = fr}} Γ ps qs (instDataParTel (sigData sig d)))
      → TCMOk env (convertTermSs {{fl = fr}} Γ is js (instDataIxTel (sigData sig d) ps))
      → TCMOk env (convertTypeTermWhnf {{fl = fr}} Γ (TData d ps is) (TData d qs js))
    go fe fr (cp , ep) (ci , ei) rewrite same-name d =
      CTData d cp ci , either-right ep (either-right ei refl)

@0 record-head : (rs : Singleton sig) (Γ : Context α) (r : NameRec)
  (ps qs : TermS α (recParScope r))
  → Arguments Γ ps qs (instRecParTel (sigRecs sig r))
  → EventuallyOkGen rs (λ fl → convertTypeTermWhnf {{fl = fl}} Γ (TRec r ps) (TRec r qs))
record-head (sing sig) Γ r ps qs p =
  let n , h = args-ok (sing sig) Γ p
  in n , λ fe fr le lr → go fe fr (h fe fr le lr)
  where
    @0 go : ∀ fe fr → (let env = MkTCEnv (sing sig) fe)
      → TCMOk env (convertTermSs {{fl = fr}} Γ ps qs (instRecParTel (sigRecs sig r)))
      → TCMOk env (convertTypeTermWhnf {{fl = fr}} Γ (TRec r ps) (TRec r qs))
    go fe fr (cp , ep) rewrite same-name r = CTRec r cp , either-right ep refl
