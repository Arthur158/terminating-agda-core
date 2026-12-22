{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Data; ReducesTo-refl-Rec; ReducesTo-refl-Pi;
   ReducesTo-refl-Sort; ReducesTo-refl-PrimTy; ReducesTo-refl-Level)
open import Agda.Core.Metatheory.ConversionReduction using (more-state)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionArguments using (Argument; identical; irrelevant; levels; arg-ok)
open import Agda.Core.Metatheory.LevelComparison using (below-ok; both)
open import Agda.Core.Metatheory.EliminationCompleteness using (module Helpers)

import Agda.Core.Metatheory.LevelTree as T

module Agda.Core.Metatheory.ComputedLevelType
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 a : Type α
  @0 u v t w : Term α
  @0 s : Sort α

-- The sort guard is essential for reflecting inequality. Conversion at
-- an irrelevant type can succeed independently of the level expressions.
@0 LevelAt : Context α → Type α → Set
LevelAt Γ a = (isPropSort (typeSort a) ≡ False) × ReducesTo Γ (unType a) TLevel

@0 exact : LevelAt Γ levelType
exact = refl , ReducesTo-refl-Level

private
  @0 read-head : (rs : Singleton sig) (fuel : Fuel) (Γ : Context α) (t : Term α)
    (b : Bool) (m : Maybe (Term α)) → reduce Γ rs t {{fuel}} ≡ m →
    Maybe ((b ≡ False) × ReducesTo Γ t TLevel)
  read-head rs fuel Γ t False (Just TLevel) h = Just (refl , (⟨ rs ⟩ (fuel ⟨ h ⟩)))
  read-head _ _ _ _ _ _ _ = Nothing

@0 inspect : (rs : Singleton sig) (fuel : Fuel) (Γ : Context α) (a : Type α) →
  Maybe (LevelAt Γ a)
inspect rs fuel Γ (El s t) = read-head rs fuel Γ t (isPropSort s) _ refl

-- The inspection budget is independent of the later comparison budgets.
-- Any successful exposure supplies a threshold for repeated inspections.
@0 inspect-ok : (rs : Singleton sig) → LevelAt Γ a →
  Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Σ[ h ∈ LevelAt Γ a ] inspect rs i Γ a ≡ Just h)
inspect-ok {Γ = Γ} {a = El s t} (sing sig) (np , (⟨ sing .sig ⟩ (n ⟨ p ⟩))) =
  n , λ i le → success i (more-state Γ (sing sig) (makeState t) le p)
  where
  @0 success : ∀ i → reduce Γ (sing sig) t {{i}} ≡ Just TLevel →
    Σ[ h ∈ LevelAt Γ (El s t) ] inspect (sing sig) i Γ (El s t) ≡ Just h
  success i q = go (isPropSort s) np _ refl q
    where
    @0 go : ∀ b → b ≡ False → ∀ m (e : reduce Γ (sing sig) t {{i}} ≡ m) → m ≡ Just TLevel →
      Σ[ h ∈ ((b ≡ False) × ReducesTo Γ t TLevel) ] read-head (sing sig) i Γ t b m e ≡ Just h
    go .False refl .(Just TLevel) e refl = _ , refl

@0 reflect : LevelAt Γ a → Γ ⊢ u ≅ v ∶ a → Γ ⊢ u ≅ v ∶ levelType
reflect h CRefl = CRefl
reflect (np , _) (CPropIrrel p) with trans (sym np) p
... | ()
reflect (np , h) (CTyRed r d) with ReducesTo-det h r
... | refl = reflect (np , ReducesTo-refl-Level) d
reflect h (CRedL r d) = CRedL r (reflect h d)
reflect h (CRedR r d) = CRedR r (reflect h d)
reflect h (CNeu n) = CNeu n
reflect h (CLevel p q) = CLevel p q
reflect (_ , h) (CFunEta _) with ReducesTo-det h ReducesTo-refl-Pi
... | ()
reflect (_ , h) (CRecEta _ _ _ _) with ReducesTo-det h ReducesTo-refl-Rec
... | ()
reflect (_ , h) (CTypeTerm _) with ReducesTo-det h ReducesTo-refl-Sort
... | ()
reflect (_ , h) (CDataCon _ _) with ReducesTo-det h ReducesTo-refl-Data
... | ()
reflect (_ , h) (CRecCon _ _) with ReducesTo-det h ReducesTo-refl-Rec
... | ()
reflect (_ , h) (CLit _ _ _ _ _) with ReducesTo-det h ReducesTo-refl-PrimTy
... | ()

-- Lift a comparison at any exposed type head through the production
-- checker's reduction and its syntactic equality and irrelevance shortcuts.
private
  @0 dispatch : (rs : Singleton sig) (Γ : Context α) (u v t w : Term α) (s : Sort α)
    (fe fr : Fuel) → (Σ[ r ∈ ReducesTo Γ t w ]
      runTCM (reduceTo Γ t) (MkTCEnv rs fe) ≡ Right (w ⟨ r ⟩)) →
    TCMOk (MkTCEnv rs fe) (convertTermAtWhnfType {{fl = fr}} Γ u v s w) →
    TCMOk (MkTCEnv rs fe) (convertTermCheck {{fl = More {{fr}}}} Γ u v (El s t))
  dispatch rs Γ u v t w s fe fr (r , e) (d , h) with synEqTerm u v
  ... | Just (Erased refl) with s
  ...   | STyp _ = CRefl , refl
  ...   | SProp _ = CPropIrrel refl , refl
  ...   | SSSet _ = CRefl , refl
  ...   | SInf _ = CRefl , refl
  ...   | SPropInf _ = CPropIrrel refl , refl
  ...   | SSSetInf _ = CRefl , refl
  dispatch rs Γ u v t w s fe fr (r , e) (d , h) | Nothing with s
  ... | STyp _ rewrite e | h = _ , refl
  ... | SProp _ = CPropIrrel refl , refl
  ... | SSSet _ rewrite e | h = _ , refl
  ... | SInf _ rewrite e | h = _ , refl
  ... | SPropInf _ = CPropIrrel refl , refl
  ... | SSSetInf _ rewrite e | h = _ , refl

@0 lift-head : (rs : Singleton sig) → ReducesTo Γ t w →
  EventuallyOkGen rs (λ i → convertTermAtWhnfType {{fl = i}} Γ u v s w) →
  EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v (El s t))
lift-head {Γ = Γ} {t} {w} {u} {v} {s} rs r ok =
  let n , h = Helpers.pair (Helpers.reduce-ok {rs = rs} r) ok
  in More {{n}} , λ where
    fe (More {{fr}}) le (FLeMore lr) →
      let p , q = h fe fr (fLe-trans (fLe-step n) le) lr
      in dispatch rs Γ u v t w s fe fr p q

@0 complete : (rs : Singleton sig) → LevelAt Γ a → Argument Γ u v levelType →
  EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a)
complete {Γ = Γ} rs _ (identical eq) = arg-ok rs Γ (identical eq)
complete rs _ (irrelevant ())
complete {Γ = Γ} {a = El s t} {u} {v} rs (_ , h) (levels p q) =
  lift-head {u = u} {v = v} {s = s} rs h
    (let n , run = Helpers.pair (below-ok rs Γ p) (below-ok rs Γ q)
     in n , λ fe fr le lr →
       let l , r = run fe fr le lr
       in both (MkTCEnv rs fe) (CLevel {k = s}) (checkLevelLeqF {{fl = fr}} Γ u Zero v)
            (checkLevelLeqF {{fl = fr}} Γ v Zero u) l r)

@0 compare-at : ∀ {m n} (rs : Singleton sig) → LevelAt Γ a → T.Tree Γ u m → T.Tree Γ v n →
  Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a))
    (Γ ⊢ u ≅ v ∶ a → ⊥)
compare-at rs h l r with T.compare-trees l r
... | Left arg = Left (complete rs h arg)
... | Right bad = Right λ cv → bad (T.reflect-term l r (reflect h cv))
