{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionReduction using (succeeds; more-state)
open import Agda.Core.Metatheory.LevelComparison using (SortPath; sorts)
open import Agda.Core.Metatheory.ConversionArguments using (same-name)
open import Agda.Core.Metatheory.DependentCompleteness using (Above; Infers; Checks; Forms)

module Agda.Core.Metatheory.EliminationCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 rs : Singleton sig

module Helpers where
  @0 pair : ∀ {P Q : Fuel → Fuel → Set} → Above P → Above Q → Above (λ i j → P i j × Q i j)
  pair (n , p) (m , q) = maxFuel n m , λ i j l r →
    p i j (fLe-trans (fLe-maxL n m) l) (fLe-trans (fLe-maxL n m) r) ,
    q i j (fLe-trans (fLe-maxR n m) l) (fLe-trans (fLe-maxR n m) r)

  @0 reduce-ok : ∀ {Γ : Context α} {t v} → ReducesTo Γ t v →
    Above (λ i _ → Σ[ red ∈ ReducesTo Γ t v ]
      runTCM (reduceTo Γ t) (MkTCEnv rs i) ≡ Right (v ⟨ red ⟩))
  reduce-ok {rs = sing .sig} {Γ = Γ} {t} {v} (⟨ sing .sig ⟩ (n ⟨ p ⟩)) =
    n , λ i j l _ →
      let h = more-state {{globals}} {{sig}} Γ (sing sig) (makeState {{globals}} {{sig}} t) l p
      in (⟨ sing sig ⟩ (i ⟨ h ⟩)) , succeeds {{globals}} {{sig}} Γ (sing sig) i t v h

  @0 yes : ∀ {b : Bool} → b ≡ True → (b == True) ≡ True
  yes refl = refl

open Helpers

@0 field-type : (Γ : Context α) (u : Term α) {r : NameRec} →
  TermS α (recParScope r) → NameProj r → Type α
field-type Γ u {r} ps f =
  let rec = sigRecs sig r
      fields = singTel (instRecConArgTel rec ps)
  in projectionType Γ (etaProjTermS fields (TProj {rn = r} u)) rec ps f

@0 projection : ∀ {Γ : Context α} {r : NameRec} {u s t ps} {f : NameProj r} →
  Infers rs Γ u (El s t) → ReducesTo Γ t (TRec r ps) →
  Checks rs Γ (TRec r ps) (sortType s) →
  propProjOk s (typeSort (field-type Γ u ps f)) ≡ True →
  Infers rs Γ (TProj u f) (field-type Γ u ps f)
projection {rs = rs} {Γ = Γ} {r} {u} {s} {t} {ps} {f} syn red wf ok =
  let n , h = pair syn (pair (reduce-ok {rs = rs} red) wf)
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore k) →
      let (d , ed) , (p , ep) , w , ew = h i j (fLe-trans (fLe-step n) l) k
      in go rs i j d p w ed ep ew
  where
  @0 go : ∀ (z : Singleton sig) i j (d : Γ ⊢ u ∶ El s t)
    (p : ReducesTo Γ t (TRec r ps)) (w : Γ ⊢ TRec r ps ∶ sortType s) →
    runTCM (inferTypeF {{fl = j}} Γ u) (MkTCEnv z i) ≡ Right (El s t , d) →
    runTCM (reduceTo Γ t) (MkTCEnv z i) ≡ Right (TRec r ps ⟨ p ⟩) →
    runTCM (checkTypeF {{fl = j}} Γ (TRec r ps) (sortType s)) (MkTCEnv z i) ≡ Right w →
    Σ[ e ∈ (Γ ⊢ TProj u f ∶ field-type Γ u ps f) ]
      runTCM (inferProjF {{fl = j}} Γ u f) (MkTCEnv z i) ≡ Right (field-type Γ u ps f , e)
  go (sing sig) i j d p w ed ep ew rewrite ed | ep with decIn (proj₂ r) (proj₂ r)
  ... | False ⟨ bad ⟩ = case bad refl of λ ()
  ... | True ⟨ refl ⟩ rewrite ew
    with propProjOk s (typeSort (field-type Γ u ps f)) == True
       | isEquality (propProjOk s (typeSort (field-type Γ u ps f))) True | yes ok
  ...   | True | _ | refl = _ , refl

@0 BranchesOK : ∀ {d : NameData} {cs : RScope (NameDataCon d)} {x : Name} →
  Singleton sig → (Γ : Context α) → (bs : Branches α d cs) →
  TermS α (dataParScope d) → TermS α (dataIxScope d) → Term α →
  Type (α ◂▸ dataIxScope d ▸ x) → Set
BranchesOK {d = d} rs Γ bs ps ix u rt =
  EventuallyOkGen rs (λ j → checkBranchesF {{fl = j}} Γ (singBranches bs) bs (sigData sig d) ps ix u rt)

@0 eliminate : ∀ {Γ : Context α} {x : Name} {d : NameData} {u s t ps ix}
  {bs : Branches α d (AllNameCon d)} {rt : Type (α ◂▸ dataIxScope d ▸ x)} →
  (let dt = sigData sig d
       ds = instDataSort dt ps) →
  Infers rs Γ u (El s t) → ReducesTo Γ t (TData d ps ix) →
  propElimOk ds (typeSort rt) bs ≡ True →
  Checks rs Γ (TData d ps ix) (sortType ds) → SortPath Γ s ds →
  Forms rs (caseMotiveCtx Γ d dt (sing (dataIxScope d)) ps x) rt →
  BranchesOK rs Γ bs ps ix u rt →
  Infers rs Γ (TCase d (sing (dataIxScope d)) u bs rt) (caseReturnType Γ u ix rt)
eliminate {rs = rs} {Γ = Γ} {x} {d} {u} {s} {t} {ps} {ix} {bs} {rt} syn red ok wf path motive branches =
  let m , cmp = sorts rs Γ path
      n , h = pair (pair syn (reduce-ok {rs = rs} red))
        (pair (pair wf (m , λ i j l _ → cmp i i l l)) (pair motive branches))
  in More {{n}} , λ where
    i (More {{j}}) l (FLeMore k) →
      let ((a , ea) , p , ep) , ((w , ew) , c , ec) , (b , eb) , z , ez = h i j (fLe-trans (fLe-step n) l) k
      in go rs i j a p w c b z ea ep ew ec eb ez
  where
  dt = sigData sig d
  ds = instDataSort dt ps
  r = sing (dataIxScope d)
  ctx = caseMotiveCtx Γ d dt r ps x
  @0 go : ∀ (z : Singleton sig) i j (a : Γ ⊢ u ∶ El s t)
    (p : ReducesTo Γ t (TData d ps ix)) (w : Γ ⊢ TData d ps ix ∶ sortType ds)
    (c : Γ ⊢ s ≅ˢ ds) (b : WfType ctx rt) (g : TyBranches Γ dt ps ix u rt bs) →
    (let ρ = MkTCEnv z i) →
    runTCM (inferTypeF {{fl = j}} Γ u) ρ ≡ Right (El s t , a) →
    runTCM (reduceTo Γ t) ρ ≡ Right (TData d ps ix ⟨ p ⟩) →
    runTCM (checkTypeF {{fl = j}} Γ (TData d ps ix) (sortType ds)) ρ ≡ Right w →
    runTCM (convSorts Γ s ds) ρ ≡ Right c →
    runTCM (checkTypeF {{fl = j}} ctx (unType rt) (sortType (typeSort rt))) ρ ≡ Right b →
    runTCM (checkBranchesF {{fl = j}} Γ (singBranches bs) bs dt ps ix u rt) ρ ≡ Right g →
    Σ[ e ∈ (Γ ⊢ TCase d r u bs rt ∶ caseReturnType Γ u ix rt) ]
      runTCM (inferCaseF {{fl = j}} Γ d r u bs rt) ρ ≡ Right (caseReturnType Γ u ix rt , e)
  go (sing sig) i j a p w c b g ea ep ew ec eb eg rewrite ea | ep | same-name d
    with propElimOk ds (typeSort rt) bs == True
       | isEquality (propElimOk ds (typeSort rt) bs) True | yes ok
  ... | True | pok | refl = _ , either-right ew (either-right ec (either-right eb (either-right eg refl)))

@0 BranchOK : ∀ {d : NameData} {c : NameDataCon d} {x : Name} →
  Singleton sig → (Γ : Context α) → Branch α c →
  TermS α (dataParScope d) → TermS α (dataIxScope d) → Term α →
  Type (α ◂▸ dataIxScope d ▸ x) → Set
BranchOK {d = d} rs Γ b ps ix u rt =
  EventuallyOkGen rs (λ j → checkBranchF {{fl = j}} Γ b (sigData sig d) ps ix u rt)

module @0 Split {Γ : Context α} {x : Name} {d : NameData}
  {ps : TermS α (dataParScope d)} {ix : TermS α (dataIxScope d)} {u : Term α}
  {rt : Type (α ◂▸ dataIxScope d ▸ x)} where

  opaque
    unfolding RScope caseRScope caseBsNil caseBsCons
    @0 empty : BranchesOK rs Γ BsNil ps ix u rt
    empty = None , λ i j _ _ → TyBsNil , refl

    @0 cons : ∀ {c : NameDataCon d} {cs} {b : Branch α c} {bs : Branches α d cs} →
      BranchOK rs Γ b ps ix u rt → BranchesOK rs Γ bs ps ix u rt →
      BranchesOK rs Γ (BsCons b bs) ps ix u rt
    cons {rs = rs} {b = b} {bs} p q =
      let n , h = pair p q
      in n , λ i j l k →
        let (w , ew) , z , ez = h i j l k
        in TyBsCons w z , go i j w z ew ez
      where
      @0 go : ∀ i j (w : TyBranch Γ (sigData sig d) ps ix u rt b)
        (z : TyBranches Γ (sigData sig d) ps ix u rt bs) →
        (let ρ = MkTCEnv rs i) →
        runTCM (checkBranchF {{fl = j}} Γ b (sigData sig d) ps ix u rt) ρ ≡ Right w →
        runTCM (checkBranchesF {{fl = j}} Γ (singBranches bs) bs (sigData sig d) ps ix u rt) ρ ≡ Right z →
        runTCM (checkBranchesF {{fl = j}} Γ (singBranches (BsCons b bs)) (BsCons b bs) (sigData sig d) ps ix u rt) ρ ≡ Right (TyBsCons w z)
      go i j w z ew ez with singBranches bs in h
      ... | sing _ rewrite ew | h | ez = refl

  @0 selected : ∀ {c : NameDataCon d} {args} {rhs : Term (α ◂▸ dataFieldScope c)} →
    ReducesTo Γ u (TDataCon c args) →
    Checks rs Γ (subst (extSubst (idSubst (singScope Γ)) args) rhs) (caseReturnType Γ u ix rt) →
    BranchOK rs Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) ps ix u rt
  selected {rs = rs} {c} {args} {rhs} red body =
    let n , h = pair (reduce-ok {rs = rs} red) body
    in n , λ i j l k →
      let (p , ep) , w , ew = h i j l k
      in go i j p w ep ew
    where
    @0 go : ∀ i j (p : ReducesTo Γ u (TDataCon c args))
      (w : Γ ⊢ subst (extSubst (idSubst (singScope Γ)) args) rhs ∶ caseReturnType Γ u ix rt) →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (TDataCon c args ⟨ p ⟩) →
      runTCM (checkTypeF {{fl = j}} Γ (subst (extSubst (idSubst (singScope Γ)) args) rhs) (caseReturnType Γ u ix rt)) ρ ≡ Right w →
      TCMOk ρ (checkBranchF {{fl = j}} Γ (BBranch (sing c) (sing (dataFieldScope c)) rhs) (sigData sig d) ps ix u rt)
    go i j p w ep ew rewrite ep | same-name d with decNamesInR c c
    ... | False ⟨ bad ⟩ = case bad refl of λ ()
    ... | True ⟨ refl ⟩ rewrite ew = _ , refl

  @0 excluded : ∀ {c k : NameDataCon d} {args} →
    ReducesTo Γ u (TDataCon k args) → (k ≡ c → ⊥) →
    BranchOK rs Γ (BAbsurd (sing c) (sing (dataFieldScope c))) ps ix u rt
  excluded {rs = rs} {c} {k} {args} red neq =
    let n , h = reduce-ok {rs = rs} red
    in n , λ i j l m → let p , ep = h i j l m in go i j p ep
    where
    @0 go : ∀ i j (p : ReducesTo Γ u (TDataCon k args)) →
      runTCM (reduceTo Γ u) (MkTCEnv rs i) ≡ Right (TDataCon k args ⟨ p ⟩) →
      TCMOk (MkTCEnv rs i) (checkBranchF {{fl = j}} Γ (BAbsurd (sing c) (sing (dataFieldScope c))) (sigData sig d) ps ix u rt)
    go i j p ep rewrite ep | same-name d with decNamesInR k c
    ... | True ⟨ eq ⟩ = case neq eq of λ ()
    ... | False ⟨ _ ⟩ = _ , refl
