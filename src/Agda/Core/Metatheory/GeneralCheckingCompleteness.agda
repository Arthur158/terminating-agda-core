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
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionFragment using (Fragment)
import Agda.Core.Metatheory.DependentCompleteness as D
import Agda.Core.Metatheory.ConstructorCompleteness as C
import Agda.Core.Metatheory.EliminationCompleteness as E
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.NeutralCompleteness as N
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge

-- | Part VI: General checking and inference completeness by mutual induction
-- over ALL 26 TyTerm constructors (via GenSynth / GenCheck / GenArgs / GenArms).
--
-- Proves:
--   1. Direct worker-level completeness for all 9 constructors not directly
--      in DependentFragment (TDef, SProp, SSSet, SInf, SPropInf, SSSetInf,
--      TLMax, TPrimTy, TLit) without routing through `certified`.
--   2. Mutual completeness:
--        genSynth-complete : GenSynth Γ u a → D.Infers rs Γ u a
--        genCheck-complete : GenCheck Γ u a → D.Checks rs Γ u a
--        genArgs-complete  : GenArgs Γ us tel → C.Spine rs Γ us tel
--        genArms-complete  : GenArms Γ ps ix u rt bs → E.BranchesOK rs Γ bs ps ix u rt
--   3. Public entry-point completeness for inferType, checkType, inferRegular,
--      checkRegular.
--   4. Soundness of GenSynth, GenCheck, GenForm back to declarative typing.
module Agda.Core.Metatheory.GeneralCheckingCompleteness
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a b : Type α
  @0 rs : Singleton sig

-- =========================================================================
-- 1. Direct worker-level synthesis combinators for the 9 additional rules
-- =========================================================================

@0 prop-synth : D.Checks rs Γ u levelType →
  D.Infers rs Γ (TSort (SProp u)) (sortType (STyp (TLSuc u)))
prop-synth (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let d , e = h i j (fLe-trans (fLe-step n) l) r
    in TyProp d , either-right e refl

@0 sset-synth : D.Checks rs Γ u levelType →
  D.Infers rs Γ (TSort (SSSet u)) (sortType (SSSet (TLSuc u)))
sset-synth (n , h) = More {{n}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let d , e = h i j (fLe-trans (fLe-step n) l) r
    in TySSet d , either-right e refl

@0 lmax-synth : D.Checks rs Γ u levelType → D.Checks rs Γ v levelType →
  D.Infers rs Γ (TLMax u v) levelType
lmax-synth (n , hu) (m , hv) = More {{maxFuel n m}} , λ where
  i (More {{j}}) l (FLeMore r) →
    let k = fLe-trans (fLe-step (maxFuel n m)) l
        du , eu = hu i j (fLe-trans (fLe-maxL n m) k) (fLe-trans (fLe-maxL n m) r)
        dv , ev = hv i j (fLe-trans (fLe-maxR n m) k) (fLe-trans (fLe-maxR n m) r)
    in TyLMax du dv , either-right eu (either-right ev refl)

-- =========================================================================
-- 2. Mutual completeness over all 26 TyTerm constructors
-- =========================================================================

module @0 Solve (rs : Singleton sig) where
  @0 syn  : GenSynth Γ u a → D.Infers rs Γ u a
  @0 chk  : GenCheck Γ u a → D.Checks rs Γ u a
  @0 args : ∀ {@0 r} {Γ : Context α} {us : TermS α r} {tel} →
    GenArgs Γ us tel → C.Spine rs Γ us tel
  @0 arms : ∀ {Γ : Context α} {d : NameData} {cs x ps ix u}
    {rt : Type (α ◂▸ dataIxScope d ▸ x)} {bs : Branches α d cs} →
    GenArms Γ ps ix u rt bs → E.BranchesOK rs Γ bs ps ix u rt

  syn {Γ = Γ} GenSynth.var            = inferTypeF-complete-gen Γ TyTVar tt
  syn {Γ = Γ} GenSynth.def            = inferTypeF-complete-gen Γ TyDef tt
  syn {Γ = Γ} GenSynth.level          = inferTypeF-complete-gen Γ TyLevel tt
  syn {Γ = Γ} GenSynth.lzero          = inferTypeF-complete-gen Γ TyLZero tt
  syn (GenSynth.lsuc p)               = D.successor (chk p)
  syn (GenSynth.lmax p q)             = lmax-synth (chk p) (chk q)
  syn {Γ = Γ} (GenSynth.prim-ty pt)   = inferTypeF-complete-gen Γ (TyPrimTy pt) tt
  syn {Γ = Γ} (GenSynth.lit l)        = inferTypeF-complete-gen Γ (TyLit l) tt
  syn (GenSynth.universe p)           = D.universe (chk p)
  syn (GenSynth.prop p)               = prop-synth (chk p)
  syn (GenSynth.sset p)               = sset-synth (chk p)
  syn {Γ = Γ} GenSynth.inf            = inferTypeF-complete-gen Γ TyInf tt
  syn {Γ = Γ} GenSynth.prop-inf       = inferTypeF-complete-gen Γ TyPropInf tt
  syn {Γ = Γ} GenSynth.sset-inf       = inferTypeF-complete-gen Γ TySSetInf tt
  syn (GenSynth.pi l k p q)           = D.function (chk l) (chk k) (chk p) (chk q)
  syn (GenSynth.ann l w t)            = D.annotate (chk l) (chk w) (chk t)
  syn (GenSynth.app f red w t)        = D.application (syn f) red (chk w) (chk t)
  syn (GenSynth.let-infer t w d z)    = D.binding (syn t) (chk w) (syn d) (chk z)
  syn (GenSynth.family p i)           = C.family (args p) (args i)
  syn (GenSynth.record-type p)        = C.record-type (args p)
  syn (GenSynth.project t r w p)      = E.projection (syn t) r (chk w) p
  syn (GenSynth.split t r p w s m b)  = E.eliminate (syn t) r p (chk w) s (chk m) (arms b)

  chk (GenCheck.via p d c)            = D.check-at p (syn d) c
  chk (GenCheck.lam r w z d p)        = D.abstraction r (chk w) (chk z) (chk d) p
  chk (GenCheck.let-at t w d c)       = D.check-binding (syn t) (chk w) (chk d) c
  chk (GenCheck.construct r p f c)    = C.construct r (args p) (args f) c
  chk (GenCheck.build-record r p f c) = C.build-record r (args p) (args f) c

  args GenArgs.nil                    = C.nil
  args (GenArgs.cons t ts)            = C.cons (chk t) (args ts)

  arms GenArms.done                   = E.Split.empty
  arms (GenArms.unindexed r e t bs)   = E.Split.cons (N.Split.unindexed r e (chk t)) (arms bs)
  arms (GenArms.index-stuck r e plan t bs) =
    E.Split.cons (N.Split.index-stuck r e (V.stuck {rs = rs} plan) (chk t)) (arms bs)
  arms (GenArms.index-match r e tree t bs) =
    E.Split.cons (N.Split.index-match r e tree (chk t)) (arms bs)
  arms (GenArms.index-refine {Θ = Θ} {σ} r e ref t bs) =
    E.Split.cons (N.Split.solved {Θ = Θ} {σ = σ} r e (V.solve {rs = rs} ref) (chk t)) (arms bs)
  arms (GenArms.index-clash r plan bs) =
    E.Split.cons (N.Split.index-clash r (V.refute {rs = rs} plan)) (arms bs)
  arms (GenArms.selected r t bs)      = E.Split.cons (E.Split.selected r (chk t)) (arms bs)
  arms (GenArms.excluded r neq bs)    = E.Split.cons (E.Split.excluded r neq) (arms bs)

  -- Public top-level completeness for inferType and checkType
  @0 inference : GenSynth Γ u a → GenForm Γ a →
    GenCheck Γ (annotationLevel (typeSort a)) levelType →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i → Σ[ d ∈ (Γ ⊢ u ∶ a) ]
      runTCM (inferType Γ u) (MkTCEnv rs i) ≡ Right (a , d))
  inference d w l = D.infer (syn d) (chk w) (chk l)

  @0 checking : GenCheck Γ u a → GenForm Γ a →
    GenCheck Γ (annotationLevel (typeSort a)) levelType →
    EventuallyOk rs (λ _ → checkType Γ u a)
  checking d w l = D.check (chk d) (chk w) (chk l)

  -- Public checkRegular and inferRegular completeness
  @0 checkRegular-complete : GenCheck Γ u a → GenForm Γ a →
    GenCheck Γ (annotationLevel (typeSort a)) levelType →
    EventuallyOk rs (λ _ → checkRegular Γ u a)
  checkRegular-complete d w l =
    let n1 , h1 = chk d
        n2 , h2 = chk w
        n3 , h3 = chk l
        n = maxFuel n1 (maxFuel n2 n3)
    in n , λ i le →
      let le1 = fLe-trans (fLe-maxL n1 (maxFuel n2 n3)) le
          le23 = fLe-trans (fLe-maxR n1 (maxFuel n2 n3)) le
          le2 = fLe-trans (fLe-maxL n2 n3) le23
          le3 = fLe-trans (fLe-maxR n2 n3) le23
          d1 , e1 = h1 i i le1 le1
          d2 , e2 = h2 i i le2 le2
          _  , e3 = h3 i i le3 le3
      in (d1 , d2) , either-right (either-right e3 e2) (either-right e1 refl)

  @0 inferRegular-complete : GenSynth Γ u a → GenForm Γ a →
    GenCheck Γ (annotationLevel (typeSort a)) levelType →
    Σ[ n ∈ Fuel ] (∀ i → n ≤F i →
      Σ[ dw ∈ ((Γ ⊢ u ∶ a) × WfType Γ a) ]
        runTCM (inferRegular Γ u) (MkTCEnv rs i) ≡ Right (a , dw))
  inferRegular-complete d w l =
    let n1 , h1 = syn d
        n2 , h2 = chk w
        n3 , h3 = chk l
        n = maxFuel n1 (maxFuel n2 n3)
    in n , λ i le →
      let le1 = fLe-trans (fLe-maxL n1 (maxFuel n2 n3)) le
          le23 = fLe-trans (fLe-maxR n1 (maxFuel n2 n3)) le
          le2 = fLe-trans (fLe-maxL n2 n3) le23
          le3 = fLe-trans (fLe-maxR n2 n3) le23
          d1 , e1 = h1 i i le1 le1
          d2 , e2 = h2 i i le2 le2
          _  , e3 = h3 i i le3 le3
      in (d1 , d2) , either-right e1 (either-right (either-right e3 e2) refl)

-- =========================================================================
-- 3. Soundness of GenSynth, GenCheck, GenForm back to declarative typing
-- =========================================================================

@0 genSynth-sound : GenSynth Γ u a → Γ ⊢ u ∶ a
genSynth-sound p =
  let n , h = Solve.syn (sing sig) p
  in fst (h n n (fLe-refl n) (fLe-refl n))

@0 genCheck-sound : GenCheck Γ u a → Γ ⊢ u ∶ a
genCheck-sound p =
  let n , h = Solve.chk (sing sig) p
  in fst (h n n (fLe-refl n) (fLe-refl n))

@0 genForm-sound : GenForm Γ a → WfType Γ a
genForm-sound = genCheck-sound
