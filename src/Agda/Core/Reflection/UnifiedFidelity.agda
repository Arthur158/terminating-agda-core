{-# OPTIONS --erasure #-}

-- Unified reflection round-trip fidelity (R06 + R07), certified discovery API,
-- transformation preservation, and verified reconstruction boundary
-- (R08 Sections 6, 8, 9, 10).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.VisibilityFidelity using (splitData-append)
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.UniverseFidelity using (PrimsUnshadowed; noLevel; noLZero; noLSuc; noLMax; transform-preserves-datas; transform-preserves-recs; runPipeline-preserves-datas)
open import Agda.Core.Reflection.UniverseQuotation
open import Agda.Core.Reflection.DiscoverySoundness
open import Agda.Core.Reflection.Discover using (Program; dependencies; forward; backward; visibilities; whole)
open import Agda.Core.Reflection.Batch
open import Agda.Core.Reflection.BatchLaws using (fuse; runPipeline)
open import Agda.Core.Reflection.CheckedPipeline using (CheckedPipeline)

module Agda.Core.Reflection.UnifiedFidelity where

------------------------------------------------------------------------
-- 1. Certified discovery API (Section 8)
--
-- Explicitly separates structural metadata certification (`CertifiedProgram`)
-- from Core typing certification (`Accepted` / `Revision` / `Batch` /
-- `CheckedPipeline`): a structurally coherent program can still be ill-typed
-- in Core, and conversely a Core-accepted signature may carry uncertified
-- reflection metadata until `certifyProgram` succeeds.

record ProgramCoherent (p : Program) : Set where
  constructor programCoherent
  field
    pcEnvAligned : EnvAligned (forward p) (backward p)
    pcStrongVis  : StrongVisAligned (whole p) (backward p) (visibilities p)
    pcPrimsSafe  : PrimsUnshadowed (forward p)

open ProgramCoherent public

-- Pointwise equality between `sigParamCount (rawDatas (whole p))` and `programParamCount p`.
whole-paramCount-eq : ∀ p d → sigParamCount (rawDatas (whole p)) d ≡ programParamCount p d
whole-paramCount-eq p d with dependencies p
... | MkRawSignature _ ds _ with nthMaybe d ds
...   | Nothing = refl
...   | Just _  = refl

-- Extensionality of `VisAligned` in its parameter-count oracle.
visAligned-ext : ∀ {pc1 pc2 uEnv vEnv} →
  (∀ d → pc1 d ≡ pc2 d) →
  VisAligned pc1 uEnv vEnv →
  VisAligned pc2 uEnv vEnv
visAligned-ext eq (visAligned h1 h2 h3 h4 h5 h6 h7 h8) =
  visAligned h1 h2 h3 (λ d pvs ep → trans (h4 d pvs ep) (eq d)) h5 h6 h7 h8

-- Convenience projection to R06's `VisAligned`.
pcVisAligned : ∀ {p} → ProgramCoherent p → VisAligned (programParamCount p) (backward p) (visibilities p)
pcVisAligned {p} coh = visAligned-ext (whole-paramCount-eq p) (baseVisAligned (pcStrongVis coh))

record CertifiedProgram : Set where
  constructor mkCertifiedProgram
  field
    certProgram  : Program
    certCoherent : ProgramCoherent certProgram

open CertifiedProgram public

-- Executable structural certification function with descriptive failure reporting.
certifyProgram : Program → Either String CertifiedProgram
certifyProgram p with checkEnvAligned (forward p) (backward p) in eqE
... | False = Left "certifyProgram: forward/backward environment misalignment"
... | True with checkStrongVisAligned (whole p) (backward p) (visibilities p) in eqV
...   | False = Left "certifyProgram: visibility/signature arity misalignment"
...   | True with checkPrimsUnshadowed (forward p) in eqP
...     | False = Left "certifyProgram: universe primitive shadowed in QuoteEnv"
...     | True  =
          Right (mkCertifiedProgram p
            (programCoherent
              (checkEnvAligned-sound (forward p) (backward p) eqE)
              (checkStrongVisAligned-sound (whole p) (backward p) (visibilities p) eqV)
              (checkPrimsUnshadowed-sound (forward p) eqP)))

-- Construct a `CertifiedProgram` directly from independent source-level
-- `DiscoveryNamesValid` evidence + `StrongVisAligned` (no redundant env scan).
certifyFromValidNames :
  ∀ (p : Program) ns types cs recs constructors projs →
  forward p ≡ buildQuoteEnv ns types cs recs constructors projs →
  backward p ≡ buildUnquoteEnv ns types cs recs constructors projs →
  DiscoveryNamesValid ns types cs recs constructors projs →
  StrongVisAligned (whole p) (backward p) (visibilities p) →
  CertifiedProgram
certifyFromValidNames p ns types cs recs constructors projs eqF eqB valid sv =
  mkCertifiedProgram p
    (programCoherent
      (subst0 (λ q → EnvAligned q (backward p)) (sym eqF)
        (subst0 (λ u → EnvAligned (buildQuoteEnv ns types cs recs constructors projs) u) (sym eqB)
          (buildEnv-EnvAligned ns types cs recs constructors projs valid)))
      sv
      (subst0 (λ q → PrimsUnshadowed q) (sym eqF)
        (buildEnv-PrimsUnshadowed ns types cs recs constructors projs valid)))

------------------------------------------------------------------------
-- 2. Verified reconstruction boundary (Section 10)
--
-- Proves pointwise agreement between `unquoteForInstall` (native installation
-- reconstructor in `Visibility.agda`) and `Rebuild.unquoteWithVis (sigParamCount ...)`
-- across ALL `RawTerm` constructors — including ordinary, parameterized,
-- hidden-field, nested, indexed, and level-parameterized constructors —
-- whenever `StrongVisAligned sig uEnv vEnv` holds.

-- Under `StrongVisAligned sig uEnv vEnv`, `installParamCount vEnv` agrees
-- pointwise with `sigParamCount (rawDatas sig)` at EVERY `d : Nat` (both
-- in-range and out-of-range)!
private
  nthMaybe-sameLen-none : ∀ {A B : Set} (xs : List A) (ys : List B) →
    listLen xs ≡ listLen ys →
    ∀ d → nthMaybe d xs ≡ Nothing → nthMaybe d ys ≡ Nothing
  nthMaybe-sameLen-none [] [] _ _ _ = refl
  nthMaybe-sameLen-none (_ ∷ xs) (_ ∷ ys) eq (suc d) h =
    nthMaybe-sameLen-none xs ys (cong (λ { zero → zero ; (suc k) → k }) eq) d h

installParamCount-agrees :
  ∀ sig uEnv vEnv →
  StrongVisAligned sig uEnv vEnv →
  ∀ d → installParamCount vEnv d ≡ sigParamCount (rawDatas sig) d
installParamCount-agrees sig uEnv vEnv sv d with nthMaybe d (veDataPars vEnv) in eqP
... | Just ps = dataParCounts (baseVisAligned sv) d ps eqP
... | Nothing with nthMaybe-sameLen-none (veDataPars vEnv) (rawDatas sig)
                     (trans (dataParsLen (baseVisAligned sv)) (sym (sigDatasLen sv))) d eqP
...   | noneD rewrite noneD = refl

-- Pointwise extensionality of `Rebuild.unquoteWithVis` in its parameter-count oracle.
mutual
  unquoteArgsWithVis-pc-agree :
    ∀ {pc1 pc2} → (∀ d → pc1 d ≡ pc2 d) →
    ∀ uEnv vEnv ctx vs args →
    Rebuild.unquoteArgsWithVis pc1 uEnv vEnv ctx vs args
      ≡ Rebuild.unquoteArgsWithVis pc2 uEnv vEnv ctx vs args
  unquoteArgsWithVis-pc-agree _ _ _ _ [] [] = refl
  unquoteArgsWithVis-pc-agree _ _ _ _ (_ ∷ _) [] = refl
  unquoteArgsWithVis-pc-agree _ _ _ _ [] (_ ∷ _) = refl
  unquoteArgsWithVis-pc-agree eq uEnv vEnv ctx (v ∷ vs) (a ∷ as) =
    cong₂ (λ ra ras → _>>=_ {{iMonadEither}} ra (λ ra' →
                        _>>=_ {{iMonadEither}} ras (λ ras' → Right (visArg v ra' ∷ ras'))))
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom a)
          (unquoteArgsWithVis-pc-agree eq uEnv vEnv ctx vs as)

  unquoteFieldArgsWithVis-pc-agree :
    ∀ {pc1 pc2} → (∀ d → pc1 d ≡ pc2 d) →
    ∀ uEnv vEnv ctx fvs args →
    Rebuild.unquoteFieldArgsWithVis pc1 uEnv vEnv ctx fvs args
      ≡ Rebuild.unquoteFieldArgsWithVis pc2 uEnv vEnv ctx fvs args
  unquoteFieldArgsWithVis-pc-agree _ _ _ _ [] [] = refl
  unquoteFieldArgsWithVis-pc-agree _ _ _ _ (_ ∷ _) [] = refl
  unquoteFieldArgsWithVis-pc-agree _ _ _ _ [] (_ ∷ _) = refl
  unquoteFieldArgsWithVis-pc-agree eq uEnv vEnv ctx ((v , vt) ∷ fvs) (a ∷ as) =
    cong₂ (λ ra ras → _>>=_ {{iMonadEither}} ra (λ ra' →
                        _>>=_ {{iMonadEither}} ras (λ ras' → Right (visArg v ra' ∷ ras'))))
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vt a)
          (unquoteFieldArgsWithVis-pc-agree eq uEnv vEnv ctx fvs as)

  unquoteSpine-pc-agree :
    ∀ {pc1 pc2} → (∀ d → pc1 d ≡ pc2 d) →
    ∀ uEnv vEnv ctx t →
    Rebuild.unquoteSpine pc1 uEnv vEnv ctx t
      ≡ Rebuild.unquoteSpine pc2 uEnv vEnv ctx t
  unquoteSpine-pc-agree _ _ _ _ (RVar _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RDef _) = refl
  unquoteSpine-pc-agree eq uEnv vEnv ctx (RProj i t j)
    with (_>>=_ {{iMonadMaybe}} (nthMaybe i (ueProjs uEnv)) (nthMaybe j))
       | (_>>=_ {{iMonadMaybe}} (nthMaybe i (veRecCons vEnv)) (nthMaybe j))
  ... | Just f  | Just (_ , vt) =
        cong (fmap {{iFunctorEither}} (λ u → R.def f (visArg vis u ∷ []) , vt))
             (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom t)
  ... | Nothing | _       = refl
  ... | Just _  | Nothing = refl
  unquoteSpine-pc-agree {pc2 = pc2} eq uEnv vEnv ctx (RApp f a)
    rewrite unquoteSpine-pc-agree eq uEnv vEnv ctx f
    with Rebuild.unquoteSpine pc2 uEnv vEnv ctx f
  ... | Left _ = refl
  ... | Right (_ , vAtom) = refl
  ... | Right (rf , vPi v dom cod)
      rewrite unquoteWithVis-pc-agree eq uEnv vEnv ctx dom a = refl
  unquoteSpine-pc-agree _ _ _ _ (RData _ _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RRec _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RDataCon _ _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RRecCon _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RLam _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RCase _ _ _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RPi _ _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RSort _) = refl
  unquoteSpine-pc-agree _ _ _ _ RLevel = refl
  unquoteSpine-pc-agree _ _ _ _ RLZero = refl
  unquoteSpine-pc-agree _ _ _ _ (RLSuc _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RLMax _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RPrimTy _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RLit _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RLet _ _) = refl
  unquoteSpine-pc-agree _ _ _ _ (RAnn _ _) = refl

  unquoteWithVis-pc-agree :
    ∀ {pc1 pc2} → (∀ d → pc1 d ≡ pc2 d) →
    ∀ uEnv vEnv ctx vt t →
    Rebuild.unquoteWithVis pc1 uEnv vEnv ctx vt t
      ≡ Rebuild.unquoteWithVis pc2 uEnv vEnv ctx vt t
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RVar x) =
    cong (fmap {{iFunctorEither}} fst) (unquoteSpine-pc-agree eq uEnv vEnv ctx (RVar x))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RDef i) =
    cong (fmap {{iFunctorEither}} fst) (unquoteSpine-pc-agree eq uEnv vEnv ctx (RDef i))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RProj i t j) =
    cong (fmap {{iFunctorEither}} fst) (unquoteSpine-pc-agree eq uEnv vEnv ctx (RProj i t j))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RApp f a) =
    cong (fmap {{iFunctorEither}} fst) (unquoteSpine-pc-agree eq uEnv vEnv ctx (RApp f a))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RData d ps is)
    with nthMaybe d (ueDatas uEnv) | nthMaybe d (veDataPars vEnv) | nthMaybe d (veDataIxs vEnv)
  ... | Just nm | Just pvs | Just ivs =
        cong₂ (λ x y → _>>=_ {{iMonadEither}} x (λ rps →
                         _>>=_ {{iMonadEither}} y (λ ris → Right (R.def nm (rps ++ ris)))))
              (unquoteArgsWithVis-pc-agree eq uEnv vEnv ctx pvs ps)
              (unquoteArgsWithVis-pc-agree eq uEnv vEnv ctx ivs is)
  ... | Nothing | _       | _       = refl
  ... | Just _  | Nothing | _       = refl
  ... | Just _  | Just _  | Nothing = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RDataCon d c fs)
    with (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c))
       | (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c))
  ... | Just nm | Just fvs =
        cong₂ (λ k rfs → fmap {{iFunctorEither}} (λ fields → R.con nm (placeholders k ++ fields)) rfs)
              (eq d)
              (unquoteFieldArgsWithVis-pc-agree eq uEnv vEnv ctx fvs fs)
  ... | Nothing | _       = refl
  ... | Just _  | Nothing = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RRec r args)
    with nthMaybe r (ueRecs uEnv) | nthMaybe r (veRecPars vEnv)
  ... | Just nm | Just pvs =
        cong (fmap {{iFunctorEither}} (R.def nm))
             (unquoteArgsWithVis-pc-agree eq uEnv vEnv ctx pvs args)
  ... | Nothing | _       = refl
  ... | Just _  | Nothing = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RRecCon r fs)
    with nthMaybe r (ueRecCons uEnv) | nthMaybe r (veRecCons vEnv)
  ... | Just nm | Just fvs =
        cong (fmap {{iFunctorEither}} (R.con nm))
             (unquoteFieldArgsWithVis-pc-agree eq uEnv vEnv ctx fvs fs)
  ... | Nothing | _       = refl
  ... | Just _  | Nothing = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx vt (RAnn t@(RRecCon i args) (REl (RSTyp RLZero) (RRec j []))) =
    if-agree (i == j) (unquoteWithVis-pc-agree eq uEnv vEnv ctx vt t) refl
    where
      if-agree : ∀ {A : Set} (b : Bool) {x1 x2 y1 y2 : A} → x1 ≡ x2 → y1 ≡ y2 → (if b then x1 else y1) ≡ (if b then x2 else y2)
      if-agree True  ex _  = ex
      if-agree False _  ey = ey
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RRec _ (_ ∷ _)))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RVar _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RDef _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RData _ _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RDataCon _ _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RRecCon _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RLam _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RApp _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RProj _ _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RCase _ _ _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RPi _ _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RSort _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) RLevel)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) RLZero)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RLSuc _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RLMax _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RPrimTy _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RLit _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RLet _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLZero) (RAnn _ _))) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RVar _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RDef _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RData _ _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RRec _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RDataCon _ _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RRecCon _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RLam _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RApp _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RProj _ _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RCase _ _ _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RPi _ _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RSort _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp RLevel) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RLSuc _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RLMax _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RPrimTy _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RLit _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RLet _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSTyp (RAnn _ _)) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSProp _) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSSSet _) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSInf _) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSPropInf _) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRecCon _ _) (REl (RSSSetInf _) _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RVar _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RDef _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RData _ _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RRec _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RDataCon _ _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RLam _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RApp _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RProj _ _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RCase _ _ _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RPi _ _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RSort _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn RLevel _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn RLZero _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RLSuc _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RLMax _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RPrimTy _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RLit _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RLet _ _) _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RAnn (RAnn _ _) _) = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx (vPi v dom cod) (RLam b) =
    cong (fmap {{iFunctorEither}} (λ rb → R.lam (toRVis v) (R.abs (primStringFromList "x") rb)))
         (unquoteWithVis-pc-agree eq uEnv vEnv (dom ∷ ctx) cod b)
  unquoteWithVis-pc-agree _ _ _ _ vAtom (RLam _) = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx (vPi v domVt codVt) (RPi q (REl _ a) (REl _ b)) =
    cong₂ (λ ra rb → _>>=_ {{iMonadEither}} ra (λ rDom →
                       _>>=_ {{iMonadEither}} rb (λ rCod →
                         Right (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                                     (R.abs (primStringFromList "_") rCod)))))
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom a)
          (unquoteWithVis-pc-agree eq uEnv vEnv (domVt ∷ ctx) codVt b)
  unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RPi q (REl _ a) (REl _ b)) =
    cong₂ (λ ra rb → _>>=_ {{iMonadEither}} ra (λ rDom →
                       _>>=_ {{iMonadEither}} rb (λ rCod →
                         Right (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
                                     (R.abs (primStringFromList "_") rCod)))))
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom a)
          (unquoteWithVis-pc-agree eq uEnv vEnv (vAtom ∷ ctx) vAtom b)
  unquoteWithVis-pc-agree _ _ _ _ _ RLevel = refl
  unquoteWithVis-pc-agree _ _ _ _ _ RLZero = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RLSuc l) =
    cong (fmap {{iFunctorEither}} (λ rl → R.def (quote lsuc) (visArg vis rl ∷ [])))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom l)
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RLMax a b) =
    cong₂ (λ ra rb → _<*>_ {{iApplicativeEither}}
                       (fmap {{iFunctorEither}} (λ ra' rb' → R.def (quote _⊔_) (visArg vis ra' ∷ visArg vis rb' ∷ [])) ra)
                       rb)
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom a)
          (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom b)
  unquoteWithVis-pc-agree _ _ _ _ _ (RSort (RSTyp RLZero)) = refl
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RVar i))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RVar i))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RDef i))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RDef i))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RData d ps is))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RData d ps is))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RRec r args))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RRec r args))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RDataCon d c fs))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RDataCon d c fs))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RRecCon r fs))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RRecCon r fs))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RLam b))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RLam b))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RApp f a))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RApp f a))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RProj r p j))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RProj r p j))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RCase d s m bs))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RCase d s m bs))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RPi q a b))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RPi q a b))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RSort s))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RSort s))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp RLevel)) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom RLevel)
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RLSuc l))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RLSuc l))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RLMax a b))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RLMax a b))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RPrimTy p))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RPrimTy p))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RLit l))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RLit l))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RLet b e))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RLet b e))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSTyp (RAnn e t))) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.set rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom (RAnn e t))
  unquoteWithVis-pc-agree eq uEnv vEnv ctx _ (RSort (RSProp l)) =
    cong (fmap {{iFunctorEither}} (λ rl → R.agda-sort (R.prop rl)))
         (unquoteWithVis-pc-agree eq uEnv vEnv ctx vAtom l)
  unquoteWithVis-pc-agree _ _ _ _ _ (RSort (RSSSet _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RSort (RSInf _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RSort (RSPropInf _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RSort (RSSSetInf _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RLit (LChar _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RLit (LString _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RLit (LWord64 _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RLit (LFloat _)) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RCase _ _ _ _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RPrimTy _) = refl
  unquoteWithVis-pc-agree _ _ _ _ _ (RLet _ _) = refl

-- Main Section 10 theorem: under `StrongVisAligned sig uEnv vEnv`,
-- `unquoteForInstall` agrees identically with `Rebuild.unquoteWithVis (sigParamCount (rawDatas sig))`
-- on EVERY `RawTerm`!
unquoteForInstall-agrees-with-Rebuild :
  ∀ sig uEnv vEnv →
  StrongVisAligned sig uEnv vEnv →
  ∀ ctx vt t →
  unquoteForInstall uEnv vEnv ctx vt t
    ≡ Rebuild.unquoteWithVis (sigParamCount (rawDatas sig)) uEnv vEnv ctx vt t
unquoteForInstall-agrees-with-Rebuild sig uEnv vEnv sv =
  unquoteWithVis-pc-agree (installParamCount-agrees sig uEnv vEnv sv) uEnv vEnv

-- Certified specialization for any `CertifiedProgram`.
certified-unquoteForInstall-agrees :
  ∀ (cp : CertifiedProgram) ctx vt t →
  unquoteForInstall (backward (certProgram cp)) (visibilities (certProgram cp)) ctx vt t
    ≡ Rebuild.unquoteWithVis (programParamCount (certProgram cp))
        (backward (certProgram cp)) (visibilities (certProgram cp)) ctx vt t
certified-unquoteForInstall-agrees cp ctx vt t =
  trans (unquoteForInstall-agrees-with-Rebuild
           (whole (certProgram cp))
           (backward (certProgram cp))
           (visibilities (certProgram cp))
           (pcStrongVis (certCoherent cp))
           ctx vt t)
        (unquoteWithVis-pc-agree
           (whole-paramCount-eq (certProgram cp))
           (backward (certProgram cp))
           (visibilities (certProgram cp))
           ctx vt t)

------------------------------------------------------------------------
-- 3. Unified R06 + R07 round-trip fidelity (Section 6)
--
-- Unifies dependent datatype applications (`RData`, `RDataCon`, `RRec`,
-- `RRecCon`), universe expressions (`RLevel`, `RLZero`, `RLSuc`, `RLMax`,
-- `RSort`), variables, definitions, spines, lambdas, literals, AND
-- sort-preserving dependent products (`RPi`) under `quoteTermInScope`.

-- Well-scoped level expressions that round-trip through both `unquoteWithVis`
-- and `quoteRawLevel` (used for `RSort` inside `RPi` domain/codomain types).
data UnifiedLevel (scope : RawScope) (ctx : List VisType) : RawTerm → Set where
  ulVar  : ∀ {i vt} → nthMaybe i ctx ≡ Just vt →
           lookupRawScope scope i ≡ Just rbLevel → UnifiedLevel scope ctx (RVar i)
  ulZero : UnifiedLevel scope ctx RLZero
  ulSuc  : ∀ {l} → UnifiedLevel scope ctx l → UnifiedLevel scope ctx (RLSuc l)
  ulMax  : ∀ {a b} → UnifiedLevel scope ctx a → UnifiedLevel scope ctx b → UnifiedLevel scope ctx (RLMax a b)

-- Mutual supported fragment for unified round-trip fidelity.
mutual
  data UnifiedSpine
      (uqc : UQuoteContext) (uEnv : UnquoteEnv) (vEnv : VisEnv)
      (scope : RawScope) (ctx : List VisType) : VisType → RawTerm → Set where
    uspVar : ∀ {x vt} →
             nthMaybe x ctx ≡ Just vt →
             UnifiedSpine uqc uEnv vEnv scope ctx vt (RVar x)
    uspDef : ∀ {i nm vt} →
             nthMaybe i (ueDefs uEnv) ≡ Just nm →
             nthMaybe i (veDefs vEnv) ≡ Just vt →
             UnifiedSpine uqc uEnv vEnv scope ctx vt (RDef i)
    uspApp : ∀ {v dom cod f a} →
             UnifiedSpine uqc uEnv vEnv scope ctx (vPi v dom cod) f →
             UnifiedTerm uqc uEnv vEnv scope ctx dom a →
             UnifiedSpine uqc uEnv vEnv scope ctx cod (RApp f a)

  data UnifiedTerm
      (uqc : UQuoteContext) (uEnv : UnquoteEnv) (vEnv : VisEnv)
      (scope : RawScope) (ctx : List VisType) : VisType → RawTerm → Set where
    utVar : ∀ {vt x vt'} →
            nthMaybe x ctx ≡ Just vt' →
            UnifiedTerm uqc uEnv vEnv scope ctx vt (RVar x)
    utDef : ∀ {vt i nm vt'} →
            nthMaybe i (ueDefs uEnv) ≡ Just nm →
            nthMaybe i (veDefs vEnv) ≡ Just vt' →
            UnifiedTerm uqc uEnv vEnv scope ctx vt (RDef i)
    utApp : ∀ {vt cod f a} →
            UnifiedSpine uqc uEnv vEnv scope ctx cod (RApp f a) →
            UnifiedTerm uqc uEnv vEnv scope ctx vt (RApp f a)
    utLam : ∀ {v dom cod b} →
            UnifiedTerm uqc uEnv vEnv (rbOther ∷ scope) (dom ∷ ctx) cod b →
            UnifiedTerm uqc uEnv vEnv scope ctx (vPi v dom cod) (RLam b)
    utData : ∀ {vt d nm pvs ivs ps is} →
             nthMaybe d (ueDatas uEnv) ≡ Just nm →
             nthMaybe d (veDataPars vEnv) ≡ Just pvs →
             nthMaybe d (veDataIxs vEnv) ≡ Just ivs →
             listLen ps ≡ listLen pvs →
             UnifiedVisList uqc uEnv vEnv scope ctx pvs ps →
             UnifiedVisList uqc uEnv vEnv scope ctx ivs is →
             UnifiedTerm uqc uEnv vEnv scope ctx vt (RData d ps is)
    utDataCon : ∀ {vt d c nm fvs fs} →
                (_>>=_ {{iMonadMaybe}} (nthMaybe d (ueCons uEnv)) (nthMaybe c)) ≡ Just nm →
                (_>>=_ {{iMonadMaybe}} (nthMaybe d (veCons vEnv)) (nthMaybe c)) ≡ Just fvs →
                UnifiedFieldList uqc uEnv vEnv scope ctx fvs fs →
                UnifiedTerm uqc uEnv vEnv scope ctx vt (RDataCon d c fs)
    utRec : ∀ {vt r nm pvs args} →
            nthMaybe r (ueRecs uEnv) ≡ Just nm →
            nthMaybe r (veRecPars vEnv) ≡ Just pvs →
            UnifiedVisList uqc uEnv vEnv scope ctx pvs args →
            UnifiedTerm uqc uEnv vEnv scope ctx vt (RRec r args)
    utRecCon : ∀ {vt r nm fvs fs} →
               nthMaybe r (ueRecCons uEnv) ≡ Just nm →
               nthMaybe r (veRecCons vEnv) ≡ Just fvs →
               UnifiedFieldList uqc uEnv vEnv scope ctx fvs fs →
               UnifiedTerm uqc uEnv vEnv scope ctx vt (RRecCon r fs)
    utPi : ∀ {v domVt codVt q dom cod} →
           UnifiedType uqc uEnv vEnv scope ctx vAtom dom →
           UnifiedType uqc uEnv vEnv (binderForRawType dom ∷ scope) (domVt ∷ ctx) codVt cod →
           UnifiedTerm uqc uEnv vEnv scope ctx (vPi v domVt codVt) (RPi q dom cod)
    utPiAtom : ∀ {q dom cod} →
               UnifiedType uqc uEnv vEnv scope ctx vAtom dom →
               UnifiedType uqc uEnv vEnv (binderForRawType dom ∷ scope) (vAtom ∷ ctx) vAtom cod →
               UnifiedTerm uqc uEnv vEnv scope ctx vAtom (RPi q dom cod)
    utLevel : ∀ {vt} → UnifiedTerm uqc uEnv vEnv scope ctx vt RLevel
    utZero  : ∀ {vt} → UnifiedTerm uqc uEnv vEnv scope ctx vt RLZero
    utSuc   : ∀ {vt l} → UnifiedTerm uqc uEnv vEnv scope ctx vAtom l →
              UnifiedTerm uqc uEnv vEnv scope ctx vt (RLSuc l)
    utMax   : ∀ {vt a b} → UnifiedTerm uqc uEnv vEnv scope ctx vAtom a →
              UnifiedTerm uqc uEnv vEnv scope ctx vAtom b →
              UnifiedTerm uqc uEnv vEnv scope ctx vt (RLMax a b)
    utSortTypZero : ∀ {vt} → UnifiedTerm uqc uEnv vEnv scope ctx vt (RSort (RSTyp RLZero))
    utSortTyp : ∀ {vt l} → (l ≡ RLZero → ⊥) →
                UnifiedTerm uqc uEnv vEnv scope ctx vAtom l →
                UnifiedTerm uqc uEnv vEnv scope ctx vt (RSort (RSTyp l))
    utSortProp : ∀ {vt l} → UnifiedTerm uqc uEnv vEnv scope ctx vAtom l →
                 UnifiedTerm uqc uEnv vEnv scope ctx vt (RSort (RSProp l))
    utSortInf : ∀ {vt} (k : Nat) → UnifiedTerm uqc uEnv vEnv scope ctx vt (RSort (RSInf k))
    utChar : ∀ {vt} (c : Char) → UnifiedTerm uqc uEnv vEnv scope ctx vt (RLit (LChar c))

  data UnifiedType
      (uqc : UQuoteContext) (uEnv : UnquoteEnv) (vEnv : VisEnv)
      (scope : RawScope) (ctx : List VisType) : VisType → RawType → Set where
    utyLevel : ∀ {vt} → UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSTyp RLZero) RLevel)
    utySortTypZero : ∀ {vt} →
                     UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSTyp (RLSuc RLZero)) (RSort (RSTyp RLZero)))
    utySortTyp : ∀ {vt l} → (l ≡ RLZero → ⊥) →
                 UnifiedLevel scope ctx l →
                 UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSTyp (RLSuc l)) (RSort (RSTyp l)))
    utySortProp : ∀ {vt l} →
                  UnifiedLevel scope ctx l →
                  UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSTyp (RLSuc l)) (RSort (RSProp l)))
    utySortInf : ∀ {vt} (k : Nat) →
                 UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSInf (suc k)) (RSort (RSInf k)))
    utyVar : ∀ {vt vt' i s} →
             nthMaybe i ctx ≡ Just vt' →
             lookupRawScope scope i ≡ Just (rbType s) →
             UnifiedType uqc uEnv vEnv scope ctx vt (REl s (RVar i))
    utyData : ∀ {vt d nm pvs ivs ps is dSort instS} →
              nthMaybe d (ueDatas uEnv) ≡ Just nm →
              R.primQNameEquality nm (quote Level) ≡ False →
              nthMaybe d (veDataPars vEnv) ≡ Just pvs →
              nthMaybe d (veDataIxs vEnv) ≡ Just ivs →
              listLen ps ≡ listLen pvs →
              nthMaybe d (uqcDataSorts uqc) ≡ Just dSort →
              instantiateDataSort scope ps dSort ≡ Right instS →
              UnifiedVisList uqc uEnv vEnv scope ctx pvs ps →
              UnifiedVisList uqc uEnv vEnv scope ctx ivs is →
              UnifiedType uqc uEnv vEnv scope ctx vt (REl instS (RData d ps is))
    utyRec : ∀ {vt r nm pvs args} →
             nthMaybe r (ueRecs uEnv) ≡ Just nm →
             R.primQNameEquality nm (quote Level) ≡ False →
             nthMaybe r (veRecPars vEnv) ≡ Just pvs →
             UnifiedVisList uqc uEnv vEnv scope ctx pvs args →
             UnifiedType uqc uEnv vEnv scope ctx vt (REl (RSTyp RLZero) (RRec r args))
    utyPi : ∀ {v domVt codVt q dom cod} →
            UnifiedType uqc uEnv vEnv scope ctx vAtom dom →
            UnifiedType uqc uEnv vEnv (binderForRawType dom ∷ scope) (domVt ∷ ctx) codVt cod →
            UnifiedType uqc uEnv vEnv scope ctx (vPi v domVt codVt)
              (REl (rawPiSort (rawTypeSort dom) (rawTypeSort cod)) (RPi q dom cod))
    utyPiAtom : ∀ {q dom cod} →
                UnifiedType uqc uEnv vEnv scope ctx vAtom dom →
                UnifiedType uqc uEnv vEnv (binderForRawType dom ∷ scope) (vAtom ∷ ctx) vAtom cod →
                UnifiedType uqc uEnv vEnv scope ctx vAtom
                  (REl (rawPiSort (rawTypeSort dom) (rawTypeSort cod)) (RPi q dom cod))

  data UnifiedVisList
      (uqc : UQuoteContext) (uEnv : UnquoteEnv) (vEnv : VisEnv)
      (scope : RawScope) (ctx : List VisType) : List Vis → List RawTerm → Set where
    uvlNil  : UnifiedVisList uqc uEnv vEnv scope ctx [] []
    uvlCons : ∀ {v vs a as} →
              UnifiedTerm uqc uEnv vEnv scope ctx vAtom a →
              UnifiedVisList uqc uEnv vEnv scope ctx vs as →
              UnifiedVisList uqc uEnv vEnv scope ctx (v ∷ vs) (a ∷ as)

  data UnifiedFieldList
      (uqc : UQuoteContext) (uEnv : UnquoteEnv) (vEnv : VisEnv)
      (scope : RawScope) (ctx : List VisType) : List (Vis × VisType) → List RawTerm → Set where
    uflNil  : UnifiedFieldList uqc uEnv vEnv scope ctx [] []
    uflCons : ∀ {v vt fvs a as} →
              UnifiedTerm uqc uEnv vEnv scope ctx vt a →
              UnifiedFieldList uqc uEnv vEnv scope ctx fvs as →
              UnifiedFieldList uqc uEnv vEnv scope ctx ((v , vt) ∷ fvs) (a ∷ as)

private
  foldApps-snoc : ∀ f xs a → foldApps f (xs ++ (a ∷ [])) ≡ RApp (foldApps f xs) a
  foldApps-snoc _ []       _ = refl
  foldApps-snoc f (x ∷ xs) a = foldApps-snoc (RApp f x) xs a

  quoteFieldsInScope-placeholders :
    ∀ uqc scope k rargs →
    quoteFieldsInScope uqc scope k (placeholders k ++ rargs)
      ≡ quoteArgsInScope uqc scope rargs
  quoteFieldsInScope-placeholders _ _ zero _ = refl
  quoteFieldsInScope-placeholders uqc scope (suc k) rargs =
    quoteFieldsInScope-placeholders uqc scope k rargs

  quoteArgsInScope-app :
    ∀ uqc scope xs ys rxs rys →
    quoteArgsInScope uqc scope xs ≡ Right rxs →
    quoteArgsInScope uqc scope ys ≡ Right rys →
    quoteArgsInScope uqc scope (xs ++ ys) ≡ Right (rxs ++ rys)
  quoteArgsInScope-app _ _ [] _ _ _ refl eqY = eqY
  quoteArgsInScope-app uqc scope (R.arg (R.arg-info R.visible (R.modality R.relevant _)) a ∷ xs) ys rxs rys eqX eqY
    with quoteTermInScope uqc scope a | eqX
  ... | Right ra | eqX' with quoteArgsInScope uqc scope xs in eqXs | eqX'
  ...   | Right rxs' | refl
        rewrite quoteArgsInScope-app uqc scope xs ys rxs' rys eqXs eqY = refl
  quoteArgsInScope-app uqc scope (R.arg (R.arg-info R.hidden (R.modality R.relevant _)) a ∷ xs) ys rxs rys eqX eqY
    with quoteTermInScope uqc scope a | eqX
  ... | Right ra | eqX' with quoteArgsInScope uqc scope xs in eqXs | eqX'
  ...   | Right rxs' | refl
        rewrite quoteArgsInScope-app uqc scope xs ys rxs' rys eqXs eqY = refl

  quoteRawLevel-var : ∀ scope i → lookupRawScope scope i ≡ Just rbLevel →
    quoteRawLevel scope (R.var i []) ≡ Right (RVar i)
  quoteRawLevel-var _ _ eq rewrite eq = refl

  quoteRawLevel-suc : ∀ scope rl l → quoteRawLevel scope rl ≡ Right l →
    quoteRawLevel scope (R.def (quote lsuc) (visArg vis rl ∷ [])) ≡ Right (RLSuc l)
  quoteRawLevel-suc _ _ _ eq rewrite eq = refl

  quoteRawLevel-max : ∀ scope ra rb a b → quoteRawLevel scope ra ≡ Right a → quoteRawLevel scope rb ≡ Right b →
    quoteRawLevel scope (R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ [])) ≡ Right (RLMax a b)
  quoteRawLevel-max _ _ _ _ _ eqA eqB rewrite eqA | eqB = refl

  unifiedLevel-roundtrip :
    ∀ pc uEnv vEnv scope ctx l →
    UnifiedLevel scope ctx l →
    Σ[ r ∈ R.Term ]
      (Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom l ≡ Right r
       × quoteRawLevel scope r ≡ Right l)
  unifiedLevel-roundtrip _ _ _ scope ctx (RVar i) (ulVar eqCtx eqSc)
    rewrite eqCtx = R.var i [] , (refl , quoteRawLevel-var scope i eqSc)
  unifiedLevel-roundtrip _ _ _ _ _ RLZero ulZero =
    R.def (quote lzero) [] , (refl , refl)
  unifiedLevel-roundtrip pc uEnv vEnv scope ctx (RLSuc l) (ulSuc hl)
    with unifiedLevel-roundtrip pc uEnv vEnv scope ctx l hl
  ... | (rl , eqU , eqQ) rewrite eqU =
        R.def (quote lsuc) (visArg vis rl ∷ []) , (refl , quoteRawLevel-suc scope rl l eqQ)
  unifiedLevel-roundtrip pc uEnv vEnv scope ctx (RLMax a b) (ulMax ha hb)
    with unifiedLevel-roundtrip pc uEnv vEnv scope ctx a ha
       | unifiedLevel-roundtrip pc uEnv vEnv scope ctx b hb
  ... | (ra , eqUa , eqQa) | (rb , eqUb , eqQb)
      rewrite eqUa | eqUb =
        R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ []) ,
        (refl , quoteRawLevel-max scope ra rb a b eqQa eqQb)

  unquoteSortTyp-nonZero :
    ∀ pc uEnv vEnv ctx vt l {rl} →
    (l ≡ RLZero → ⊥) →
    Rebuild.unquoteWithVis pc uEnv vEnv ctx vAtom l ≡ Right rl →
    Rebuild.unquoteWithVis pc uEnv vEnv ctx vt (RSort (RSTyp l)) ≡ Right (R.agda-sort (R.set rl))
  unquoteSortTyp-nonZero _ _ _ _ _ RLZero neq _ = case neq refl of λ ()
  unquoteSortTyp-nonZero _ _ _ _ _ (RVar _)        _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RDef _)        _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RData _ _ _)   _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RRec _ _)      _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RDataCon _ _ _) _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RRecCon _ _)   _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RLam _)        _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RApp _ _)      _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RProj _ _ _)   _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RCase _ _ _ _) _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RPi _ _ _)     _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RSort _)       _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ RLevel          _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RLSuc _)       _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RLMax _ _)     _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RPrimTy _)     _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RLit _)        _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RLet _ _)      _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq
  unquoteSortTyp-nonZero _ _ _ _ _ (RAnn _ _)      _ eq = cong (fmap {{iFunctorEither}} (λ rl' → R.agda-sort (R.set rl'))) eq

  checkArgInfo-vis : ∀ v q →
    checkArgInfo (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) ≡ Right (v , q)
  checkArgInfo-vis vis Q0     = refl
  checkArgInfo-vis vis QOmega = refl
  checkArgInfo-vis hid Q0     = refl
  checkArgInfo-vis hid QOmega = refl

  -- Neutral head witness for `unifiedSpine-roundtrip`.
  data NeutralHead (uqc : UQuoteContext) (scope : RawScope) : R.Term → RawTerm → Set where
    nhVar : ∀ x rargs args →
            quoteArgsInScope uqc scope rargs ≡ Right args →
            NeutralHead uqc scope (R.var x rargs) (foldApps (RVar x) args)
    nhDef : ∀ nm i rargs args →
            lookupQName nm (qeDefs (uqcEnv uqc)) ≡ Just i →
            quoteArgsInScope uqc scope rargs ≡ Right args →
            NeutralHead uqc scope (R.def nm rargs) (foldApps (RDef i) args)

  neutralHead-quotes : ∀ {uqc scope r t} → NeutralHead uqc scope r t → quoteTermInScope uqc scope r ≡ Right t
  neutralHead-quotes (nhVar _ _ _ eqA) rewrite eqA = refl
  neutralHead-quotes (nhDef _ _ _ _ eqD eqA) rewrite eqD | eqA = refl

  unREl : RawType → RawTerm
  unREl (REl _ t) = t

-- Main Section 6 unified round-trip fidelity theorem:
-- combines R06's arbitrary dependent datatypes/records/constructors/spines
-- with R07's universe levels/sorts AND R08's sort-preserving `RPi`!
mutual
  unifiedSpine-roundtrip :
    ∀ uqc uEnv vEnv scope ctx vt t →
    EnvAligned (uqcEnv uqc) uEnv →
    VisAligned (uqcParCount uqc) uEnv vEnv →
    PrimsUnshadowed (uqcEnv uqc) →
    UnifiedSpine uqc uEnv vEnv scope ctx vt t →
    Σ[ r ∈ R.Term ]
      (Rebuild.unquoteSpine (uqcParCount uqc) uEnv vEnv ctx t ≡ Right (r , vt)
       × NeutralHead uqc scope r t)
  unifiedSpine-roundtrip _ _ _ _ _ _ (RVar x) _ _ _ (uspVar eqCtx)
    rewrite eqCtx = R.var x [] , (refl , nhVar x [] [] refl)
  unifiedSpine-roundtrip uqc _ _ _ _ _ (RDef i) ea _ _ (uspDef {nm = nm} eqU eqV)
    rewrite eqU | eqV = R.def nm [] , (refl , nhDef nm i [] [] (defAligned ea i nm eqU) refl)
  unifiedSpine-roundtrip uqc uEnv vEnv scope ctx _ (RApp f a) ea va prs (uspApp {v = vis} {dom = dom} {cod = cod} hf ha)
    with unifiedSpine-roundtrip uqc uEnv vEnv scope ctx (vPi vis dom cod) f ea va prs hf
       | unified-roundtrip uqc uEnv vEnv scope ctx dom a ea va prs ha
  ... | (R.var x rargs , eqSf , nhVar _ _ args eqQa) | (ra , eqUa , eqQa')
      rewrite eqSf | eqUa =
          let eqApp = quoteArgsInScope-app uqc scope rargs (visArg vis ra ∷ []) args (a ∷ []) eqQa (cong (λ m → _>>=_ {{iMonadEither}} m (λ z → Right (z ∷ []))) eqQa')
          in R.var x (rargs ++ (visArg vis ra ∷ []))
           , (refl , subst0 (λ t → NeutralHead uqc scope (R.var x (rargs ++ (visArg vis ra ∷ []))) t) (foldApps-snoc (RVar x) args a) (nhVar x (rargs ++ (visArg vis ra ∷ [])) (args ++ (a ∷ [])) eqApp))
  ... | (R.def nm rargs , eqSf , nhDef _ i _ args eqDef eqQa) | (ra , eqUa , eqQa')
      rewrite eqSf | eqUa =
          let eqApp = quoteArgsInScope-app uqc scope rargs (visArg vis ra ∷ []) args (a ∷ []) eqQa (cong (λ m → _>>=_ {{iMonadEither}} m (λ z → Right (z ∷ []))) eqQa')
          in R.def nm (rargs ++ (visArg vis ra ∷ []))
           , (refl , subst0 (λ t → NeutralHead uqc scope (R.def nm (rargs ++ (visArg vis ra ∷ []))) t) (foldApps-snoc (RDef i) args a) (nhDef nm i (rargs ++ (visArg vis ra ∷ [])) (args ++ (a ∷ [])) eqDef eqApp))
  unifiedSpine-roundtrip uqc uEnv vEnv scope ctx _ (RApp f a) ea va prs (uspApp {v = hid} {dom = dom} {cod = cod} hf ha)
    with unifiedSpine-roundtrip uqc uEnv vEnv scope ctx (vPi hid dom cod) f ea va prs hf
       | unified-roundtrip uqc uEnv vEnv scope ctx dom a ea va prs ha
  ... | (R.var x rargs , eqSf , nhVar _ _ args eqQa) | (ra , eqUa , eqQa')
      rewrite eqSf | eqUa =
          let eqApp = quoteArgsInScope-app uqc scope rargs (visArg hid ra ∷ []) args (a ∷ []) eqQa (cong (λ m → _>>=_ {{iMonadEither}} m (λ z → Right (z ∷ []))) eqQa')
          in R.var x (rargs ++ (visArg hid ra ∷ []))
           , (refl , subst0 (λ t → NeutralHead uqc scope (R.var x (rargs ++ (visArg hid ra ∷ []))) t) (foldApps-snoc (RVar x) args a) (nhVar x (rargs ++ (visArg hid ra ∷ [])) (args ++ (a ∷ [])) eqApp))
  ... | (R.def nm rargs , eqSf , nhDef _ i _ args eqDef eqQa) | (ra , eqUa , eqQa')
      rewrite eqSf | eqUa =
          let eqApp = quoteArgsInScope-app uqc scope rargs (visArg hid ra ∷ []) args (a ∷ []) eqQa (cong (λ m → _>>=_ {{iMonadEither}} m (λ z → Right (z ∷ []))) eqQa')
          in R.def nm (rargs ++ (visArg hid ra ∷ []))
           , (refl , subst0 (λ t → NeutralHead uqc scope (R.def nm (rargs ++ (visArg hid ra ∷ []))) t) (foldApps-snoc (RDef i) args a) (nhDef nm i (rargs ++ (visArg hid ra ∷ [])) (args ++ (a ∷ [])) eqDef eqApp))

  qTerm-def : ∀ uqc scope nm i → lookupQName nm (qeDefs (uqcEnv uqc)) ≡ Just i →
    quoteTermInScope uqc scope (R.def nm []) ≡ Right (RDef i)
  qTerm-def _ _ _ _ eq rewrite eq = refl

  qTerm-lam : ∀ uqc scope v rb b →
    quoteTermInScope uqc (rbOther ∷ scope) rb ≡ Right b →
    quoteTermInScope uqc scope (R.lam (toRVis v) (R.abs (primStringFromList "x") rb)) ≡ Right (RLam b)
  qTerm-lam _ _ vis _ _ eq rewrite eq = refl
  qTerm-lam _ _ hid _ _ eq rewrite eq = refl

  qTerm-data : ∀ uqc scope nm d rps ris ps is →
    lookupQName nm (qeDefs (uqcEnv uqc)) ≡ Nothing →
    lookupQName nm (qeDatas (uqcEnv uqc)) ≡ Just d →
    quoteArgsInScope uqc scope rps ≡ Right ps →
    quoteArgsInScope uqc scope ris ≡ Right is →
    uqcParCount uqc d ≡ listLen ps →
    quoteTermInScope uqc scope (R.def nm (rps ++ ris)) ≡ Right (RData d ps is)
  qTerm-data uqc scope nm d rps ris ps is e1 e2 qp qi lenEq
    rewrite e1 | e2 | quoteArgsInScope-app uqc scope rps ris ps is qp qi
          | lenEq | splitData-append d ps is = refl

  qTerm-dataCon : ∀ uqc scope nm d c rfs fs →
    lookupQName nm (qeCons (uqcEnv uqc)) ≡ Just (d , c) →
    quoteArgsInScope uqc scope rfs ≡ Right fs →
    quoteTermInScope uqc scope (R.con nm (placeholders (uqcParCount uqc d) ++ rfs)) ≡ Right (RDataCon d c fs)
  qTerm-dataCon uqc scope _ d _ rfs _ eqC eqF
    rewrite eqC | quoteFieldsInScope-placeholders uqc scope (uqcParCount uqc d) rfs | eqF = refl

  qTerm-rec : ∀ uqc scope nm r rargs args →
    lookupQName nm (qeDefs (uqcEnv uqc)) ≡ Nothing →
    lookupQName nm (qeDatas (uqcEnv uqc)) ≡ Nothing →
    lookupQName nm (qeRecs (uqcEnv uqc)) ≡ Just r →
    quoteArgsInScope uqc scope rargs ≡ Right args →
    quoteTermInScope uqc scope (R.def nm rargs) ≡ Right (RRec r args)
  qTerm-rec _ _ _ _ _ _ e1 e2 e3 eqA rewrite e1 | e2 | e3 | eqA = refl

  qTerm-recCon : ∀ uqc scope nm r rfs fs →
    lookupQName nm (qeCons (uqcEnv uqc)) ≡ Nothing →
    lookupQName nm (qeRecCons (uqcEnv uqc)) ≡ Just r →
    quoteArgsInScope uqc scope rfs ≡ Right fs →
    quoteTermInScope uqc scope (R.con nm rfs) ≡ Right (RRecCon r fs)
  qTerm-recCon _ _ _ _ _ _ e1 e2 eqF rewrite e1 | e2 | eqF = refl

  qTerm-pi : ∀ uqc scope v q rDom rCod dom cod →
    quoteTypeInScope uqc scope rDom ≡ Right dom →
    quoteTypeInScope uqc (binderForRawType dom ∷ scope) rCod ≡ Right cod →
    quoteTermInScope uqc scope
      (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
            (R.abs (primStringFromList "_") rCod))
      ≡ Right (RPi q dom cod)
  qTerm-pi _ _ v q _ _ _ _ eqD eqC rewrite checkArgInfo-vis v q | eqD | eqC = refl

  qTerm-level : ∀ uqc scope → PrimsUnshadowed (uqcEnv uqc) →
    quoteTermInScope uqc scope (R.def (quote Level) []) ≡ Right RLevel
  qTerm-level _ _ prs with noLevel prs
  ... | (e1 , e2 , e3 , e4) rewrite e1 | e2 | e3 | e4 = refl

  qTerm-zero : ∀ uqc scope → PrimsUnshadowed (uqcEnv uqc) →
    quoteTermInScope uqc scope (R.def (quote lzero) []) ≡ Right RLZero
  qTerm-zero _ _ prs with noLZero prs
  ... | (e1 , e2 , e3 , e4) rewrite e1 | e2 | e3 | e4 = refl

  qTerm-suc : ∀ uqc scope rl l → PrimsUnshadowed (uqcEnv uqc) →
    quoteTermInScope uqc scope rl ≡ Right l →
    quoteTermInScope uqc scope (R.def (quote lsuc) (visArg vis rl ∷ [])) ≡ Right (RLSuc l)
  qTerm-suc _ _ _ _ prs eq with noLSuc prs
  ... | (e1 , e2 , e3 , e4) rewrite e1 | e2 | e3 | e4 | eq = refl

  qTerm-max : ∀ uqc scope ra rb a b → PrimsUnshadowed (uqcEnv uqc) →
    quoteTermInScope uqc scope ra ≡ Right a →
    quoteTermInScope uqc scope rb ≡ Right b →
    quoteTermInScope uqc scope (R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ [])) ≡ Right (RLMax a b)
  qTerm-max _ _ _ _ _ _ prs eqA eqB with noLMax prs
  ... | (e1 , e2 , e3 , e4) rewrite e1 | e2 | e3 | e4 | eqA | eqB = refl

  qTerm-sortTyp : ∀ uqc scope rl l →
    quoteTermInScope uqc scope rl ≡ Right l →
    quoteTermInScope uqc scope (R.agda-sort (R.set rl)) ≡ Right (RSort (RSTyp l))
  qTerm-sortTyp _ _ _ _ eq rewrite eq = refl

  qTerm-sortProp : ∀ uqc scope rl l →
    quoteTermInScope uqc scope rl ≡ Right l →
    quoteTermInScope uqc scope (R.agda-sort (R.prop rl)) ≡ Right (RSort (RSProp l))
  qTerm-sortProp _ _ _ _ eq rewrite eq = refl

  qType-sortTyp : ∀ uqc scope rl l →
    quoteRawLevel scope rl ≡ Right l →
    quoteTypeInScope uqc scope (R.agda-sort (R.set rl)) ≡ Right (REl (RSTyp (RLSuc l)) (RSort (RSTyp l)))
  qType-sortTyp _ _ _ _ eq rewrite eq = refl

  qType-sortProp : ∀ uqc scope rl l →
    quoteRawLevel scope rl ≡ Right l →
    quoteTypeInScope uqc scope (R.agda-sort (R.prop rl)) ≡ Right (REl (RSTyp (RLSuc l)) (RSort (RSProp l)))
  qType-sortProp _ _ _ _ eq rewrite eq = refl

  qType-var : ∀ uqc scope i s →
    lookupRawScope scope i ≡ Just (rbType s) →
    quoteTypeInScope uqc scope (R.var i []) ≡ Right (REl s (RVar i))
  qType-var _ _ _ _ eq rewrite eq = refl

  qType-data : ∀ uqc scope nm d rps ris ps is dSort instS →
    R.primQNameEquality nm (quote Level) ≡ False →
    lookupQName nm (qeDatas (uqcEnv uqc)) ≡ Just d →
    quoteArgsInScope uqc scope rps ≡ Right ps →
    quoteArgsInScope uqc scope ris ≡ Right is →
    uqcParCount uqc d ≡ listLen ps →
    nthMaybe d (uqcDataSorts uqc) ≡ Just dSort →
    instantiateDataSort scope ps dSort ≡ Right instS →
    quoteTypeInScope uqc scope (R.def nm (rps ++ ris)) ≡ Right (REl instS (RData d ps is))
  qType-data uqc scope nm d rps ris ps is dSort instS eNL eD qp qi lenEq
    rewrite eNL | eD | quoteArgsInScope-app uqc scope rps ris ps is qp qi
          | lenEq | splitData-append d ps is =
    step
    where
      step : nthMaybe d (uqcDataSorts uqc) ≡ Just dSort →
             instantiateDataSort scope ps dSort ≡ Right instS →
             finishDataType uqc scope d (RData d ps is) ≡ Right (REl instS (RData d ps is))
      step eDS eInst rewrite eDS | eInst = refl

  qType-rec : ∀ uqc scope nm r rargs args →
    R.primQNameEquality nm (quote Level) ≡ False →
    lookupQName nm (qeDatas (uqcEnv uqc)) ≡ Nothing →
    lookupQName nm (qeRecs (uqcEnv uqc)) ≡ Just r →
    quoteArgsInScope uqc scope rargs ≡ Right args →
    quoteTypeInScope uqc scope (R.def nm rargs) ≡ Right (REl (RSTyp RLZero) (RRec r args))
  qType-rec _ _ _ _ _ _ eNL e2 e3 eqA rewrite eNL | e2 | e3 | eqA = refl

  qType-pi : ∀ uqc scope v q rDom rCod dom cod →
    quoteTypeInScope uqc scope rDom ≡ Right dom →
    quoteTypeInScope uqc (binderForRawType dom ∷ scope) rCod ≡ Right cod →
    quoteTypeInScope uqc scope
      (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
            (R.abs (primStringFromList "_") rCod))
      ≡ Right (REl (rawPiSort (rawTypeSort dom) (rawTypeSort cod)) (RPi q dom cod))
  qType-pi _ _ v q _ _ _ _ eqD eqC rewrite checkArgInfo-vis v q | eqD | eqC = refl

  qArgs-cons : ∀ uqc scope v ra a ras as →
    quoteTermInScope uqc scope ra ≡ Right a →
    quoteArgsInScope uqc scope ras ≡ Right as →
    quoteArgsInScope uqc scope (visArg v ra ∷ ras) ≡ Right (a ∷ as)
  qArgs-cons _ _ vis _ _ _ _ eqA eqAs rewrite eqA | eqAs = refl
  qArgs-cons _ _ hid _ _ _ _ eqA eqAs rewrite eqA | eqAs = refl

  unified-roundtrip :
    ∀ uqc uEnv vEnv scope ctx vt t →
    EnvAligned (uqcEnv uqc) uEnv →
    VisAligned (uqcParCount uqc) uEnv vEnv →
    PrimsUnshadowed (uqcEnv uqc) →
    UnifiedTerm uqc uEnv vEnv scope ctx vt t →
    Σ[ r ∈ R.Term ]
      (Rebuild.unquoteWithVis (uqcParCount uqc) uEnv vEnv ctx vt t ≡ Right r
       × quoteTermInScope uqc scope r ≡ Right t)
  unified-roundtrip _ _ _ _ _ _ (RVar x) _ _ _ (utVar eqCtx)
    rewrite eqCtx = R.var x [] , (refl , refl)
  unified-roundtrip uqc _ _ scope _ _ (RDef i) ea _ _ (utDef {nm = nm} eqU eqV)
    rewrite eqU | eqV = R.def nm [] , (refl , qTerm-def uqc scope nm i (defAligned ea i nm eqU))
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RApp f a) ea va prs (utApp sp)
    with unifiedSpine-roundtrip uqc uEnv vEnv scope ctx _ (RApp f a) ea va prs sp
  ... | (r , eqS , nh) rewrite eqS = r , (refl , neutralHead-quotes nh)
  unified-roundtrip uqc uEnv vEnv scope ctx (vPi v dom cod) (RLam b) ea va ps (utLam hb)
    with unified-roundtrip uqc uEnv vEnv (rbOther ∷ scope) (dom ∷ ctx) cod b ea va ps hb
  ... | (rb , eqU , eqQ) rewrite eqU =
        R.lam (toRVis v) (R.abs (primStringFromList "x") rb) , (refl , qTerm-lam uqc scope v rb b eqQ)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RData d ps is) ea va prs (utData {nm = nm} {pvs = pvs} {ivs = ivs} eqD eqP eqI eqLen hps his)
    with unifiedVisList-roundtrip uqc uEnv vEnv scope ctx pvs ps ea va prs hps
       | unifiedVisList-roundtrip uqc uEnv vEnv scope ctx ivs is ea va prs his
  ... | (rps , eqUp , eqQp) | (ris , eqUi , eqQi)
      rewrite eqD | eqP | eqI | eqUp | eqUi =
        let (eqNotDef , eqData) = dataAligned ea d nm eqD
        in R.def nm (rps ++ ris)
         , (refl , qTerm-data uqc scope nm d rps ris ps is eqNotDef eqData eqQp eqQi (sym (trans eqLen (dataParCounts va d pvs eqP))))
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RDataCon d c fs) ea va prs (utDataCon {nm = nm} {fvs = fvs} eqC eqV hfs)
    with unifiedFieldList-roundtrip uqc uEnv vEnv scope ctx fvs fs ea va prs hfs
  ... | (rfs , eqUf , eqQf)
      rewrite eqC | eqV | eqUf =
        R.con nm (placeholders (uqcParCount uqc d) ++ rfs)
        , (refl , qTerm-dataCon uqc scope nm d c rfs fs (conAligned ea d c nm eqC) eqQf)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RRec r args) ea va prs (utRec {nm = nm} {pvs = pvs} eqR eqP hargs)
    with unifiedVisList-roundtrip uqc uEnv vEnv scope ctx pvs args ea va prs hargs
  ... | (rargs , eqUa , eqQa)
      rewrite eqR | eqP | eqUa =
        let (e1 , e2 , e3) = recAligned ea r nm eqR
        in R.def nm rargs , (refl , qTerm-rec uqc scope nm r rargs args e1 e2 e3 eqQa)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RRecCon r fs) ea va prs (utRecCon {nm = nm} {fvs = fvs} eqRC eqV hfs)
    with unifiedFieldList-roundtrip uqc uEnv vEnv scope ctx fvs fs ea va prs hfs
  ... | (rfs , eqUf , eqQf)
      rewrite eqRC | eqV | eqUf =
        let (e1 , e2) = recConAligned ea r nm eqRC
        in R.con nm rfs , (refl , qTerm-recCon uqc scope nm r rfs fs e1 e2 eqQf)
  unified-roundtrip uqc uEnv vEnv scope ctx (vPi v domVt codVt) (RPi q (REl k dom) (REl l cod)) ea va prs (utPi hDom hCod)
    with unifiedType-roundtrip uqc uEnv vEnv scope ctx vAtom (REl k dom) ea va prs hDom
       | unifiedType-roundtrip uqc uEnv vEnv (binderForRawType (REl k dom) ∷ scope) (domVt ∷ ctx) codVt (REl l cod) ea va prs hCod
  ... | (rDom , eqUD , eqQD) | (rCod , eqUC , eqQC)
      rewrite eqUD | eqUC =
        R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
             (R.abs (primStringFromList "_") rCod)
        , (refl , qTerm-pi uqc scope v q rDom rCod (REl k dom) (REl l cod) eqQD eqQC)
  unified-roundtrip uqc uEnv vEnv scope ctx vAtom (RPi q (REl k dom) (REl l cod)) ea va prs (utPiAtom hDom hCod)
    with unifiedType-roundtrip uqc uEnv vEnv scope ctx vAtom (REl k dom) ea va prs hDom
       | unifiedType-roundtrip uqc uEnv vEnv (binderForRawType (REl k dom) ∷ scope) (vAtom ∷ ctx) vAtom (REl l cod) ea va prs hCod
  ... | (rDom , eqUD , eqQD) | (rCod , eqUC , eqQC)
      rewrite eqUD | eqUC =
        R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
             (R.abs (primStringFromList "_") rCod)
        , (refl , qTerm-pi uqc scope vis q rDom rCod (REl k dom) (REl l cod) eqQD eqQC)
  unified-roundtrip uqc _ _ scope _ _ RLevel _ _ prs utLevel =
    R.def (quote Level) [] , (refl , qTerm-level uqc scope prs)
  unified-roundtrip uqc _ _ scope _ _ RLZero _ _ prs utZero =
    R.def (quote lzero) [] , (refl , qTerm-zero uqc scope prs)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RLSuc l) ea va prs (utSuc hl)
    with unified-roundtrip uqc uEnv vEnv scope ctx vAtom l ea va prs hl
  ... | (rl , eqU , eqQ) rewrite eqU =
        R.def (quote lsuc) (visArg vis rl ∷ []) , (refl , qTerm-suc uqc scope rl l prs eqQ)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RLMax a b) ea va prs (utMax ha hb)
    with unified-roundtrip uqc uEnv vEnv scope ctx vAtom a ea va prs ha
       | unified-roundtrip uqc uEnv vEnv scope ctx vAtom b ea va prs hb
  ... | (ra , eqUa , eqQa) | (rb , eqUb , eqQb)
      rewrite eqUa | eqUb =
        R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ []) , (refl , qTerm-max uqc scope ra rb a b prs eqQa eqQb)
  unified-roundtrip _ _ _ _ _ _ (RSort (RSTyp RLZero)) _ _ _ utSortTypZero =
    R.agda-sort (R.lit zero) , (refl , refl)
  unified-roundtrip uqc uEnv vEnv scope ctx vt (RSort (RSTyp l)) ea va prs (utSortTyp neq hl)
    with unified-roundtrip uqc uEnv vEnv scope ctx vAtom l ea va prs hl
  ... | (rl , eqU , eqQ)
      rewrite unquoteSortTyp-nonZero (uqcParCount uqc) uEnv vEnv ctx vt l neq eqU =
        R.agda-sort (R.set rl) , (refl , qTerm-sortTyp uqc scope rl l eqQ)
  unified-roundtrip uqc uEnv vEnv scope ctx _ (RSort (RSProp l)) ea va prs (utSortProp hl)
    with unified-roundtrip uqc uEnv vEnv scope ctx vAtom l ea va prs hl
  ... | (rl , eqU , eqQ) rewrite eqU =
        R.agda-sort (R.prop rl) , (refl , qTerm-sortProp uqc scope rl l eqQ)
  unified-roundtrip _ _ _ _ _ _ (RSort (RSInf k)) _ _ _ (utSortInf _) =
    R.agda-sort (R.inf k) , (refl , refl)
  unified-roundtrip _ _ _ _ _ _ (RLit (LChar c)) _ _ _ (utChar _) =
    R.lit (R.char c) , (refl , refl)

  unifiedType-roundtrip :
    ∀ uqc uEnv vEnv scope ctx vt ty →
    EnvAligned (uqcEnv uqc) uEnv →
    VisAligned (uqcParCount uqc) uEnv vEnv →
    PrimsUnshadowed (uqcEnv uqc) →
    UnifiedType uqc uEnv vEnv scope ctx vt ty →
    Σ[ r ∈ R.Term ]
      (Rebuild.unquoteWithVis (uqcParCount uqc) uEnv vEnv ctx vt (unREl ty) ≡ Right r
       × quoteTypeInScope uqc scope r ≡ Right ty)
  unifiedType-roundtrip _ _ _ _ _ _ _ _ _ _ utyLevel =
    R.def (quote Level) [] , (refl , refl)
  unifiedType-roundtrip _ _ _ _ _ _ _ _ _ _ utySortTypZero =
    R.agda-sort (R.lit zero) , (refl , refl)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx vt (REl _ (RSort (RSTyp l))) _ _ _ (utySortTyp neq hl)
    with unifiedLevel-roundtrip (uqcParCount uqc) uEnv vEnv scope ctx l hl
  ... | (rl , eqU , eqQ)
      rewrite unquoteSortTyp-nonZero (uqcParCount uqc) uEnv vEnv ctx vt l neq eqU =
        R.agda-sort (R.set rl) , (refl , qType-sortTyp uqc scope rl l eqQ)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx _ (REl _ (RSort (RSProp l))) _ _ _ (utySortProp hl)
    with unifiedLevel-roundtrip (uqcParCount uqc) uEnv vEnv scope ctx l hl
  ... | (rl , eqU , eqQ) rewrite eqU =
        R.agda-sort (R.prop rl) , (refl , qType-sortProp uqc scope rl l eqQ)
  unifiedType-roundtrip _ _ _ _ _ _ _ _ _ _ (utySortInf k) =
    R.agda-sort (R.inf k) , (refl , refl)
  unifiedType-roundtrip uqc _ _ scope _ _ (REl s (RVar i)) _ _ _ (utyVar eqCtx eqSc)
    rewrite eqCtx = R.var i [] , (refl , qType-var uqc scope i s eqSc)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx _ (REl instS (RData d ps is)) ea va prs
      (utyData {nm = nm} {pvs = pvs} {ivs = ivs} {dSort = dSort} eqD eqNL eqP eqI eqLen eqDS eqInst hps his)
    with unifiedVisList-roundtrip uqc uEnv vEnv scope ctx pvs ps ea va prs hps
       | unifiedVisList-roundtrip uqc uEnv vEnv scope ctx ivs is ea va prs his
  ... | (rps , eqUp , eqQp) | (ris , eqUi , eqQi)
      rewrite eqD | eqP | eqI | eqUp | eqUi =
        let (_ , eqData) = dataAligned ea d nm eqD
        in R.def nm (rps ++ ris)
         , (refl , qType-data uqc scope nm d rps ris ps is dSort instS eqNL eqData eqQp eqQi
                     (sym (trans eqLen (dataParCounts va d pvs eqP))) eqDS eqInst)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx _ (REl _ (RRec r args)) ea va prs (utyRec {nm = nm} {pvs = pvs} eqR eqNL eqP hargs)
    with unifiedVisList-roundtrip uqc uEnv vEnv scope ctx pvs args ea va prs hargs
  ... | (rargs , eqUa , eqQa)
      rewrite eqR | eqP | eqUa =
        let (_ , e2 , e3) = recAligned ea r nm eqR
        in R.def nm rargs , (refl , qType-rec uqc scope nm r rargs args eqNL e2 e3 eqQa)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx (vPi v domVt codVt) (REl _ (RPi q (REl k dom) (REl l cod))) ea va prs (utyPi hDom hCod)
    with unifiedType-roundtrip uqc uEnv vEnv scope ctx vAtom (REl k dom) ea va prs hDom
       | unifiedType-roundtrip uqc uEnv vEnv (binderForRawType (REl k dom) ∷ scope) (domVt ∷ ctx) codVt (REl l cod) ea va prs hCod
  ... | (rDom , eqUD , eqQD) | (rCod , eqUC , eqQC)
      rewrite eqUD | eqUC =
        R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
             (R.abs (primStringFromList "_") rCod)
        , (refl , qType-pi uqc scope v q rDom rCod (REl k dom) (REl l cod) eqQD eqQC)
  unifiedType-roundtrip uqc uEnv vEnv scope ctx vAtom (REl _ (RPi q (REl k dom) (REl l cod))) ea va prs (utyPiAtom hDom hCod)
    with unifiedType-roundtrip uqc uEnv vEnv scope ctx vAtom (REl k dom) ea va prs hDom
       | unifiedType-roundtrip uqc uEnv vEnv (binderForRawType (REl k dom) ∷ scope) (vAtom ∷ ctx) vAtom (REl l cod) ea va prs hCod
  ... | (rDom , eqUD , eqQD) | (rCod , eqUC , eqQC)
      rewrite eqUD | eqUC =
        R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
             (R.abs (primStringFromList "_") rCod)
        , (refl , qType-pi uqc scope vis q rDom rCod (REl k dom) (REl l cod) eqQD eqQC)

  unifiedVisList-roundtrip :
    ∀ uqc uEnv vEnv scope ctx vs args →
    EnvAligned (uqcEnv uqc) uEnv →
    VisAligned (uqcParCount uqc) uEnv vEnv →
    PrimsUnshadowed (uqcEnv uqc) →
    UnifiedVisList uqc uEnv vEnv scope ctx vs args →
    Σ[ rargs ∈ List (R.Arg R.Term) ]
      (Rebuild.unquoteArgsWithVis (uqcParCount uqc) uEnv vEnv ctx vs args ≡ Right rargs
       × quoteArgsInScope uqc scope rargs ≡ Right args)
  unifiedVisList-roundtrip _ _ _ _ _ [] [] _ _ _ uvlNil = [] , (refl , refl)
  unifiedVisList-roundtrip uqc uEnv vEnv scope ctx (v ∷ vs) (a ∷ as) ea va prs (uvlCons ha has)
    with unified-roundtrip uqc uEnv vEnv scope ctx vAtom a ea va prs ha
       | unifiedVisList-roundtrip uqc uEnv vEnv scope ctx vs as ea va prs has
  ... | (ra , eqUa , eqQa) | (ras , eqUas , eqQas)
      rewrite eqUa | eqUas = (visArg v ra ∷ ras) , (refl , qArgs-cons uqc scope v ra a ras as eqQa eqQas)

  unifiedFieldList-roundtrip :
    ∀ uqc uEnv vEnv scope ctx fvs args →
    EnvAligned (uqcEnv uqc) uEnv →
    VisAligned (uqcParCount uqc) uEnv vEnv →
    PrimsUnshadowed (uqcEnv uqc) →
    UnifiedFieldList uqc uEnv vEnv scope ctx fvs args →
    Σ[ rargs ∈ List (R.Arg R.Term) ]
      (Rebuild.unquoteFieldArgsWithVis (uqcParCount uqc) uEnv vEnv ctx fvs args ≡ Right rargs
       × quoteArgsInScope uqc scope rargs ≡ Right args)
  unifiedFieldList-roundtrip _ _ _ _ _ [] [] _ _ _ uflNil = [] , (refl , refl)
  unifiedFieldList-roundtrip uqc uEnv vEnv scope ctx ((v , vt) ∷ fvs) (a ∷ as) ea va prs (uflCons ha has)
    with unified-roundtrip uqc uEnv vEnv scope ctx vt a ea va prs ha
       | unifiedFieldList-roundtrip uqc uEnv vEnv scope ctx fvs as ea va prs has
  ... | (ra , eqUa , eqQa) | (ras , eqUas , eqQas)
      rewrite eqUa | eqUas = (visArg v ra ∷ ras) , (refl , qArgs-cons uqc scope v ra a ras as eqQa eqQas)

-- End-to-end certified round-trip corollary:
-- combines `CertifiedProgram`, `unquoteForInstall`, and `quoteTermInScope`!
certified-roundtrip :
  ∀ (cp : CertifiedProgram) scope ctx vt t →
  UnifiedTerm (programQuoteContext (certProgram cp))
              (backward (certProgram cp))
              (visibilities (certProgram cp))
              scope ctx vt t →
  Σ[ r ∈ R.Term ]
    (unquoteForInstall (backward (certProgram cp)) (visibilities (certProgram cp)) ctx vt t ≡ Right r
     × quoteTermInScope (programQuoteContext (certProgram cp)) scope r ≡ Right t)
certified-roundtrip cp scope ctx vt t ut
  with unified-roundtrip
         (programQuoteContext (certProgram cp))
         (backward (certProgram cp))
         (visibilities (certProgram cp))
         scope ctx vt t
         (pcEnvAligned (certCoherent cp))
         (pcVisAligned (certCoherent cp))
         (pcPrimsSafe (certCoherent cp))
         ut
... | (r , eqU , eqQ) =
      r , (trans (certified-unquoteForInstall-agrees cp ctx vt t) eqU , eqQ)

------------------------------------------------------------------------
-- 4. Preservation under checked transformations (Section 9)

private
  runFrom-len : ∀ f i ds → listLen (runFrom f i ds) ≡ listLen ds
  runFrom-len _ _ []       = refl
  runFrom-len f i (_ ∷ ds) = cong suc (runFrom-len f (suc i) ds)

-- `transform` preserves definition count (in addition to `rawDatas` and `rawRecs`).
transform-preserves-defCount :
  ∀ f s → listLen (rawDefs (transform f s)) ≡ listLen (rawDefs s)
transform-preserves-defCount f (MkRawSignature ds _ _) = runFrom-len f 0 ds

-- `transform` preserves `StrongVisAligned`!
transform-preserves-StrongVisAligned :
  ∀ f s uEnv vEnv →
  StrongVisAligned s uEnv vEnv →
  StrongVisAligned (transform f s) uEnv vEnv
transform-preserves-StrongVisAligned f s _ _ =
  strongVisAligned-sameTypes (sym (transform-preserves-defCount f s))
    (sym (transform-preserves-datas f s)) (sym (transform-preserves-recs f s))

-- `runPipeline` preserves `StrongVisAligned`!
runPipeline-preserves-StrongVisAligned :
  ∀ ps s uEnv vEnv →
  StrongVisAligned s uEnv vEnv →
  StrongVisAligned (runPipeline ps s) uEnv vEnv
runPipeline-preserves-StrongVisAligned []       _ _ _ sv = sv
runPipeline-preserves-StrongVisAligned (p ∷ ps) s uEnv vEnv sv =
  runPipeline-preserves-StrongVisAligned ps (transform p s) uEnv vEnv
    (transform-preserves-StrongVisAligned p s uEnv vEnv sv)

-- `CheckedPipeline` preserves `StrongVisAligned` on the fused transformed signature!
checkedPipeline-preserves-StrongVisAligned :
  ∀ {p fl ps} →
  CheckedPipeline (whole p) fl ps →
  StrongVisAligned (whole p) (backward p) (visibilities p) →
  StrongVisAligned (transform (fuse ps) (whole p)) (backward p) (visibilities p)
checkedPipeline-preserves-StrongVisAligned {p = p} {ps = ps} _ =
  transform-preserves-StrongVisAligned (fuse ps) (whole p) (backward p) (visibilities p)

-- A `CertifiedProgram`'s full structural coherence (`EnvAligned`, `StrongVisAligned`,
-- `PrimsUnshadowed`) is preserved across any `CheckedPipeline`, so `unquoteForInstall`
-- continues to agree with `Rebuild.unquoteWithVis (programParamCount p)` after
-- transformation!
checkedPipeline-preserves-coherence :
  ∀ {p fl ps} →
  CheckedPipeline (whole p) fl ps →
  ProgramCoherent p →
  EnvAligned (forward p) (backward p)
  × (StrongVisAligned (transform (fuse ps) (whole p)) (backward p) (visibilities p)
  × PrimsUnshadowed (forward p))
checkedPipeline-preserves-coherence {p = p} {ps = ps} chk coh =
  pcEnvAligned coh
  , (checkedPipeline-preserves-StrongVisAligned {p = p} {ps = ps} chk (pcStrongVis coh)
  , pcPrimsSafe coh)
