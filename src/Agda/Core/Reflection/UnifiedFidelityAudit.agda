{-# OPTIONS --erasure #-}

-- R08 Regression & Non-Vacuity Audit (Part 2):
-- Resolution of R06's `rpi-sort-loss-counterexample`, unified R06 + R07
-- round-trip fidelity, R05 type translation compatibility, reconstruction
-- boundary agreement (`unquoteForInstall` vs `Rebuild.unquoteWithVis`),
-- structural vs Core typing separation, and negative universe/type tests.
--
-- Contains 18 positive (P17–P34) and 10 negative (N13–N22) mechanized examples
-- (34 positive + 22 negative total across both R08 audits).
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection
open import Agda.Core.Reflection.Visibility
open import Agda.Core.Reflection.MetadataConsistency
open import Agda.Core.Reflection.VisibilityFidelity using (rpiSortLossTerm; rpi-sort-loss-counterexample)
open import Agda.Core.Reflection.UniverseRaw
open import Agda.Core.Reflection.UniverseFidelity using (PrimsUnshadowed; primsUnshadowed; ctxToRaw; binderToRaw)
open import Agda.Core.Reflection.UniverseQuotation
open import Agda.Core.Reflection.DiscoverySoundness
open import Agda.Core.Reflection.UnifiedFidelity
open import Agda.Core.Reflection.Discover
open import Agda.Core.Reflection.Checked using (verify)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Reconstruction using (reconstructType)
open import Agda.Core.Reflection.Universe.Translation using (typeOkToRaw)

module Agda.Core.Reflection.UnifiedFidelityAudit where

------------------------------------------------------------------------
-- Shared sample datatypes, records, and environments

private
  data UOpt {ℓ : Level} (A : Set ℓ) : Set ℓ where
    uNone : UOpt A
    uSome : A → UOpt A

  data UPair {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
    uPair : A → B → UPair A B

  data HiddenWrap {ℓ : Level} (A : Set ℓ) : Set ℓ where
    mkHidden : {x : A} → A → HiddenWrap A

  data Tag : Set where
    t0 t1 : Tag

  data Tagged : Tag → Set where
    mkTagged : Tagged t0

  record RecBox : Set where
    constructor mkRecBox
    field
      recVal : Tag

  idPolyU : ∀ {ℓ} {A : Set ℓ} → A → A
  idPolyU x = x

  progIdU : Program
  progIdU = quoteProgram 40 idPolyU

  wrapOptU : ∀ {ℓ} {A : Set ℓ} → A → UOpt A
  wrapOptU x = uSome x

  progOptU : Program
  progOptU = quoteProgram 40 wrapOptU

  -- Rich coherent test environment containing:
  --   def 0: `idPolyU`
  --   data 0: `UOpt`   (2 params `{ℓ} (A : Set ℓ)`, 0 ixs, sort `Set ℓ` = `RSTyp (RVar 1)`)
  --   data 1: `UPair`  (4 params `{a} {b} (A : Set a) (B : Set b)`, 0 ixs, sort `Set (a ⊔ b)` = `RSTyp (RLMax (RVar 3) (RVar 2))`)
  --   data 2: `HiddenWrap` (2 params `{ℓ} (A : Set ℓ)`, 0 ixs, sort `Set ℓ`)
  --   data 3: `Tag`    (0 params, 0 ixs, sort `Set₀`)
  --   data 4: `Tagged` (0 params, 1 ix, sort `Set₀`)
  --   rec  0: `RecBox` (0 params, 1 field `recVal`)
  richDefs    = quote idPolyU ∷ []
  richDatas   = quote UOpt ∷ quote UPair ∷ quote HiddenWrap ∷ quote Tag ∷ quote Tagged ∷ []
  richCons    = (quote uNone ∷ quote uSome ∷ [])
              ∷ (quote uPair ∷ [])
              ∷ (quote mkHidden ∷ [])
              ∷ (quote t0 ∷ quote t1 ∷ [])
              ∷ (quote mkTagged ∷ [])
              ∷ []
  richRecs    = quote RecBox ∷ []
  richRecCons = quote mkRecBox ∷ []
  richProjs   = (quote RecBox.recVal ∷ []) ∷ []

  richQEnv : QuoteEnv
  richQEnv = buildQuoteEnv richDefs richDatas richCons richRecs richRecCons richProjs

  richUEnv : UnquoteEnv
  richUEnv = buildUnquoteEnv richDefs richDatas richCons richRecs richRecCons richProjs

  richPC : Nat → Nat
  richPC 0 = 2
  richPC 1 = 4
  richPC 2 = 2
  richPC _ = 0

  richVEnv : VisEnv
  richVEnv = MkVisEnv
    (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom vAtom)) ∷ [])
    ((hid ∷ vis ∷ [])
     ∷ (hid ∷ hid ∷ vis ∷ vis ∷ [])
     ∷ (hid ∷ vis ∷ [])
     ∷ []
     ∷ []
     ∷ [])
    ([] ∷ [] ∷ [] ∷ [] ∷ (vis ∷ []) ∷ [])
    (([] ∷ ((vis , vAtom) ∷ []) ∷ [])
     ∷ (((vis , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
     ∷ (((hid , vAtom) ∷ (vis , vAtom) ∷ []) ∷ [])
     ∷ ([] ∷ [] ∷ [])
     ∷ ([] ∷ [])
     ∷ [])
    ([] ∷ [])
    (((vis , vAtom) ∷ []) ∷ [])

  richDataSorts : List RawSort
  richDataSorts =
    RSTyp (RVar 1)
    ∷ RSTyp (RLMax (RVar 3) (RVar 2))
    ∷ RSTyp (RVar 1)
    ∷ RSTyp RLZero
    ∷ RSTyp RLZero
    ∷ []

  richUQC : UQuoteContext
  richUQC = mkUQuoteContext richQEnv richPC richDataSorts

  richValid : DiscoveryNamesValid richDefs richDatas richCons richRecs richRecCons richProjs
  richValid = checkDiscoveryNamesValid-sound richDefs richDatas richCons richRecs richRecCons richProjs refl

  richEA : EnvAligned richQEnv richUEnv
  richEA = buildEnv-EnvAligned richDefs richDatas richCons richRecs richRecCons richProjs richValid

  richVA : VisAligned richPC richUEnv richVEnv
  richVA = checkVisAligned-sound richPC richUEnv richVEnv refl

  richPS : PrimsUnshadowed richQEnv
  richPS = buildEnv-PrimsUnshadowed richDefs richDatas richCons richRecs richRecCons richProjs richValid

  isLeft : ∀ {A B : Set} → Either A B → Bool
  isLeft (Left _)  = True
  isLeft (Right _) = False

------------------------------------------------------------------------
-- POSITIVE EXAMPLES (P17–P34)

-- P17: Original R06 sort-loss counterexample `(A : Set) → A` is preserved
-- historically in `VisibilityFidelity` AND resolved here with `Set₁` intact!
p17-rpi-sort-loss-resolved :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis (λ _ → zero) (MkUnquoteEnv [] [] []) emptyVisEnv [] (vPi vis vAtom vAtom) rpiSortLossTerm ≡ Right r
     × quoteTermInScope emptyUQuoteContext [] r ≡ Right rpiSortLossTerm)
p17-rpi-sort-loss-resolved = rpi-sort-loss-resolved (λ _ → zero)

-- P18: `(A : Set₁) → A → A` (`Set₂` domain sort + `Set₁` codomain sort) round-trips!
private
  tSet1Id : RawTerm
  tSet1Id =
    RPi QOmega
      (REl (RSTyp (RLSuc (RLSuc RLZero))) (RSort (RSTyp (RLSuc RLZero))))
      (REl (RSTyp (RLSuc RLZero))
           (RPi QOmega (REl (RSTyp (RLSuc RLZero)) (RVar 0))
                       (REl (RSTyp (RLSuc RLZero)) (RVar 1))))

p18-set1-id-roundtrip :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi vis vAtom (vPi vis vAtom vAtom)) tSet1Id ≡ Right r
     × quoteTermInScope richUQC [] r ≡ Right tSet1Id)
p18-set1-id-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] (vPi vis vAtom (vPi vis vAtom vAtom)) tSet1Id
    richEA richVA richPS
    (utPi
      (utySortTyp (λ ()) (ulSuc ulZero))
      (utyPi (utyVar refl refl) (utyVar refl refl)))

-- P19: Explicit universe-polymorphic identity `(ℓ : Level) → (A : Set ℓ) → A → A`!
private
  tPolyId : RawTerm
  tPolyId =
    RPi QOmega (REl (RSTyp RLZero) RLevel)
      (REl (RSTyp (RLMax (RLSuc (RVar 0)) (RLMax (RVar 0) (RVar 0))))
        (RPi QOmega (REl (RSTyp (RLSuc (RVar 0))) (RSort (RSTyp (RVar 0))))
          (REl (RSTyp (RLMax (RVar 1) (RVar 1)))
            (RPi QOmega (REl (RSTyp (RVar 1)) (RVar 0))
                        (REl (RSTyp (RVar 2)) (RVar 1))))))

p19-explicit-poly-id-roundtrip :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi vis vAtom (vPi vis vAtom (vPi vis vAtom vAtom))) tPolyId ≡ Right r
     × quoteTermInScope richUQC [] r ≡ Right tPolyId)
p19-explicit-poly-id-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] []
    (vPi vis vAtom (vPi vis vAtom (vPi vis vAtom vAtom))) tPolyId
    richEA richVA richPS
    (utPi utyLevel
      (utyPi (utySortTyp (λ ()) (ulVar refl refl))
        (utyPi (utyVar refl refl) (utyVar refl refl))))

-- P20: Implicit universe-polymorphic identity `{ℓ : Level} → {A : Set ℓ} → A → A`!
p20-implicit-poly-id-roundtrip :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom vAtom))) tPolyId ≡ Right r
     × quoteTermInScope richUQC [] r ≡ Right tPolyId)
p20-implicit-poly-id-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] []
    (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom vAtom))) tPolyId
    richEA richVA richPS
    (utPi utyLevel
      (utyPi (utySortTyp (λ ()) (ulVar refl refl))
        (utyPi (utyVar refl refl) (utyVar refl refl))))

-- P21: Universe-polymorphic higher-order type `{a b : Level} → {A : Set a} → {B : Set b} → (A → B) → A → B`!
private
  tApplyPoly : RawTerm
  tApplyPoly =
    let sAB  = RSTyp (RLMax (RVar 3) (RVar 2))
        tAB  = REl sAB (RPi QOmega (REl (RSTyp (RVar 3)) (RVar 1)) (REl (RSTyp (RVar 3)) (RVar 1)))
        tAB2 = REl (RSTyp (RLMax (RVar 4) (RVar 3)))
                 (RPi QOmega (REl (RSTyp (RVar 4)) (RVar 2)) (REl (RSTyp (RVar 4)) (RVar 2)))
        tPi1 = REl (rawPiSort sAB (RSTyp (RLMax (RVar 4) (RVar 3)))) (RPi QOmega tAB tAB2)
        tB   = REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1)))
        tPi2 = REl (rawPiSort (RSTyp (RLSuc (RVar 1))) (rawTypeSort tPi1)) (RPi QOmega tB tPi1)
        tA   = REl (RSTyp (RLSuc (RVar 1))) (RSort (RSTyp (RVar 1)))
        tPi3 = REl (rawPiSort (RSTyp (RLSuc (RVar 1))) (rawTypeSort tPi2)) (RPi QOmega tA tPi2)
        tPi4 = REl (rawPiSort (RSTyp RLZero) (rawTypeSort tPi3)) (RPi QOmega (REl (RSTyp RLZero) RLevel) tPi3)
    in RPi QOmega (REl (RSTyp RLZero) RLevel) tPi4

  vtApplyPoly : VisType
  vtApplyPoly = vPi hid vAtom (vPi hid vAtom (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom (vPi vis vAtom vAtom)))))

p21-higher-order-poly-roundtrip :
  Σ[ r ∈ R.Term ]
    (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vtApplyPoly tApplyPoly ≡ Right r
     × quoteTermInScope richUQC [] r ≡ Right tApplyPoly)
p21-higher-order-poly-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] vtApplyPoly tApplyPoly
    richEA richVA richPS
    (utPi utyLevel
      (utyPi utyLevel
        (utyPi (utySortTyp (λ ()) (ulVar refl refl))
          (utyPi (utySortTyp (λ ()) (ulVar refl refl))
            (utyPi (utyPiAtom (utyVar refl refl) (utyVar refl refl))
              (utyPi (utyVar refl refl) (utyVar refl refl)))))))

-- P22: Universe-polymorphic `UOpt {ℓ} A` with computed result sort `Set ℓ` (`unifiedType-roundtrip`)!
p22-uopt-type-roundtrip :
  let sc  = rbType (RSTyp (RVar 0)) ∷ rbLevel ∷ []
      ctx = vAtom ∷ vAtom ∷ []
      ty  = REl (RSTyp (RVar 1)) (RData 0 (RVar 1 ∷ RVar 0 ∷ []) [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv ctx vAtom (RData 0 (RVar 1 ∷ RVar 0 ∷ []) []) ≡ Right r
        × quoteTypeInScope richUQC sc r ≡ Right ty)
p22-uopt-type-roundtrip =
  unifiedType-roundtrip richUQC richUEnv richVEnv
    (rbType (RSTyp (RVar 0)) ∷ rbLevel ∷ []) (vAtom ∷ vAtom ∷ []) vAtom
    (REl (RSTyp (RVar 1)) (RData 0 (RVar 1 ∷ RVar 0 ∷ []) []))
    richEA richVA richPS
    (utyData refl refl refl refl refl refl refl
      (uvlCons (utVar refl) (uvlCons (utVar refl) uvlNil))
      uvlNil)

-- P23: Universe-polymorphic `UPair {a} {b} A B` with computed sort `Set (a ⊔ b)`!
p23-upair-type-roundtrip :
  let sc  = rbType (RSTyp (RVar 1)) ∷ rbType (RSTyp (RVar 1)) ∷ rbLevel ∷ rbLevel ∷ []
      ctx = vAtom ∷ vAtom ∷ vAtom ∷ vAtom ∷ []
      ty  = REl (RSTyp (RLMax (RVar 3) (RVar 2))) (RData 1 (RVar 3 ∷ RVar 2 ∷ RVar 1 ∷ RVar 0 ∷ []) [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv ctx vAtom (RData 1 (RVar 3 ∷ RVar 2 ∷ RVar 1 ∷ RVar 0 ∷ []) []) ≡ Right r
        × quoteTypeInScope richUQC sc r ≡ Right ty)
p23-upair-type-roundtrip =
  unifiedType-roundtrip richUQC richUEnv richVEnv
    (rbType (RSTyp (RVar 1)) ∷ rbType (RSTyp (RVar 1)) ∷ rbLevel ∷ rbLevel ∷ [])
    (vAtom ∷ vAtom ∷ vAtom ∷ vAtom ∷ []) vAtom
    (REl (RSTyp (RLMax (RVar 3) (RVar 2))) (RData 1 (RVar 3 ∷ RVar 2 ∷ RVar 1 ∷ RVar 0 ∷ []) []))
    richEA richVA richPS
    (utyData refl refl refl refl refl refl refl
      (uvlCons (utVar refl) (uvlCons (utVar refl) (uvlCons (utVar refl) (uvlCons (utVar refl) uvlNil))))
      uvlNil)

-- P24: Nested datatype application `UOpt {a ⊔ b} (UPair {a} {b} A B)` with computed level!
p24-nested-data-roundtrip :
  let sc  = rbType (RSTyp (RVar 1)) ∷ rbType (RSTyp (RVar 1)) ∷ rbLevel ∷ rbLevel ∷ []
      ctx = vAtom ∷ vAtom ∷ vAtom ∷ vAtom ∷ []
      t   = RData 0 (RLMax (RVar 3) (RVar 2) ∷ RData 1 (RVar 3 ∷ RVar 2 ∷ RVar 1 ∷ RVar 0 ∷ []) [] ∷ []) []
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv ctx vAtom t ≡ Right r
        × quoteTermInScope richUQC sc r ≡ Right t)
p24-nested-data-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv
    (rbType (RSTyp (RVar 1)) ∷ rbType (RSTyp (RVar 1)) ∷ rbLevel ∷ rbLevel ∷ [])
    (vAtom ∷ vAtom ∷ vAtom ∷ vAtom ∷ []) vAtom
    (RData 0 (RLMax (RVar 3) (RVar 2) ∷ RData 1 (RVar 3 ∷ RVar 2 ∷ RVar 1 ∷ RVar 0 ∷ []) [] ∷ []) [])
    richEA richVA richPS
    (utData refl refl refl refl
      (uvlCons (utMax (utVar refl) (utVar refl))
        (uvlCons (utData refl refl refl refl
                   (uvlCons (utVar refl) (uvlCons (utVar refl) (uvlCons (utVar refl) (uvlCons (utVar refl) uvlNil))))
                   uvlNil)
                 uvlNil))
      uvlNil)

-- P25: `RDataCon` with 2 erased parameter placeholders + genuine hidden field + visible field (`mkHidden`)!
p25-hidden-field-con-roundtrip :
  let t = RDataCon 2 0 (RDataCon 3 0 [] ∷ RDataCon 3 1 [] ∷ [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × quoteTermInScope richUQC [] r ≡ Right t)
p25-hidden-field-con-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom
    (RDataCon 2 0 (RDataCon 3 0 [] ∷ RDataCon 3 1 [] ∷ []))
    richEA richVA richPS
    (utDataCon refl refl
      (uflCons (utDataCon refl refl uflNil)
        (uflCons (utDataCon refl refl uflNil) uflNil)))

-- P26: Record type `RRec` and record constructor `RRecCon` round-trip!
p26-rec-roundtrip :
  (Σ[ r ∈ R.Term ]
     (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RRec 0 []) ≡ Right r
      × quoteTermInScope richUQC [] r ≡ Right (RRec 0 [])))
  × (Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RRecCon 0 (RDataCon 3 0 [] ∷ [])) ≡ Right r
        × quoteTermInScope richUQC [] r ≡ Right (RRecCon 0 (RDataCon 3 0 [] ∷ []))))
p26-rec-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RRec 0 []) richEA richVA richPS
    (utRec refl refl uvlNil)
  , unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RRecCon 0 (RDataCon 3 0 [] ∷ [])) richEA richVA richPS
      (utRecCon refl refl (uflCons (utDataCon refl refl uflNil) uflNil))

-- P27: Spine application `RApp` of polymorphic `idPolyU` with hidden level, hidden type, and visible arg!
p27-poly-spine-roundtrip :
  let t = RApp (RApp (RApp (RDef 0) RLZero) (RData 3 [] [])) (RDataCon 3 0 [])
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom t ≡ Right r
        × quoteTermInScope richUQC [] r ≡ Right t)
p27-poly-spine-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom
    (RApp (RApp (RApp (RDef 0) RLZero) (RData 3 [] [])) (RDataCon 3 0 []))
    richEA richVA richPS
    (utApp (uspApp (uspApp (uspApp (uspDef refl refl) utZero) (utData refl refl refl refl uvlNil uvlNil))
                   (utDataCon refl refl uflNil)))

-- P28: Universe expressions beneath implicit/explicit lambdas (`RLam` returning `RSort (RSTyp (RLSuc (RVar 0)))`)!
p28-universe-under-lam-roundtrip :
  let t = RLam (RSort (RSTyp (RLSuc (RVar 0))))
  in Σ[ r ∈ R.Term ]
       (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] (vPi hid vAtom vAtom) t ≡ Right r
        × quoteTermInScope richUQC [] r ≡ Right t)
p28-universe-under-lam-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] (vPi hid vAtom vAtom)
    (RLam (RSort (RSTyp (RLSuc (RVar 0)))))
    richEA richVA richPS
    (utLam (utSortTyp (λ ()) (utSuc (utVar refl))))

-- P29: All universe & literal constructors (`RLevel`, `RLZero`, `RLSuc`, `RLMax`, `RSProp`, `RSInf`, `LChar`)!
p29-universe-and-lit-roundtrip :
  (Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom RLevel ≡ Right r × quoteTermInScope richUQC [] r ≡ Right RLevel))
  × ((Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RLMax RLZero (RLSuc RLZero)) ≡ Right r × quoteTermInScope richUQC [] r ≡ Right (RLMax RLZero (RLSuc RLZero))))
  × ((Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RSort (RSProp RLZero)) ≡ Right r × quoteTermInScope richUQC [] r ≡ Right (RSort (RSProp RLZero))))
  × ((Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RSort (RSInf 0)) ≡ Right r × quoteTermInScope richUQC [] r ≡ Right (RSort (RSInf 0))))
  × (Σ[ r ∈ R.Term ] (Rebuild.unquoteWithVis richPC richUEnv richVEnv [] vAtom (RLit (LChar 'a')) ≡ Right r × quoteTermInScope richUQC [] r ≡ Right (RLit (LChar 'a')))))))
p29-universe-and-lit-roundtrip =
  unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom RLevel richEA richVA richPS utLevel
  , (unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RLMax RLZero (RLSuc RLZero)) richEA richVA richPS (utMax utZero (utSuc utZero))
  , (unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RSort (RSProp RLZero)) richEA richVA richPS (utSortProp utZero)
  , (unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RSort (RSInf 0)) richEA richVA richPS (utSortInf 0)
  , unified-roundtrip richUQC richUEnv richVEnv [] [] vAtom (RLit (LChar 'a')) richEA richVA richPS (utChar 'a'))))

-- P30: Concrete witness for `quoteTypeInScope-R05-compat` on `∀ (ℓ : Level) (A : Set ℓ) → A → A`!
private
  r05PolyId : TypeOk uEmpty
    (uPi uVis QOmega uLevelTy
      (uPi uVis QOmega (uSortTy (uSet (uVar iz)))
        (uPi uVis QOmega (uTVar iz) (uTVar (is iz)))))
    (uPiSort (uSet uZero)
      (uPiSort (uSet (uSuc (uVar iz)))
        (uPiSort (uSet (uVar (is iz))) (uSet (uVar (is (is iz)))))))
  r05PolyId =
    tokPi (sokSet lokZero)
      (sokSet (lokMax (lokSuc (lokVar refl)) (lokMax (lokVar refl) (lokVar refl))))
      tokLevel
      (tokPi (sokSet (lokSuc (lokVar refl)))
        (sokSet (lokMax (lokVar refl) (lokVar refl)))
        (tokSort (sokSet (lokVar refl)))
        (tokPi (sokSet (lokVar refl))
          (sokSet (lokVar refl))
          (tokTVar refl)
          (tokTVar refl)))

p30-r05-compat-witness :
  Σ[ qt ∈ RawType ]
    (quoteTypeInScope emptyUQuoteContext []
       (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.def (quote Level) []))
         (R.abs (primStringFromList "x")
           (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.agda-sort (R.set (R.var 0 []))))
             (R.abs (primStringFromList "x")
               (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.var 0 []))
                 (R.abs (primStringFromList "x") (R.var 1 [])))))))
     ≡ Right qt
     × (TypeSemEq qt (typeOkToRaw r05PolyId)
        × binderForRawType qt ≡ rbOther))
p30-r05-compat-witness = quoteTypeInScope-R05-compat emptyUQuoteContext [] r05PolyId refl

-- P31: Verified reconstruction boundary (`unquoteForInstall` agrees with `Rebuild.unquoteWithVis`)
-- across ordinary, parameterized, hidden-field, nested, indexed, and level-parameterized constructors!
private
  -- Construct a certified program for `progOptU` (automatically discovered!)
  certOptU : CertifiedProgram
  certOptU with certifyProgram progOptU in eq
  ... | Right cp = cp

p31-reconstruction-boundary-agrees :
  (unquoteForInstall (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) [] vAtom (RDataCon 0 0 [])
     ≡ Rebuild.unquoteWithVis (programParamCount (certProgram certOptU)) (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) [] vAtom (RDataCon 0 0 []))
  × ((unquoteForInstall (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) (vAtom ∷ []) vAtom (RDataCon 0 1 (RVar 0 ∷ []))
     ≡ Rebuild.unquoteWithVis (programParamCount (certProgram certOptU)) (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) (vAtom ∷ []) vAtom (RDataCon 0 1 (RVar 0 ∷ [])))
  × (unquoteForInstall (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) (vAtom ∷ []) vAtom (RDataCon 0 1 (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))
     ≡ Rebuild.unquoteWithVis (programParamCount (certProgram certOptU)) (backward (certProgram certOptU)) (visibilities (certProgram certOptU)) (vAtom ∷ []) vAtom (RDataCon 0 1 (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))))
p31-reconstruction-boundary-agrees =
  certified-unquoteForInstall-agrees certOptU [] vAtom (RDataCon 0 0 [])
  , certified-unquoteForInstall-agrees certOptU (vAtom ∷ []) vAtom (RDataCon 0 1 (RVar 0 ∷ []))
  , certified-unquoteForInstall-agrees certOptU (vAtom ∷ []) vAtom (RDataCon 0 1 (RDataCon 0 1 (RVar 0 ∷ []) ∷ []))

-- P32: `quoteTermInScope-RPi-sound` concrete witness on `(A : Set₂) → A → Set₁`!
p32-rpi-sound-witness :
  quoteTermInScope emptyUQuoteContext []
    (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.agda-sort (R.lit 2)))
      (R.abs (primStringFromList "_")
        (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.var 0 []))
          (R.abs (primStringFromList "_") (R.agda-sort (R.lit 1))))))
    ≡ Right
        (RPi QOmega
          (REl (RSTyp (RLSuc (RLSuc (RLSuc RLZero)))) (RSort (RSTyp (RLSuc (RLSuc RLZero)))))
          (REl (RSTyp (RLSuc (RLSuc RLZero)))
            (RPi QOmega (REl (RSTyp (RLSuc (RLSuc RLZero))) (RVar 0))
                        (REl (RSTyp (RLSuc (RLSuc RLZero))) (RSort (RSTyp (RLSuc RLZero)))))))
p32-rpi-sound-witness =
  quoteTermInScope-RPi-sound emptyUQuoteContext [] vis QOmega
    (R.agda-sort (R.lit 2))
    (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant R.quantity-ω)) (R.var 0 []))
      (R.abs (primStringFromList "_") (R.agda-sort (R.lit 1))))
    (RSTyp (RLSuc (RLSuc (RLSuc RLZero)))) (RSort (RSTyp (RLSuc (RLSuc RLZero))))
    (RSTyp (RLSuc (RLSuc RLZero)))
    (RPi QOmega (REl (RSTyp (RLSuc (RLSuc RLZero))) (RVar 0))
                (REl (RSTyp (RLSuc (RLSuc RLZero))) (RSort (RSTyp (RLSuc RLZero)))))
    refl refl

-- P33: End-to-end `quoteProgram` + `certifyProgram` + `certified-roundtrip` on `progIdU`!
private
  certIdU : CertifiedProgram
  certIdU with certifyProgram progIdU in eq
  ... | Right cp = cp

p33-certified-roundtrip-end-to-end :
  Σ[ r ∈ R.Term ]
    (unquoteForInstall (backward (certProgram certIdU)) (visibilities (certProgram certIdU)) []
       (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom vAtom))) (RLam (RLam (RLam (RVar 0)))) ≡ Right r
     × quoteTermInScope (programQuoteContext (certProgram certIdU)) [] r ≡ Right (RLam (RLam (RLam (RVar 0)))))
p33-certified-roundtrip-end-to-end =
  certified-roundtrip certIdU [] []
    (vPi hid vAtom (vPi hid vAtom (vPi vis vAtom vAtom)))
    (RLam (RLam (RLam (RVar 0))))
    (utLam (utLam (utLam (utVar refl))))

-- P34: Explicit separation of structural certification (`certifyProgram`) from Core typing (`verify`):
-- a program with coherent metadata can still be rejected by the Core kernel if its body is ill-typed!
private
  illTypedButCoherent : Program
  illTypedButCoherent =
    program
      (dependencies progIdU)
      (MkRawDefEntry "bad" QOmega (REl (RSTyp RLZero) RLevel) (RFunctionDef (RVar 99)))
      (forward progIdU)
      (backward progIdU)
      (visibilities progIdU)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope

  p34-structural-vs-typing-separation :
    (case certifyProgram illTypedButCoherent of λ { (Right _) → True ; (Left _) → False }) ≡ True
    × isLeft (verify (whole illTypedButCoherent) (metaFuel 64)) ≡ True
  p34-structural-vs-typing-separation = refl , refl

------------------------------------------------------------------------
-- NEGATIVE EXAMPLES (N13–N22)

-- N13: `quoteTermInScope` rejects `R.unknown` sort (refuses to default to `Set₀`).
n13-reject-unknown-sort :
  quoteTermInScope emptyUQuoteContext [] (R.agda-sort R.unknown)
    ≡ Left "UniverseQuotation: unknown sort (refusing to default to Set₀)"
n13-reject-unknown-sort = refl

-- N14: `quoteTermInScope` rejects `R.unknown` term.
n14-reject-unknown-term :
  quoteTermInScope emptyUQuoteContext [] R.unknown
    ≡ Left "UniverseQuotation: unknown term"
n14-reject-unknown-term = refl

-- N15: `quoteTermInScope` rejects `Level` applied to an argument.
n15-reject-level-applied :
  quoteTermInScope emptyUQuoteContext [] (R.def (quote Level) (visArg vis (R.def (quote lzero) []) ∷ []))
    ≡ Left "UniverseQuotation: Level applied to arguments"
n15-reject-level-applied = refl

-- N16: `quoteTermInScope` rejects `lzero` applied to an argument.
n16-reject-lzero-applied :
  quoteTermInScope emptyUQuoteContext [] (R.def (quote lzero) (visArg vis (R.def (quote lzero) []) ∷ []))
    ≡ Left "UniverseQuotation: lzero applied to arguments"
n16-reject-lzero-applied = refl

-- N17: `quoteTermInScope` rejects `lsuc` with 0 or 2 arguments.
n17-reject-lsuc-arity :
  quoteTermInScope emptyUQuoteContext [] (R.def (quote lsuc) [])
    ≡ Left "UniverseQuotation: lsuc expects exactly one argument"
  × quoteTermInScope emptyUQuoteContext []
      (R.def (quote lsuc) (visArg vis (R.def (quote lzero) []) ∷ visArg vis (R.def (quote lzero) []) ∷ []))
    ≡ Left "UniverseQuotation: lsuc expects exactly one argument"
n17-reject-lsuc-arity = refl , refl

-- N18: `quoteTermInScope` rejects `_⊔_` with 1 argument.
n18-reject-max-arity :
  quoteTermInScope emptyUQuoteContext [] (R.def (quote _⊔_) (visArg vis (R.def (quote lzero) []) ∷ []))
    ≡ Left "UniverseQuotation: _⊔_ expects exactly two arguments"
n18-reject-max-arity = refl

-- N19: `quoteTypeInScope` rejects a level variable used in type position.
n19-reject-level-var-as-type :
  quoteTypeInScope emptyUQuoteContext (rbLevel ∷ []) (R.var 0 [])
    ≡ Left "UniverseQuotation: level variable used in type position"
n19-reject-level-var-as-type = refl

-- N20: `quoteTypeInScope` rejects a term variable used in type position.
n20-reject-term-var-as-type :
  quoteTypeInScope emptyUQuoteContext (rbOther ∷ []) (R.var 0 [])
    ≡ Left "UniverseQuotation: term variable used in type position"
n20-reject-term-var-as-type = refl

-- N21: `quoteTypeInScope` rejects an out-of-scope type variable.
n21-reject-oob-type-var :
  quoteTypeInScope emptyUQuoteContext [] (R.var 0 [])
    ≡ Left "UniverseQuotation: out-of-scope type variable"
n21-reject-oob-type-var = refl

-- N22: `quoteTermInScope` rejects instance and irrelevant arguments in `R.pi` / `R.var`.
n22-reject-instance-and-irrelevant :
  isLeft (quoteTermInScope emptyUQuoteContext []
    (R.var 0 (R.arg (R.arg-info R.instance′ (R.modality R.relevant R.quantity-ω)) (R.def (quote lzero) []) ∷ []))) ≡ True
  × isLeft (quoteTermInScope emptyUQuoteContext []
      (R.var 0 (R.arg (R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω)) (R.def (quote lzero) []) ∷ []))) ≡ True
n22-reject-instance-and-irrelevant = refl , refl
