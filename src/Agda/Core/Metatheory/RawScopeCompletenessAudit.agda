{-# OPTIONS --erasure #-}

-- | Mechanized audit for `RawScopeCompleteness` (C02 Section 16).
--
-- Exercises `recognizeRawSignatureScoped`, `recognized-raw-scope-complete`,
-- `scopeCheckSignature-complete`, and scope rejection across:
--   - 20 positive raw signatures (empty, axiom, constants, identity, polymorphic
--     identity, const, compose, let, annotation, universe levels, primitives,
--     Bool, Nat, Option, Pair, Vec-like indexed data, Fin-like indexed data,
--     records + projections, case + absurd branch, multi-def chain),
--   - 15 negative out-of-scope raw signatures (OOB local var, OOB def, OOB data,
--     OOB con, OOB rec, OOB proj, OOB in type, OOB in lam, OOB in let, OOB in Pi,
--     OOB in data par, OOB in con field, OOB in rec field, missing branch, wrong
--     branch constructor order).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
module Agda.Core.Metatheory.RawScopeCompletenessAudit where

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.RawScopeCompleteness

private
  set0 : RawType
  set0 = REl (RSTyp RLZero) (RSort (RSTyp RLZero))

  tySet0 : RawTerm → RawType
  tySet0 t = REl (RSTyp RLZero) t

  tyW64 : RawType
  tyW64 = tySet0 (RPrimTy PTWord64)

  @0 checkPos : (rs : RawSignature) →
    (h : Σ[ s ∈ RawSignatureScoped rs ] (recognizeRawSignatureScoped rs ≡ Just s)) →
    Σ[ sig ∈ Signature {{SC.buildGlobals rs}} ] (SC.Scoped.scopeCheckSignature rs ≡ Right sig)
  checkPos rs (s , _) = scopeCheckSignature-complete rs s

  @0 isLeft : ∀ {A B : Set} → Either A B → Set
  isLeft (Left  _) = ⊤
  isLeft (Right _) = ⊥

------------------------------------------------------------------------
-- POSITIVE EXAMPLES (P01–P20)

-- P01: Empty raw signature
rs-empty : RawSignature
rs-empty = MkRawSignature [] [] []

@0 pos01-empty : Σ[ sig ∈ Signature {{SC.buildGlobals rs-empty}} ] (SC.Scoped.scopeCheckSignature rs-empty ≡ Right sig)
pos01-empty = checkPos rs-empty (_ , refl)

-- P02: Single axiom
rs-axiom : RawSignature
rs-axiom = MkRawSignature (MkRawDefEntry "A" QOmega set0 RAxiomDef ∷ []) [] []

@0 pos02-axiom : Σ[ sig ∈ Signature {{SC.buildGlobals rs-axiom}} ] (SC.Scoped.scopeCheckSignature rs-axiom ≡ Right sig)
pos02-axiom = checkPos rs-axiom (_ , refl)

-- P03: Constant Word64 literal
rs-constW64 : RawSignature
rs-constW64 = MkRawSignature (MkRawDefEntry "c" QOmega tyW64 (RFunctionDef (RLit (LWord64 42))) ∷ []) [] []

@0 pos03-constW64 : Σ[ sig ∈ Signature {{SC.buildGlobals rs-constW64}} ] (SC.Scoped.scopeCheckSignature rs-constW64 ≡ Right sig)
pos03-constW64 = checkPos rs-constW64 (_ , refl)

-- P04: Monomorphic identity
rs-id : RawSignature
rs-id = MkRawSignature
  (MkRawDefEntry "id" QOmega (tySet0 (RPi QOmega tyW64 tyW64)) (RFunctionDef (RLam (RVar 0))) ∷ [])
  [] []

@0 pos04-id : Σ[ sig ∈ Signature {{SC.buildGlobals rs-id}} ] (SC.Scoped.scopeCheckSignature rs-id ≡ Right sig)
pos04-id = checkPos rs-id (_ , refl)

-- P05: Polymorphic identity
rs-polyId : RawSignature
rs-polyId = MkRawSignature
  (MkRawDefEntry "pid" QOmega
    (REl (RSTyp (RLSuc RLZero)) (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 0)) (tySet0 (RVar 1))))))
    (RFunctionDef (RLam (RLam (RVar 0)))) ∷ [])
  [] []

@0 pos05-polyId : Σ[ sig ∈ Signature {{SC.buildGlobals rs-polyId}} ] (SC.Scoped.scopeCheckSignature rs-polyId ≡ Right sig)
pos05-polyId = checkPos rs-polyId (_ , refl)

-- P06: Polymorphic const
rs-const : RawSignature
rs-const = MkRawSignature
  (MkRawDefEntry "const" QOmega
    (REl (RSTyp (RLSuc RLZero))
      (RPi QOmega set0 (tySet0 (RPi QOmega set0 (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RPi QOmega (tySet0 (RVar 1)) (tySet0 (RVar 3))))))))))
    (RFunctionDef (RLam (RLam (RLam (RLam (RVar 1)))))) ∷ [])
  [] []

@0 pos06-const : Σ[ sig ∈ Signature {{SC.buildGlobals rs-const}} ] (SC.Scoped.scopeCheckSignature rs-const ≡ Right sig)
pos06-const = checkPos rs-const (_ , refl)

-- P07: Polymorphic compose (application under 6 binders)
rs-compose : RawSignature
rs-compose = MkRawSignature
  (MkRawDefEntry "comp" QOmega
    (REl (RSTyp (RLSuc RLZero)) (RPi QOmega set0 set0))
    (RFunctionDef (RLam (RLam (RLam (RLam (RLam (RLam (RApp (RVar 2) (RApp (RVar 1) (RVar 0)))))))))) ∷ [])
  [] []

@0 pos07-compose : Σ[ sig ∈ Signature {{SC.buildGlobals rs-compose}} ] (SC.Scoped.scopeCheckSignature rs-compose ≡ Right sig)
pos07-compose = checkPos rs-compose (_ , refl)

-- P08: Let-binding expression
rs-let : RawSignature
rs-let = MkRawSignature
  (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RLet (RLit (LWord64 7)) (RVar 0))) ∷ [])
  [] []

@0 pos08-let : Σ[ sig ∈ Signature {{SC.buildGlobals rs-let}} ] (SC.Scoped.scopeCheckSignature rs-let ≡ Right sig)
pos08-let = checkPos rs-let (_ , refl)

-- P09: Type annotation expression
rs-ann : RawSignature
rs-ann = MkRawSignature
  (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RAnn (RLit (LWord64 1)) tyW64)) ∷ [])
  [] []

@0 pos09-ann : Σ[ sig ∈ Signature {{SC.buildGlobals rs-ann}} ] (SC.Scoped.scopeCheckSignature rs-ann ≡ Right sig)
pos09-ann = checkPos rs-ann (_ , refl)

-- P10: Universe levels (`Level`, `lzero`, `lsuc`, `lmax`, `Set ℓ`, `Prop ℓ`)
rs-univ : RawSignature
rs-univ = MkRawSignature
  (MkRawDefEntry "u" QOmega
    (REl (RSInf 0) (RPi QOmega (REl (RSTyp RLZero) RLevel)
      (REl (RSTyp (RLSuc (RLMax (RVar 0) (RLSuc RLZero)))) (RSort (RSTyp (RVar 0))))))
    (RFunctionDef (RLam (RSort (RSProp (RVar 0))))) ∷ [])
  [] []

@0 pos10-univ : Σ[ sig ∈ Signature {{SC.buildGlobals rs-univ}} ] (SC.Scoped.scopeCheckSignature rs-univ ≡ Right sig)
pos10-univ = checkPos rs-univ (_ , refl)

-- P11: Primitive types & literals (`PTString`, `PTChar`, `PTFloat`)
rs-prims : RawSignature
rs-prims = MkRawSignature
  (MkRawDefEntry "s" QOmega (tySet0 (RPrimTy PTString)) (RFunctionDef (RLit (LString "hi"))) ∷
   MkRawDefEntry "ch" QOmega (tySet0 (RPrimTy PTChar)) (RFunctionDef (RLit (LChar 'a'))) ∷
   MkRawDefEntry "fl" QOmega (tySet0 (RPrimTy PTFloat)) (RFunctionDef (RLit (LFloat "1.0"))) ∷ [])
  [] []

@0 pos11-prims : Σ[ sig ∈ Signature {{SC.buildGlobals rs-prims}} ] (SC.Scoped.scopeCheckSignature rs-prims ≡ Right sig)
pos11-prims = checkPos rs-prims (_ , refl)

-- P12: `Bool` datatype
rs-bool : RawSignature
rs-bool = MkRawSignature []
  (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
    (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ [])
  []

@0 pos12-bool : Σ[ sig ∈ Signature {{SC.buildGlobals rs-bool}} ] (SC.Scoped.scopeCheckSignature rs-bool ≡ Right sig)
pos12-bool = checkPos rs-bool (_ , refl)

-- P13: Recursive `Nat` datatype
rs-nat : RawSignature
rs-nat = MkRawSignature []
  (MkRawDataEntry "Nat" (RSTyp RLZero) [] []
    (MkRawConEntry "zero" [] [] ∷
     MkRawConEntry "suc" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) [] ∷ []) ∷ [])
  []

@0 pos13-nat : Σ[ sig ∈ Signature {{SC.buildGlobals rs-nat}} ] (SC.Scoped.scopeCheckSignature rs-nat ≡ Right sig)
pos13-nat = checkPos rs-nat (_ , refl)

-- P14: Parameterized `Option` datatype
rs-option : RawSignature
rs-option = MkRawSignature []
  (MkRawDataEntry "Option" (RSTyp RLZero) ((QOmega , set0) ∷ []) []
    (MkRawConEntry "none" [] [] ∷
     MkRawConEntry "some" ((QOmega , tySet0 (RVar 0)) ∷ []) [] ∷ []) ∷ [])
  []

@0 pos14-option : Σ[ sig ∈ Signature {{SC.buildGlobals rs-option}} ] (SC.Scoped.scopeCheckSignature rs-option ≡ Right sig)
pos14-option = checkPos rs-option (_ , refl)

-- P15: Multi-parameter `Pair` datatype
rs-pair : RawSignature
rs-pair = MkRawSignature []
  (MkRawDataEntry "Pair" (RSTyp RLZero) ((QOmega , set0) ∷ (QOmega , set0) ∷ []) []
    (MkRawConEntry "pair" ((QOmega , tySet0 (RVar 1)) ∷ (QOmega , tySet0 (RVar 1)) ∷ []) [] ∷ []) ∷ [])
  []

@0 pos15-pair : Σ[ sig ∈ Signature {{SC.buildGlobals rs-pair}} ] (SC.Scoped.scopeCheckSignature rs-pair ≡ Right sig)
pos15-pair = checkPos rs-pair (_ , refl)

-- P16: Indexed `Vec`-like datatype (parameter + Nat index)
rs-vec : RawSignature
rs-vec = MkRawSignature []
  (MkRawDataEntry "Nat" (RSTyp RLZero) [] []
    (MkRawConEntry "zero" [] [] ∷
     MkRawConEntry "suc" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) [] ∷ []) ∷
   MkRawDataEntry "Vec" (RSTyp RLZero) ((QOmega , set0) ∷ []) ((QOmega , tySet0 (RData 0 [] [])) ∷ [])
    (MkRawConEntry "vnil" [] (RDataCon 0 0 [] ∷ []) ∷
     MkRawConEntry "vcons"
       ((QOmega , tySet0 (RData 0 [] [])) ∷
        (QOmega , tySet0 (RVar 1)) ∷
        (QOmega , tySet0 (RData 1 (RVar 2 ∷ []) (RVar 1 ∷ []))) ∷ [])
       (RDataCon 0 1 (RVar 2 ∷ []) ∷ []) ∷ []) ∷ [])
  []

@0 pos16-vec : Σ[ sig ∈ Signature {{SC.buildGlobals rs-vec}} ] (SC.Scoped.scopeCheckSignature rs-vec ≡ Right sig)
pos16-vec = checkPos rs-vec (_ , refl)

-- P17: Indexed `Fin`-like datatype
rs-fin : RawSignature
rs-fin = MkRawSignature []
  (MkRawDataEntry "Nat" (RSTyp RLZero) [] []
    (MkRawConEntry "zero" [] [] ∷
     MkRawConEntry "suc" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) [] ∷ []) ∷
   MkRawDataEntry "Fin" (RSTyp RLZero) [] ((QOmega , tySet0 (RData 0 [] [])) ∷ [])
    (MkRawConEntry "fzero" ((QOmega , tySet0 (RData 0 [] [])) ∷ []) (RDataCon 0 1 (RVar 0 ∷ []) ∷ []) ∷
     MkRawConEntry "fsuc" ((QOmega , tySet0 (RData 0 [] [])) ∷ (QOmega , tySet0 (RData 1 [] (RVar 0 ∷ []))) ∷ [])
       (RDataCon 0 1 (RVar 1 ∷ []) ∷ []) ∷ []) ∷ [])
  []

@0 pos17-fin : Σ[ sig ∈ Signature {{SC.buildGlobals rs-fin}} ] (SC.Scoped.scopeCheckSignature rs-fin ≡ Right sig)
pos17-fin = checkPos rs-fin (_ , refl)

-- P18: Record + constructor + projection
rs-rec : RawSignature
rs-rec = MkRawSignature
  (MkRawDefEntry "mk" QOmega (tySet0 (RRec 0 [])) (RFunctionDef (RRecCon 0 (RLit (LWord64 1) ∷ []))) ∷
   MkRawDefEntry "get" QOmega (tySet0 (RPi QOmega (tySet0 (RRec 0 [])) tyW64))
     (RFunctionDef (RLam (RProj 0 (RVar 0) 0))) ∷ [])
  []
  (MkRawRecEntry "Box" (RSTyp RLZero) True False [] ((QOmega , tyW64) ∷ []) ∷ [])

@0 pos18-rec : Σ[ sig ∈ Signature {{SC.buildGlobals rs-rec}} ] (SC.Scoped.scopeCheckSignature rs-rec ≡ Right sig)
pos18-rec = checkPos rs-rec (_ , refl)

-- P19: Case expression with normal branch + absurd branch
rs-case : RawSignature
rs-case = MkRawSignature
  (MkRawDefEntry "not" QOmega (tySet0 (RPi QOmega (tySet0 (RData 0 [] [])) (tySet0 (RData 0 [] []))))
    (RFunctionDef (RLam (RCase 0 (RVar 0)
      (RBBranch 0 (RDataCon 0 1 []) ∷ RBAbsurd 1 ∷ [])
      (tySet0 (RData 0 [] []))))) ∷ [])
  (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
    (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ [])
  []

@0 pos19-case : Σ[ sig ∈ Signature {{SC.buildGlobals rs-case}} ] (SC.Scoped.scopeCheckSignature rs-case ≡ Right sig)
pos19-case = checkPos rs-case (_ , refl)

-- P20: Multi-definition chain (`a` → `b` → `c`)
rs-chain : RawSignature
rs-chain = MkRawSignature
  (MkRawDefEntry "a" QOmega tyW64 (RFunctionDef (RLit (LWord64 1))) ∷
   MkRawDefEntry "b" QOmega tyW64 (RFunctionDef (RDef 0)) ∷
   MkRawDefEntry "c" QOmega tyW64 (RFunctionDef (RDef 1)) ∷ [])
  [] []

@0 pos20-chain : Σ[ sig ∈ Signature {{SC.buildGlobals rs-chain}} ] (SC.Scoped.scopeCheckSignature rs-chain ≡ Right sig)
pos20-chain = checkPos rs-chain (_ , refl)

------------------------------------------------------------------------
-- NEGATIVE EXAMPLES (N01–N15): Permanent scope rejection!

opaque
  unfolding ScopeThings RScope
            SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
            SC.lookupList SC.lookupListR
            SC.scopeCheckNatIn SC.scopeCheckNatInGo SC.scopeCheckNatInR SC.scopeCheckNatInRGo
            SC.Scoped.ScopeCheckThings
            SC.Scoped.buildDefTab SC.Scoped.buildDataTab
            SC.Scoped.buildAllConTab SC.Scoped.buildRecTab

  -- N01: OOB local variable in empty context
  @0 neg01-oob-var-empty : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RVar 0)) ∷ []) [] []))
  neg01-oob-var-empty = tt

  -- N02: OOB local variable under 1 binder (`RVar 1` in depth 1)
  @0 neg02-oob-var-lam : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RLam (RVar 1))) ∷ []) [] []))
  neg02-oob-var-lam = tt

  -- N03: OOB global definition (`RDef 5` when 1 def exists)
  @0 neg03-oob-def : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RDef 5)) ∷ []) [] []))
  neg03-oob-def = tt

  -- N04: OOB datatype (`RData 0 [] []` when 0 datas exist)
  @0 neg04-oob-data : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega set0 (RFunctionDef (RData 0 [] [])) ∷ []) [] []))
  neg04-oob-data = tt

  -- N05: OOB constructor (`RDataCon 0 2 []` on 2-con `Bool`)
  @0 neg05-oob-con : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega (tySet0 (RData 0 [] [])) (RFunctionDef (RDataCon 0 2 [])) ∷ [])
      (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
        (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ []) []))
  neg05-oob-con = tt

  -- N06: OOB record (`RRec 0 []` when 0 records exist)
  @0 neg06-oob-rec : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega set0 (RFunctionDef (RRec 0 [])) ∷ []) [] []))
  neg06-oob-rec = tt

  -- N07: OOB projection (`RProj 0 (RVar 0) 3` on 1-field record)
  @0 neg07-oob-proj : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature
      (MkRawDefEntry "g" QOmega (tySet0 (RPi QOmega (tySet0 (RRec 0 [])) tyW64))
        (RFunctionDef (RLam (RProj 0 (RVar 0) 3))) ∷ [])
      []
      (MkRawRecEntry "Box" (RSTyp RLZero) True False [] ((QOmega , tyW64) ∷ []) ∷ [])))
  neg07-oob-proj = tt

  -- N08: OOB variable in definition type
  @0 neg08-oob-in-type : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega (tySet0 (RVar 0)) RAxiomDef ∷ []) [] []))
  neg08-oob-in-type = tt

  -- N09: OOB variable in `RLet` body
  @0 neg09-oob-in-let : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega tyW64 (RFunctionDef (RLet (RLit (LWord64 1)) (RVar 2))) ∷ []) [] []))
  neg09-oob-in-let = tt

  -- N10: OOB variable in `RPi` codomain
  @0 neg10-oob-in-pi : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature (MkRawDefEntry "f" QOmega (tySet0 (RPi QOmega tyW64 (tySet0 (RVar 1)))) RAxiomDef ∷ []) [] []))
  neg10-oob-in-pi = tt

  -- N11: OOB variable in datatype parameter telescope
  @0 neg11-oob-data-par : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature [] (MkRawDataEntry "D" (RSTyp RLZero) ((QOmega , tySet0 (RVar 0)) ∷ []) [] [] ∷ []) []))
  neg11-oob-data-par = tt

  -- N12: OOB variable in constructor field telescope
  @0 neg12-oob-con-field : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature []
      (MkRawDataEntry "D" (RSTyp RLZero) [] []
        (MkRawConEntry "c" ((QOmega , tySet0 (RVar 0)) ∷ []) [] ∷ []) ∷ []) []))
  neg12-oob-con-field = tt

  -- N13: OOB variable in record field telescope
  @0 neg13-oob-rec-field : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature [] []
      (MkRawRecEntry "R" (RSTyp RLZero) True False [] ((QOmega , tySet0 (RVar 0)) ∷ []) ∷ [])))
  neg13-oob-rec-field = tt

  -- N14: Wrong branch count in `RCase` (only 1 branch for 2-constructor `Bool`)
  @0 neg14-case-missing-branch : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature
      (MkRawDefEntry "f" QOmega (tySet0 (RPi QOmega (tySet0 (RData 0 [] [])) (tySet0 (RData 0 [] []))))
        (RFunctionDef (RLam (RCase 0 (RVar 0) (RBBranch 0 (RDataCon 0 0 []) ∷ []) (tySet0 (RData 0 [] []))))) ∷ [])
      (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
        (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ []) []))
  neg14-case-missing-branch = tt

  -- N15: Swapped branch constructor order in `RCase` (con 1 before con 0)
  @0 neg15-case-wrong-order : isLeft (SC.Scoped.scopeCheckSignature
    (MkRawSignature
      (MkRawDefEntry "f" QOmega (tySet0 (RPi QOmega (tySet0 (RData 0 [] [])) (tySet0 (RData 0 [] []))))
        (RFunctionDef (RLam (RCase 0 (RVar 0)
          (RBBranch 1 (RDataCon 0 0 []) ∷ RBBranch 0 (RDataCon 0 1 []) ∷ [])
          (tySet0 (RData 0 [] []))))) ∷ [])
      (MkRawDataEntry "Bool" (RSTyp RLZero) [] []
        (MkRawConEntry "true" [] [] ∷ MkRawConEntry "false" [] [] ∷ []) ∷ []) []))
  neg15-case-wrong-order = tt
