{-# OPTIONS --erasure #-}

-- Reflection-side visibility metadata and visibility-aware unquoting.
-- Preserves `visible` vs `hidden` binder and argument structure without
-- modifying `Agda.Core.Raw` or the Core kernel.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Builtin.String using (primStringFromList)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Reflection using (UnquoteEnv; ueDefs; ueDatas; ueCons; ueRecs; ueRecCons; ueProjs; nthMaybe; listLen; quoteQty)

module Agda.Core.Reflection.Visibility where

------------------------------------------------------------------------
-- Supported visibility subset (`visible` and `hidden` only; no `instance′`)

data Vis : Set where
  vis : Vis
  hid : Vis

toRVis : Vis → R.Visibility
toRVis vis = R.visible
toRVis hid = R.hidden

fromRVis : R.Visibility → Either String Vis
fromRVis R.visible   = Right vis
fromRVis R.hidden    = Right hid
fromRVis R.instance′ = Left "unsupported instance argument"

checkRelevance : R.Relevance → Either String ⊤
checkRelevance R.relevant   = Right tt
checkRelevance R.irrelevant = Left "unsupported irrelevant argument"

checkArgInfo : R.ArgInfo → Either String (Vis × Qty)
checkArgInfo (R.arg-info v (R.modality rel q)) = do
  v' ← fromRVis v
  _  ← checkRelevance rel
  Right (v' , quoteQty q)

unquoteQty : Qty → R.Quantity
unquoteQty Q0     = R.quantity-0
unquoteQty QOmega = R.quantity-ω

visArg : Vis → R.Term → R.Arg R.Term
visArg v = R.arg (R.arg-info (toRVis v) (R.modality R.relevant R.quantity-ω))

hArg : R.Term → R.Arg R.Term
hArg = visArg hid

placeholderArg : R.Arg R.Term
placeholderArg = R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-0)) R.unknown

placeholders : Nat → List (R.Arg R.Term)
placeholders zero    = []
placeholders (suc k) = placeholderArg ∷ placeholders k

------------------------------------------------------------------------
-- Structured visibility types (supports mixed visibility & higher-order args)

data VisType : Set where
  vAtom : VisType
  vPi   : Vis → VisType → VisType → VisType

extractVisType : R.Term → Either String VisType
extractVisType (R.pi (R.arg info dom) (R.abs _ cod)) = do
  (v , _) ← checkArgInfo info
  vDom ← extractVisType dom
  vCod ← extractVisType cod
  Right (vPi v vDom vCod)
extractVisType (R.agda-sort _) = Right vAtom
extractVisType (R.var _ _)     = Right vAtom
extractVisType (R.def _ _)     = Right vAtom
extractVisType (R.con _ _)     = Right vAtom
extractVisType (R.lit _)       = Right vAtom
extractVisType _               = Left "unsupported term in visibility type"

extractVisCtx : List (R.Arg R.Term) → Either String (List VisType)
extractVisCtx [] = Right []
extractVisCtx (R.arg info t ∷ rest) = do
  _ ← checkArgInfo info
  vt ← extractVisType t
  vts ← extractVisCtx rest
  Right (vt ∷ vts)

------------------------------------------------------------------------
-- Per-program reflection-side visibility table

record VisEnv : Set where
  constructor MkVisEnv
  field
    veDefs     : List VisType
    veDataPars : List (List Vis)
    veDataIxs  : List (List Vis)
    veCons     : List (List (List (Vis × VisType)))
    veRecPars  : List (List Vis)
    veRecCons  : List (List (Vis × VisType))
open VisEnv public

emptyVisEnv : VisEnv
emptyVisEnv = MkVisEnv [] [] [] [] [] []

------------------------------------------------------------------------
-- Visibility-aware unquoting (`RawTerm` → `R.Term`)

-- Quoted constructors include erased parameter slots. The zero-prefix mode
-- supplies just the fields for callers that handle parameters separately.
module Rebuild (prefix : Nat → Nat) where
  mutual
    unquoteArgsWithVis : UnquoteEnv → VisEnv → List VisType → List Vis → List RawTerm
                       → Either String (List (R.Arg R.Term))
    unquoteArgsWithVis _ _ _ [] [] = Right []
    unquoteArgsWithVis uEnv vEnv ctx (v ∷ vs) (a ∷ as) = do
      ra  ← unquoteWithVis uEnv vEnv ctx vAtom a
      ras ← unquoteArgsWithVis uEnv vEnv ctx vs as
      Right (visArg v ra ∷ ras)
    unquoteArgsWithVis _ _ _ (_ ∷ _) [] = Left "MetaAgda.unquoteWithVis: missing argument"
    unquoteArgsWithVis _ _ _ [] (_ ∷ _) = Left "MetaAgda.unquoteWithVis: excess argument"

    unquoteFieldArgsWithVis : UnquoteEnv → VisEnv → List VisType → List (Vis × VisType) → List RawTerm
                            → Either String (List (R.Arg R.Term))
    unquoteFieldArgsWithVis _ _ _ [] [] = Right []
    unquoteFieldArgsWithVis uEnv vEnv ctx ((v , vt) ∷ vs) (a ∷ as) = do
      ra  ← unquoteWithVis uEnv vEnv ctx vt a
      ras ← unquoteFieldArgsWithVis uEnv vEnv ctx vs as
      Right (visArg v ra ∷ ras)
    unquoteFieldArgsWithVis _ _ _ (_ ∷ _) [] = Left "MetaAgda.unquoteWithVis: missing field argument"
    unquoteFieldArgsWithVis _ _ _ [] (_ ∷ _) = Left "MetaAgda.unquoteWithVis: excess field argument"

    -- Unquote a neutral spine (`RVar`, `RDef`, `RProj`, `RApp`), tracking the remaining `VisType`.
    unquoteSpine : UnquoteEnv → VisEnv → List VisType → RawTerm
                 → Either String (R.Term × VisType)
    unquoteSpine _ _ ctx (RVar i) with nthMaybe i ctx
    ... | Just vt = Right (R.var i [] , vt)
    ... | Nothing = Left "MetaAgda.unquoteWithVis: unbound variable in visibility context"
    unquoteSpine uEnv vEnv _ (RDef i) with nthMaybe i (ueDefs uEnv) | nthMaybe i (veDefs vEnv)
    ... | Just nm | Just vt = Right (R.def nm [] , vt)
    ... | Nothing | _       = Left "MetaAgda.unquoteWithVis: unknown def index"
    ... | _       | Nothing = Left "MetaAgda.unquoteWithVis: missing def visibility"
    unquoteSpine uEnv vEnv ctx (RProj i t j)
      with (nthMaybe i (ueProjs uEnv) >>= nthMaybe j) | (nthMaybe i (veRecCons vEnv) >>= nthMaybe j)
    ... | Just f  | Just (_ , vt) = (λ u → R.def f (visArg vis u ∷ []) , vt) <$> unquoteWithVis uEnv vEnv ctx vAtom t
    ... | Nothing | _             = Left "MetaAgda.unquoteWithVis: unknown record projection"
    ... | _       | Nothing       = Left "MetaAgda.unquoteWithVis: missing record projection visibility"
    unquoteSpine uEnv vEnv ctx (RApp f a) = do
      (rf , vt) ← unquoteSpine uEnv vEnv ctx f
      case vt of λ where
        (vPi v dom cod) → do
          ra ← unquoteWithVis uEnv vEnv ctx dom a
          case rf of λ where
            (R.var x args) → Right (R.var x (args ++ (visArg v ra ∷ [])) , cod)
            (R.def n args) → Right (R.def n (args ++ (visArg v ra ∷ [])) , cod)
            _              → Left "MetaAgda.unquoteWithVis: non-neutral RApp head"
        vAtom → Left "MetaAgda.unquoteWithVis: application to non-function visibility type"
    unquoteSpine _ _ _ _ = Left "MetaAgda.unquoteWithVis: non-neutral spine head"

    unquoteWithVis : UnquoteEnv → VisEnv → List VisType → VisType → RawTerm
                   → Either String R.Term
    unquoteWithVis uEnv vEnv ctx _ t@(RVar _)      = fst <$> unquoteSpine uEnv vEnv ctx t
    unquoteWithVis uEnv vEnv ctx _ t@(RDef _)      = fst <$> unquoteSpine uEnv vEnv ctx t
    unquoteWithVis uEnv vEnv ctx _ t@(RProj _ _ _) = fst <$> unquoteSpine uEnv vEnv ctx t
    unquoteWithVis uEnv vEnv ctx _ t@(RApp _ _)    = fst <$> unquoteSpine uEnv vEnv ctx t
    unquoteWithVis uEnv vEnv ctx _ (RData d ps is)
      with nthMaybe d (ueDatas uEnv) | nthMaybe d (veDataPars vEnv) | nthMaybe d (veDataIxs vEnv)
    ... | Just nm | Just pvs | Just ivs = do
          params  ← unquoteArgsWithVis uEnv vEnv ctx pvs ps
          indices ← unquoteArgsWithVis uEnv vEnv ctx ivs is
          Right (R.def nm (params ++ indices))
    ... | Nothing | _ | _ = Left "MetaAgda.unquoteWithVis: unknown data index"
    ... | _       | _ | _ = Left "MetaAgda.unquoteWithVis: missing data visibility"
    unquoteWithVis uEnv vEnv ctx _ (RDataCon d c args)
      with (nthMaybe d (ueCons uEnv) >>= nthMaybe c) | (nthMaybe d (veCons vEnv) >>= nthMaybe c)
    ... | Just nm | Just fvs = (λ fields → R.con nm (placeholders (prefix d) ++ fields)) <$> unquoteFieldArgsWithVis uEnv vEnv ctx fvs args
    ... | Nothing | _        = Left "MetaAgda.unquoteWithVis: unknown con index"
    ... | _       | Nothing  = Left "MetaAgda.unquoteWithVis: missing con visibility"
    unquoteWithVis uEnv vEnv ctx _ (RRec i ps)
      with nthMaybe i (ueRecs uEnv) | nthMaybe i (veRecPars vEnv)
    ... | Just recName | Just pvs = R.def recName <$> unquoteArgsWithVis uEnv vEnv ctx pvs ps
    ... | Nothing      | _        = Left "MetaAgda.unquoteWithVis: unknown record"
    ... | _            | Nothing  = Left "MetaAgda.unquoteWithVis: missing record visibility"
    unquoteWithVis uEnv vEnv ctx _ (RRecCon i args)
      with nthMaybe i (ueRecCons uEnv) | nthMaybe i (veRecCons vEnv)
    ... | Just c  | Just fvs = R.con c <$> unquoteFieldArgsWithVis uEnv vEnv ctx fvs args
    ... | Nothing | _        = Left "MetaAgda.unquoteWithVis: unknown record constructor"
    ... | _       | Nothing  = Left "MetaAgda.unquoteWithVis: missing record constructor visibility"
    unquoteWithVis uEnv vEnv ctx expected (RAnn t@(RRecCon i _) (REl (RSTyp RLZero) (RRec j []))) =
      if i == j then unquoteWithVis uEnv vEnv ctx expected t else Left "mismatched record annotation"
    unquoteWithVis uEnv vEnv ctx (vPi v dom cod) (RLam body) =
      (λ b → R.lam (toRVis v) (R.abs (primStringFromList "x") b)) <$> unquoteWithVis uEnv vEnv (dom ∷ ctx) cod body
    unquoteWithVis _ _ _ vAtom (RLam _) =
      Left "MetaAgda.unquoteWithVis: lambda against non-function visibility type"
    unquoteWithVis uEnv vEnv ctx (vPi v domVt codVt) (RPi q (REl _ dom) (REl _ cod)) = do
      rDom ← unquoteWithVis uEnv vEnv ctx vAtom dom
      rCod ← unquoteWithVis uEnv vEnv (domVt ∷ ctx) codVt cod
      Right (R.pi (R.arg (R.arg-info (toRVis v) (R.modality R.relevant (unquoteQty q))) rDom)
                  (R.abs (primStringFromList "_") rCod))
    unquoteWithVis uEnv vEnv ctx vAtom (RPi q (REl _ dom) (REl _ cod)) = do
      rDom ← unquoteWithVis uEnv vEnv ctx vAtom dom
      rCod ← unquoteWithVis uEnv vEnv (vAtom ∷ ctx) vAtom cod
      Right (R.pi (R.arg (R.arg-info R.visible (R.modality R.relevant (unquoteQty q))) rDom)
                  (R.abs (primStringFromList "_") rCod))
    unquoteWithVis _ _ _ _ RLevel = Right (R.def (quote Level) [])
    unquoteWithVis _ _ _ _ RLZero = Right (R.def (quote lzero) [])
    unquoteWithVis uEnv vEnv ctx _ (RLSuc l) =
      (λ rl → R.def (quote lsuc) (visArg vis rl ∷ [])) <$> unquoteWithVis uEnv vEnv ctx vAtom l
    unquoteWithVis uEnv vEnv ctx _ (RLMax a b) =
      (λ ra rb → R.def (quote _⊔_) (visArg vis ra ∷ visArg vis rb ∷ []))
        <$> unquoteWithVis uEnv vEnv ctx vAtom a <*> unquoteWithVis uEnv vEnv ctx vAtom b
    unquoteWithVis _ _ _ _ (RSort (RSTyp RLZero)) = Right (R.agda-sort (R.lit zero))
    unquoteWithVis uEnv vEnv ctx _ (RSort (RSTyp l)) =
      (λ rl → R.agda-sort (R.set rl)) <$> unquoteWithVis uEnv vEnv ctx vAtom l
    unquoteWithVis uEnv vEnv ctx _ (RSort (RSProp l)) =
      (λ rl → R.agda-sort (R.prop rl)) <$> unquoteWithVis uEnv vEnv ctx vAtom l
    unquoteWithVis _ _ _ _ (RSort (RSInf n))      = Right (R.agda-sort (R.inf n))
    unquoteWithVis _ _ _ _ (RLit (LChar c))       = Right (R.lit (R.char c))
    unquoteWithVis _ _ _ _ (RLit (LString s))     = Right (R.lit (R.string (primStringFromList s)))
    unquoteWithVis _ _ _ _ _                      = Left "MetaAgda.unquoteWithVis: unsupported RawTerm constructor"

open Rebuild (λ _ → zero) public

-- Parameter-count oracle derived from `VisEnv` for `unquoteForInstall`.
installParamCount : VisEnv → Nat → Nat
installParamCount vEnv d with nthMaybe d (veDataPars vEnv)
... | Just ps = listLen ps
... | Nothing = zero

-- Native positional hidden arguments fill parameter slots first. Supply
-- the same erased prefix as quotation so hidden fields keep their positions.
unquoteForInstall : UnquoteEnv → VisEnv → List VisType → VisType → RawTerm
                  → Either String R.Term
unquoteForInstall inv vEnv = Rebuild.unquoteWithVis (installParamCount vEnv) inv vEnv
