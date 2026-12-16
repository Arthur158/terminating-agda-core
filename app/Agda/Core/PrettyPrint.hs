
module Agda.Core.PrettyPrint (NameMap(..), prettyCore) where


import Scope.In (Index(..))
import Agda.Core.Name (Qty(..))
import Agda.Core.Syntax.Term        qualified as Core
import Agda.Core.Syntax.Context     qualified as Core
import  Agda.Core.Syntax.Signature  qualified as Core
import GHC.Natural (Natural)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map (lookup)
import Agda.Utils.Maybe (fromMaybe)
import Agda.Core.UtilsH (indexToNat)
import Agda.Utils.List2 (toList1)
import Agda.Utils.Impossible (__IMPOSSIBLE__)

data AboveCoreTerm =
    Something
  | IsForall
  | IsLeftApp
  | IsRightApp
  | IsLambda Natural

data NameMap = NameMap {
  nameDefs      :: Map Natural String,
  nameData      :: Map Natural String,
  nameRecs      :: Map Natural String,
  nameCons      :: Map (Natural, Natural) String,
  nameRecFields :: Map (Natural, Natural) String
}
class PrettyCore a where
  prettyCore :: NameMap -> a -> String



printDef :: NameMap -> Index -> String
printDef m n = let k = indexToNat n in fromMaybe ("F" <> show k) (Map.lookup k (nameDefs m))
printNameData :: NameMap -> Index -> String
printNameData m d = let k = indexToNat d in fromMaybe ("D" <> show k) (Map.lookup k (nameData m))
printNameRec :: NameMap -> Index -> String 
printNameRec m rn = let k = indexToNat rn in fromMaybe ("R" <> show k) (Map.lookup k (nameRecs m))
printNameCon :: NameMap -> Index -> Index -> String
printNameCon m d c = let k = (indexToNat d, indexToNat c) in fromMaybe ("C" <> show k) (Map.lookup k (nameCons m))
printNameRecField :: NameMap -> Index -> Index -> String
printNameRecField m rn f = let k = (indexToNat rn, indexToNat f) in fromMaybe ("field" <> show (indexToNat f)) (Map.lookup k (nameRecFields m))

requiresParentheses :: AboveCoreTerm -> Core.Term -> Bool
requiresParentheses Something    _ = False
requiresParentheses IsForall     _ = False
requiresParentheses (IsLambda n) _ = False
requiresParentheses _ (Core.TVar _)   = False
requiresParentheses _ (Core.TDef _)   = False
requiresParentheses _ (Core.TSort _)  = False
requiresParentheses _ Core.TLevel     = False
requiresParentheses _ Core.TLZero     = False
requiresParentheses _ (Core.TPrimTy _) = False
requiresParentheses _ (Core.TLit _)   = False
requiresParentheses _ (Core.TAnn {})  = False
requiresParentheses _ (Core.TCase {}) = False
requiresParentheses IsLeftApp    _ = True
requiresParentheses IsRightApp   _ = True

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.Term where
-- should use a Reader Monad for the Map
-- should return a Doc instead of a String
  prettyCore :: NameMap -> Core.Term -> String
  prettyCore ma = prettyCoreTermAux ma Something

prettyCoreTermAux :: NameMap -> AboveCoreTerm -> Core.Term -> String
prettyCoreTermAux m IsRightApp term = -- to avoid parenthesis
  if requiresParentheses IsRightApp term then
    "(" <> prettyCoreTermAux m Something term <> ")"
  else
    prettyCoreTermAux m Something term
prettyCoreTermAux m IsLeftApp (Core.TApp u v) =
  prettyCoreTermAux m IsLeftApp u <> " • " <> prettyCoreTermAux m IsRightApp v
prettyCoreTermAux m IsLeftApp term = -- to avoid parenthesis
    if requiresParentheses IsLeftApp term then
    "(" <> prettyCoreTermAux m Something term <> ")"
  else
    prettyCoreTermAux m Something term
prettyCoreTermAux m Something term =
  case term of
    Core.TVar n -> show $ indexToNat n
    Core.TSort s -> prettyCore m s
    Core.TLevel -> "Level"
    Core.TLZero -> "lzero"
    Core.TLSuc u -> "lsuc " <> prettyCoreTermAux m IsRightApp u
    Core.TLMax u v -> "(" <> prettyCore m u <> " ⊔ " <> prettyCore m v <> ")"
    Core.TPrimTy pt -> show pt
    Core.TLit lit -> show lit
    Core.TDef n -> printDef m n
    Core.TPi q (Core.El _ a) (Core.El _ b) -> "∀(" <> prettyQty q <> prettyCoreTermAux m Something a <> ")" <> prettyCoreTermAux m IsForall b
    Core.TLam t -> prettyCoreTermAux m (IsLambda 1) t
    Core.TApp u v -> prettyCoreTermAux m IsLeftApp u <> " • " <> prettyCoreTermAux m IsRightApp v
    Core.TDataCon d c trms -> printNameCon m d c <> "[ " <> prettyCore m trms <>"]"
    Core.TRecCon c trms -> "RecordConstructor" <> "[ " <> prettyCore m trms <>"]"
    Core.TData d pars ixs -> printNameData m d <> prettyCore m pars <> prettyCore m ixs
    Core.TRec rn pars -> printNameRec m rn <> prettyCore m pars
    Core.TProj rn trm projFunc -> prettyCore m trm <> " ." <> printNameRecField m rn projFunc <> " from record type " <> printNameRec m rn
    Core.TCase d r u bs ty -> "Case " <> printNameData m d <> " " <> prettyCore m u <> " of " <> prettyCoreBranches m d bs <> " : " <> prettyCore m ty
    Core.TLet u v -> "(let " <> prettyCore m u <> " in " <> prettyCore m v <> ")"
    Core.TAnn u ty -> "(" <> prettyCore m u <> " : " <> prettyCore m ty <> ")"
prettyCoreTermAux m IsForall term = -- when we have several ∀
    case term of
      Core.TPi q (Core.El _ a) (Core.El _ b) -> "(" <> prettyQty q <> prettyCoreTermAux m Something a <> ")" <> prettyCoreTermAux m IsForall b
      t -> "." <> prettyCoreTermAux m Something t
prettyCoreTermAux m (IsLambda n) term = -- when we have several λ
    case term of
      Core.TLam t -> prettyCoreTermAux m (IsLambda (n + 1)) t
      _ -> ("λ" <> show n <> ". ") <> prettyCoreTermAux m Something term

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.TermS where
  prettyCore :: NameMap -> Core.TermS -> String
  prettyCore m Core.TSNil = ""
  prettyCore m (Core.TSCons t ts) = prettyCoreTermAux m IsRightApp t <> " " <> prettyCore m ts

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.Sort where
  prettyCore :: NameMap -> Core.Sort -> String
  prettyCore m (Core.STyp l)     = "Set(" <> prettyCore m l <> ")"
  prettyCore m (Core.SProp l)    = "Prop(" <> prettyCore m l <> ")"
  prettyCore m (Core.SSSet l)    = "SSet(" <> prettyCore m l <> ")"
  prettyCore _ (Core.SInf n)     = "Setω" <> (if n == 0 then "" else show n)
  prettyCore _ (Core.SPropInf n) = "Propω" <> (if n == 0 then "" else show n)
  prettyCore _ (Core.SSSetInf n) = "SSetω" <> (if n == 0 then "" else show n)

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.Type where
  prettyCore :: NameMap -> Core.Type -> String
  prettyCore m (Core.El s t) = "El{" <> prettyCore m s <> "} " <> prettyCore m t

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
prettyCoreBranches :: NameMap -> Index -> Core.Branches -> String
prettyCoreBranches m d Core.BsNil = "{}"
prettyCoreBranches m d (Core.BsCons b ts) =
  "{ " <> prettyCoreBranch m d b <> " | " <> prettyCoreBranchesAux m ts <> " }"
  where prettyCoreBranchesAux :: NameMap -> Core.Branches -> String
        prettyCoreBranchesAux m0 Core.BsNil = ""
        prettyCoreBranchesAux m0 (Core.BsCons b0 ts0) =
           " | " <> prettyCoreBranch m0 d b0 <> prettyCoreBranchesAux m0 ts0

prettyCoreBranch :: NameMap -> Index -> Core.Branch -> String
prettyCoreBranch m d (Core.BBranch c _ u) = printNameCon m d c <> " => " <> prettyCore m u
prettyCoreBranch m d (Core.BAbsurd c _)   = printNameCon m d c <> " => absurd"

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
prettyQty :: Qty -> String
prettyQty Q0     = "@0 "
prettyQty QOmega = ""

instance PrettyCore Core.Telescope where
  prettyCore :: NameMap -> Core.Telescope -> String
  prettyCore m0 t0 =
    case t0 of
      Core.EmptyTel -> "[]"
      Core.ExtendTel q (Core.El _ trm0) t1 -> "[ " <> prettyQty q <> prettyCore m0 trm0 <> prettyCoreTelescopeAux m0 t1 <> " ]"
    where prettyCoreTelescopeAux :: NameMap -> Core.Telescope -> String
          prettyCoreTelescopeAux m trms =
            case trms of
              Core.EmptyTel -> ""
              Core.ExtendTel q (Core.El _ trm) t -> ", " <> prettyQty q <> prettyCore m trm <> prettyCoreTelescopeAux m t

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.Datatype where
  prettyCore :: NameMap -> Core.Datatype -> String
  prettyCore m d = "Is a datatype"

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.DataConstructor where
  prettyCore :: NameMap -> Core.DataConstructor -> String
  prettyCore m d = "Is a data constructor"

instance PrettyCore Core.Record where
  prettyCore :: NameMap -> Core.Record -> String
  prettyCore _ _ = "Is a record"

{- ───────────────────────────────────────────────────────────────────────────────────────────── -}
instance PrettyCore Core.Defn where
  prettyCore :: NameMap -> Core.Defn -> String
  prettyCore m (Core.FunctionDefn    t) =
    prettyCore m t
  prettyCore _ Core.AxiomDefn =
    "Is an axiom"
  prettyCore m (Core.DatatypeDefn    d) =
    prettyCore m d
  prettyCore m (Core.DataConstructorDefn c) =
    prettyCore m c
  prettyCore m (Core.RecordDefn r) =
    prettyCore m r
  prettyCore m (Core.RecordConstructorDefn) = 
    "Is a record constructor"
  prettyCore m (Core.ProjDefn) = 
    "Is a Projection"

instance PrettyCore Core.Definition where
  prettyCore :: NameMap -> Core.Definition -> String
  prettyCore m Core.Definition { defName, defType, theDef } = 
    "Core.Definition{" <> defName <> "<is a defType>" <> prettyCore m theDef <> "}" 

