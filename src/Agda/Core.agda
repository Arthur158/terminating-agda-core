module Agda.Core where

-- this should stay in sync with the modules defined in agda-core.cabal
open import Agda.Core.Checkers.Converter public
open import Agda.Core.Checkers.Erasure public
open import Agda.Core.Checkers.OptimizeErased public
open import Agda.Core.Checkers.Positivity public
open import Agda.Core.Checkers.ScopeCheck public
open import Agda.Core.Checkers.Termination public
open import Agda.Core.Checkers.TypeCheck public
open import Agda.Core.Checkers.Unifier public
open import Agda.Core.Checkers.WellFormed public
open import Agda.Core.GlobalScope public
open import Agda.Core.Prelude public
open import Agda.Core.Raw public
open import Agda.Core.Reduce public
open import Agda.Core.Rules.Conversion public
open import Agda.Core.Rules.Erasure public
open import Agda.Core.Rules.Positivity public
open import Agda.Core.Rules.Termination public
open import Agda.Core.Rules.Typing public
open import Agda.Core.Rules.Unification public
open import Agda.Core.Rules.WellFormed public
open import Agda.Core.Syntax.Context public
open import Agda.Core.Syntax.Erased public
open import Agda.Core.Syntax.RuntimeIR public
open import Agda.Core.Syntax.CoreHaskell public hiding (eqIdx)
open import Agda.Core.Syntax.Term public
open import Agda.Core.Syntax.Signature public
open import Agda.Core.Syntax.Strengthening public
open import Agda.Core.Syntax.Substitute public
open import Agda.Core.Syntax.VarInTerm public
open import Agda.Core.Syntax.Weakening public
open import Agda.Core.TCM.Instances public
open import Agda.Core.TCM.TCM public
