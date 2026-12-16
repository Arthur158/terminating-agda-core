{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.CertificateWidths as CW
import Agda.Core.Metatheory.GlobalLevels as GL

module Agda.Core.Metatheory.StoredCalls (rs : RawSignature) where

open SC.Scoped rs
private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

-- Paths through coverage constructors. Unsupported paths return Nothing.
data Step : Set where
  arm : Nat → Step
  under-lambda under-suc : Step

module Read {{@0 sig : Signature}} where
  module T = CW.Table rs {{sig}}

  @0 entry : (t : WfTermination sig) (f : NameIn defScope) → DefCallsCovered (T.graph t) f
  entry (MkWfTermination g tab _ _) = GL.lookup-calls rs tab

  -- Keep the local indices together with the actual subderivation.
  data Focus (g : List CallEdge) (caller : Nat) (ar : Index) : Set where
    found : ∀ {α gd} {env : SizeEnv α} {ps u} →
      TermCallsCovered g caller ar gd env ps u → Focus g caller ar

  module Navigate {g : List CallEdge} {caller : Nat} {ar : Index} where
    @0 branch : ∀ {α gd} {env : SizeEnv α} {ps row v d cs} {bs : Branches α d cs} →
      Nat → BranchesCallsCovered g caller ar gd env ps row v bs → Maybe (Focus g caller ar)
    branch zero (TCBsCons (TCBBranch _ _ p) _) = Just (found p)
    branch (suc n) (TCBsCons _ rest) = branch n rest
    branch _ _ = Nothing

    @0 next : Step → Focus g caller ar → Maybe (Focus g caller ar)
    next under-lambda (found (TCLam p)) = Just (found p)
    next under-suc (found (TCLSuc p)) = Just (found p)
    next (arm n) (found (TCCaseVar _ _ _ _ bs)) = branch n bs
    next (arm n) (found (TCCaseTerm _ _ _ _ bs)) = branch n bs
    next _ _ = Nothing

    @0 walk : List Step → Maybe (Focus g caller ar) → Maybe (Focus g caller ar)
    walk [] p = p
    walk (_ ∷ _) Nothing = Nothing
    walk (s ∷ ss) (Just p) = walk ss (next s p)

    @0 start : ∀ {α i} {env : SizeEnv α} {u} →
      PeelCallsCovered g caller ar i env u → Focus g caller ar
    start (PLLam p) = start p
    start (PLBody p) = found p

    @0 Evidence : Focus g caller ar → Set
    Evidence (found {gd = gd} {env} {ps} {u} _) = TermCallsCovered g caller ar gd env ps u

    @0 evidence : ∀ p → Evidence p
    evidence (found p) = p

  @0 arity : ∀ {g f} → DefCallsCovered g f → Index
  arity (DCCFun _ body _ _) = funArity body
  arity (DCCAxiom _ _) = Zero

  @0 locate : ∀ {g f} (p : DefCallsCovered g f) → List Step →
    Maybe (Focus g (nameInNat f) (arity p))
  locate (DCCFun _ _ _ p) path = Navigate.walk path (Just (Navigate.start p))
  locate (DCCAxiom _ _) _ = Nothing
