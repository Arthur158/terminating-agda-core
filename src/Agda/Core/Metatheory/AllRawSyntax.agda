{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Raw
open import Agda.Core.Metatheory.GlobalScopeTransport

module Agda.Core.Metatheory.AllRawSyntax where

-- Simple is a traversal witness. Every raw input now has one, including
-- rejected inputs. Only successful source runs are transported.
@0 term : ∀ u → Simple u
@0 type′ : ∀ a → SimpleType a
@0 sort′′ : ∀ k → SimpleSort k
@0 spine : ∀ us → SimpleArgs us
@0 arms : ∀ bs → SimpleBranches bs
term (RVar i) = var i
term (RDef i) = def i
term (RData d ps is) = data′ d (spine ps) (spine is)
term (RRec n ps) = rec′ n (spine ps)
term (RDataCon d c us) = con′ d c (spine us)
term (RRecCon n us) = build′ n (spine us)
term (RLam t) = lam (term t)
term (RApp t u) = app (term t) (term u)
term (RProj n t f) = proj′ n f (term t)
term (RCase d t bs a) = case′ d (term t) (arms bs) (type′ a)
term (RPi q a b) = pi′ q (type′ a) (type′ b)
term (RSort s) = sort′ (sort′′ s)
term RLevel = level
term RLZero = lz
term (RLSuc t) = ls (term t)
term (RLMax u v) = lm (term u) (term v)
term (RPrimTy t) = prim t
term (RLit l) = lit l
term (RLet t u) = let′ (term t) (term u)
term (RAnn u a) = ann (term u) (type′ a)
type′ (REl k t) = el (sort′′ k) (term t)
sort′′ (RSTyp t) = typ (term t)
sort′′ (RSProp t) = sprop (term t)
sort′′ (RSSSet t) = sstrict (term t)
sort′′ (RSInf n) = sinf′ n
sort′′ (RSPropInf n) = pinf n
sort′′ (RSSSetInf n) = sinf n
spine [] = nil
spine (u ∷ us) = cons (term u) (spine us)
arms [] = done
arms (RBBranch i t ∷ bs) = arm i (term t) (arms bs)
arms (RBAbsurd i ∷ bs) = absurd′ i (arms bs)
