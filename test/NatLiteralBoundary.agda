module NatLiteralBoundary where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Exercise both translations, including odd and even binary decompositions.
small large evenLarge : Nat
small = 1 + 256
large = 1 + 257
evenLarge = 1 + 258

boundary : suc small ≡ large
boundary = refl

next : suc large ≡ evenLarge
next = refl
