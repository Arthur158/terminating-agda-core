{-# OPTIONS --erasure #-}
module LiteralMatchTest where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.String using (String; primStringEquality)
open import Agda.Builtin.Nat using (Nat; zero; suc)

isNewline : Char → Bool
isNewline '\n' = true
isNewline _    = false

charClass : Char → Nat
charClass '\n' = 1
charClass ' '  = 2
charClass '\t' = 2
charClass _    = 0

greet : String → Nat
greet "hello" = 1
greet "world" = 2
greet _       = 0

natMatch : Nat → Bool
natMatch 0 = true
natMatch 3 = true
natMatch _ = false
