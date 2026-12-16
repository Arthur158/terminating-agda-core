open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope      using (Globals)
open import Agda.Core.Syntax.Term      using (Type)
open import Agda.Core.Syntax.Signature using (Signature; SigDefinition; Datatype; DataConstructor; Record; getType; getDefinition; getDefQty; sigData; sigRecs; sigCons)

module Agda.Core.TCM.TCM
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  a b c d e : Set
  @0 α      : Scope Name

TCError = String

{-# COMPILE AGDA2HS TCError #-}

record TCEnv : Set where
  pattern; no-eta-equality
  constructor MkTCEnv
  field
    tcSignature : Singleton sig
    tcFuel      : Fuel
open TCEnv public

{-# COMPILE AGDA2HS TCEnv #-}

record TCM (a : Set) : Set where
  pattern; no-eta-equality
  constructor MkTCM
  field runTCM : TCEnv → Either TCError a
open TCM public

{-# COMPILE AGDA2HS TCM #-}

tcmFuel : TCM (Instance Fuel)
tcmFuel = MkTCM (Right ∘ (λ x → I {{x}}) ∘ tcFuel)

{-# COMPILE AGDA2HS tcmFuel #-}

tcmSignature : TCM (Singleton sig)
tcmSignature = MkTCM (Right ∘ tcSignature)

{-# COMPILE AGDA2HS tcmSignature #-}

tcError : TCError -> TCM a
tcError = MkTCM ∘ const ∘ Left
{-# COMPILE AGDA2HS tcError #-}

assert : Bool → TCError → TCM ⊤
assert False e = tcError e
assert True e = MkTCM (const (Right tt))
{-# COMPILE AGDA2HS assert #-}

liftEither : Either TCError a → TCM a
liftEither (Left e) = MkTCM λ f → Left e
liftEither (Right v) = MkTCM λ f → Right v

{-# COMPILE AGDA2HS liftEither #-}

liftMaybe : Maybe a → TCError → TCM a
liftMaybe Nothing e = MkTCM λ f → Left e
liftMaybe (Just x) e = MkTCM λ f → Right x

{-# COMPILE AGDA2HS liftMaybe #-}

tryTCM : TCM a → TCM a → TCM a
tryTCM m1 m2 = MkTCM λ env → either (λ _ → runTCM m2 env) Right (runTCM m1 env)
{-# COMPILE AGDA2HS tryTCM #-}

tcmGetType : (x : NameIn defScope) → TCM (Singleton (getType {α = α} sig x))
tcmGetType x = MkTCM λ env → Right (singCong (λ s → getType s x) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetType #-}

tcmGetDefinition : (x : NameIn defScope) → TCM (Singleton (getDefinition sig x))
tcmGetDefinition x = MkTCM λ env → Right (singCong (λ s → getDefinition s x) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetDefinition #-}

tcmGetDefQty : (x : NameIn defScope) → TCM (Singleton (getDefQty sig x))
tcmGetDefQty x = MkTCM λ env → Right (singCong (λ s → getDefQty s x) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetDefQty #-}

tcmGetDatatype : (d : NameData) → TCM (Singleton (sigData sig d))
tcmGetDatatype d = MkTCM λ env → Right (singCong (λ s → sigData s d) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetDatatype #-}

tcmGetRecord : (rn : NameRec) → TCM (Singleton (sigRecs sig rn))
tcmGetRecord rn = MkTCM λ env → Right (singCong (λ s → sigRecs s rn) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetRecord #-}

tcmGetConstructor : {d : NameData} (c : NameDataCon d) → TCM (Singleton (sigCons sig d c))
tcmGetConstructor {d = d} c = MkTCM λ env → Right (singCong (λ s → sigCons s d c) (tcSignature env))
{-# COMPILE AGDA2HS tcmGetConstructor #-}
