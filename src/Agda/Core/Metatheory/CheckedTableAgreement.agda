{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalEntryLookup as Lookup
import Agda.Core.Metatheory.GlobalRawTelescopes as Raw
import Agda.Core.Metatheory.GlobalDeclarations as Decl

module Agda.Core.Metatheory.CheckedTableAgreement
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (let before = MkRawSignature xs ds rs
       after = MkRawSignature ys ds rs
       src = SC.buildGlobals before
       dst = SC.buildGlobals after)
  (@0 old : Signature {{src}}) (@0 new : Signature {{dst}})
  (@0 source : SC.Scoped.scopeCheckSignature before ≡ Right old)
  (@0 target : SC.Scoped.scopeCheckSignature after ≡ Right new) where

private
  open module @0 G = Globals src
  module T = Decl.Tables p ds rs old new
  module R = Raw p ds rs
  module H = R.Agreement old new

@0 datatype : (d : NameData) → T.Data d
datatype d = H.data-fields d (fst (Lookup.entries before source) d) (fst (Lookup.entries after target) d)

@0 con : (d : NameData) (c : NameDataCon d) → T.Con d c
con d c = H.con-fields d c (datatype d) (fst (snd (Lookup.entries before source)) d c) (fst (snd (Lookup.entries after target)) d c)

@0 record-fields : (n : NameRec) → T.Rec n × T.RecCon n
record-fields n = H.rec-fields n (snd (snd (Lookup.entries before source)) n) (snd (snd (Lookup.entries after target)) n)

@0 record-eq : (n : NameRec) → R.mapRec n (sigRecs {{src}} old n) ≡ sigRecs {{dst}} new n
record-eq n = unique (R.rec-entry n (snd (snd (Lookup.entries before source)) n)) (snd (snd (Lookup.entries after target)) n)
  where
  unique : ∀ {A : Set} {x y : A} {e : Either String A} → e ≡ Right x → e ≡ Right y → x ≡ y
  unique refl refl = refl

@0 eta : (n : NameRec) → recEta {{src}} (sigRecs {{src}} old n) ≡ recEta {{dst}} (sigRecs {{dst}} new n)
eta n = cong (recEta {{dst}}) (record-eq n)
