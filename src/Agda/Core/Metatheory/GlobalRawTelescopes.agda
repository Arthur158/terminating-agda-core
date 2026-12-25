{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
import Agda.Core.Metatheory.GlobalScopeTransport as Scope
import Agda.Core.Metatheory.AllRawSyntax as All
import Agda.Core.Metatheory.GlobalDeclarations as Decl

module Agda.Core.Metatheory.GlobalRawTelescopes
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  module A = SC.Scoped (MkRawSignature xs ds rs)
  module B = SC.Scoped (MkRawSignature ys ds rs)
  module E = Map p ds rs
  variable
    @0 α : Scope Name
    @0 β : RScope Name

  @0 Forward : ∀ {X Y : Set} → (X → Y) → Either String X → Either String Y → Set
  Forward f l r = ∀ {x} → l ≡ Right x → r ≡ Right (f x)

  @0 then-ok : ∀ {X Y U V : Set} {f : X → Y} {g : U → V}
    {l : Either String X} {r : Either String Y}
    {k : X → Either String U} {j : Y → Either String V} →
    Forward f l r → (∀ x → Forward g (k x) (j (f x))) →
    Forward g (l >>= k) (r >>= j)
  then-ok {l = Left _} h k ()
  then-ok {l = Right x} h k eq rewrite h refl = k x eq

  module Grow = Scope.Grow p ds rs

opaque
  unfolding Map.tel SC.Scoped.ScopeCheckThings
  @0 tel : (r : Singleton α) (s : Singleton β) (ts : List (Qty × RawType)) →
    Forward E.tel (A.scopeCheckTel r s ts) (B.scopeCheckTel r s ts)
  tel r (sing []) [] refl = refl
  tel r (sing []) (_ ∷ _) ()
  tel r (sing (Erased _ ∷ _)) [] ()
  tel {α} r (sing (Erased x ∷ s)) ((q , a) ∷ ts) =
    go (Grow.ty r (All.type′ a)) (tel (singBind r) (sing s) ts)
    where
      @0 go : ∀ {l m n o} → Forward (E.ty {α}) l m → Forward (E.tel {α ▸ x} {s}) n o →
        Forward E.tel (ExtendTel {{src}} q x <$> l <*> n) (ExtendTel {{dst}} q x <$> m <*> o)
      go {Left _} h k ()
      go {Right _} {n = Left _} h k ()
      go {Right _} {n = Right _} h k refl rewrite h refl | k refl = refl

@0 mapData : (d : NameData) → Datatype {{src}} d → Datatype {{dst}} d
mapData d a = record
  { dataSort = E.kind (dataSort {{src}} a)
  ; dataParTel = E.tel (dataParTel {{src}} a)
  ; dataIxTel = E.tel (dataIxTel {{src}} a)
  ; dataConstructors = B.allDataConList d
  }

@0 data-entry : (d : NameData) →
  Forward (mapData d) (A.scopeCheckDataEntry d) (B.scopeCheckDataEntry d)
data-entry d =
  let e = SC.lookupList ds d
      ps = A.singDataParScope d
      r = singExtScope (sing mempty) ps
  in then-ok {g = mapData d} (Grow.kind r (All.sort′′ (rawDataSort e))) λ s →
     then-ok {f = E.tel} {g = mapData d} (tel (sing mempty) ps (rawDataPars e)) λ Δ →
     then-ok {g = mapData d} (tel r (A.singDataIxScope d) (rawDataIxs e)) λ Θ →
     λ where refl → refl

@0 mapCon : (d : NameData) (c : NameDataCon d) →
  DataConstructor {{src}} {d = d} c → DataConstructor {{dst}} {d = d} c
mapCon d c a = record
  { conIndTel = E.tel (conIndTel {{src}} a)
  ; conIx = E.args (conIx {{src}} a)
  }

@0 con-entry : (d : NameData) (c : NameDataCon d) →
  Forward (mapCon d c) (A.scopeCheckConEntry d c) (B.scopeCheckConEntry d c)
con-entry d c =
  let e = SC.lookupListR (rawDataCons (SC.lookupList ds d)) c
      fs = A.singDataFieldScope {d = d} c
      r = singExtScope (sing mempty) (A.singDataParScope d)
  in then-ok {g = mapCon d c} (tel r fs (rawConFields e)) λ Δ →
     then-ok {g = mapCon d c} (Grow.args (singExtScope r fs) (A.singDataIxScope d) (All.spine (rawConIx e))) λ us →
     λ where refl → refl

@0 mapRec : (n : NameRec) → Record {{src}} n → Record {{dst}} n
mapRec n a = record
  { recSort = E.kind (recSort {{src}} a)
  ; recEta = recEta {{src}} a
  ; recCoinductive = recCoinductive {{src}} a
  ; recParTel = E.tel (recParTel {{src}} a)
  ; recConArgTel = E.tel (recConArgTel {{src}} a)
  }

@0 rec-entry : (n : NameRec) →
  Forward (mapRec n) (A.scopeCheckRecEntry n) (B.scopeCheckRecEntry n)
rec-entry n =
  let e = SC.lookupList rs n
      ps = A.singRecParScope n
      r = singExtScope (sing mempty) ps
  in then-ok {g = mapRec n} (Grow.kind r (All.sort′′ (rawRecSort e))) λ s →
     then-ok {f = E.tel} {g = mapRec n} (tel (sing mempty) ps (rawRecPars e)) λ Δ →
     then-ok {g = mapRec n} (tel r (A.singRecFieldScope n) (rawRecFields e)) λ Θ →
     λ where refl → refl

-- The table lookup proofs need only identify each installed entry with
-- the successful result of its checker in the corresponding signature.
module Agreement (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  private
    module T = Decl.Tables p ds rs old new

    @0 unique : ∀ {X : Set} {x y : X} {e : Either String X} →
      e ≡ Right x → e ≡ Right y → x ≡ y
    unique refl refl = refl

  @0 data-fields : (d : NameData) →
    A.scopeCheckDataEntry d ≡ Right (sigData {{src}} old d) →
    B.scopeCheckDataEntry d ≡ Right (sigData {{dst}} new d) →
    T.Data d
  data-fields d h k =
    let eq = unique (data-entry d h) k
    in cong (dataSort {{dst}}) eq , cong (dataParTel {{dst}}) eq , cong (dataIxTel {{dst}}) eq

  @0 con-fields : (d : NameData) (c : NameDataCon d) → T.Data d →
    A.scopeCheckConEntry d c ≡ Right (sigCons {{src}} old d c) →
    B.scopeCheckConEntry d c ≡ Right (sigCons {{dst}} new d c) →
    T.Con d c
  con-fields d c (s , _) h k =
    let eq = unique (con-entry d c h) k
    in s , cong (conIndTel {{dst}}) eq , cong (conIx {{dst}}) eq

  @0 rec-fields : (n : NameRec) →
    A.scopeCheckRecEntry n ≡ Right (sigRecs {{src}} old n) →
    B.scopeCheckRecEntry n ≡ Right (sigRecs {{dst}} new n) →
    T.Rec n × T.RecCon n
  rec-fields n h k =
    let eq = unique (rec-entry n h) k
        s = cong (recSort {{dst}}) eq
    in (s , cong (recParTel {{dst}}) eq) , (s , cong (recConArgTel {{dst}}) eq)
