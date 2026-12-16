{-# OPTIONS --erasure #-}

-- Recover the premises used at introduction even after any number of
-- casts. The original parameter spine need not be syntactically equal
-- to the one visible at the final type.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicInversion
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α : Scope Name
  @0 x : Name
  @0 Γ : Context α
  @0 a : Type α
  @0 u : Term α

@0 Spine : ∀ {@0 r} → (Γ : Context α) → TermS α r → Telescope α r → Set
Spine Γ us tel = Σ[ d ∈ (Γ ⊢ˢ us ∶ tel) ] Σ[ n ∈ Nat ] Fields n d

@0 data-parameters : ∀ {d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)}
  {Γ : Context α} {a} → Γ ⊢ⁱ TDataCon c us ∶ a →
  Σ[ ps ∈ TermS α (dataParScope d) ]
    (Spine Γ ps (instDataParTel (sigData sig d)) × Spine Γ us (instConIndTel (sigCons sig d c) ps))
data-parameters (TyConv t _ , suc n , _ , p) = data-parameters (t , n , p)
data-parameters (TyDataCon {pars = ps} ts , suc n , _ , (p , hp) , ht) =
  ps , (p , n , hp) , ts , n , ht

@0 record-parameters : ∀ {r : NameRec} {us : TermS α (recFieldScope r)}
  {Γ : Context α} {a} → Γ ⊢ⁱ TRecCon r us ∶ a →
  Σ[ ps ∈ TermS α (recParScope r) ]
    (Spine Γ ps (instRecParTel (sigRecs sig r)) × Spine Γ us (instRecConArgTel (sigRecs sig r) ps))
record-parameters (TyConv t _ , suc n , _ , p) = record-parameters (t , n , p)
record-parameters (TyRecCon {pars = ps} ts , suc n , _ , (p , hp) , ht) =
  ps , (p , n , hp) , ts , n , ht

@0 domain : ∀ {Γ : Context α} {body : Term (α ▸ x)} {a} → Γ ⊢ⁱ TLam x body ∶ a →
  Σ[ dom ∈ Type α ] Σ[ cod ∈ Type (α ▸ x) ] (Formed Γ dom × ((Γ , x ∶ dom) ⊢ⁱ body ∶ cod))
domain (TyConv t _ , suc n , _ , p) = domain (t , n , p)
domain (TyLam {a = dom} {b = cod} t , suc n , _ , w , p) = dom , cod , (n , w) , t , n , p

@0 binding : ∀ {Γ : Context α} {v : Term (α ▸ x)} {u a} → Γ ⊢ⁱ TLet x u v ∶ a →
  Σ[ b ∈ Type α ] Σ[ c ∈ Type (α ▸ x) ] ((Γ ⊢ⁱ u ∶ b) × (CtxLet Γ x u b ⊢ⁱ v ∶ c))
binding (TyConv t _ , suc n , _ , p) = binding (t , n , p)
binding (TyLet {a = b} {b = c} t s , suc n , _ , p , q) = b , c , (t , n , p) , s , n , q

@0 data-intro : ∀ {d : NameData} {c : NameDataCon d} {us : TermS α (dataFieldScope c)}
  {Γ : Context α} {ps : TermS α (dataParScope d)}
  → Spine Γ ps (instDataParTel (sigData sig d))
  → Spine Γ us (instConIndTel (sigCons sig d c) ps)
  → Formed Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps us)
  → Γ ⊢ⁱ TDataCon c us ∶ dataConstructorType (sigData sig d) (sigCons sig d c) ps us
data-intro {d = d} {c} {us} {Γ} {ps} (p , n , hp) (t , m , ht) (l , w) with H.merge n m
... | k , f , g with H.merge k l
... | j , i , r = TyDataCon {pars = ps} t , suc j ,
  H.form r Γ (dataConstructorType (sigData sig d) (sigCons sig d c) ps us) w ,
  (p , H.fields i p (H.fields f p hp)) , H.fields i t (H.fields g t ht)

@0 record-intro : ∀ {r : NameRec} {us : TermS α (recFieldScope r)}
  {Γ : Context α} {ps : TermS α (recParScope r)}
  → Spine Γ ps (instRecParTel (sigRecs sig r))
  → Spine Γ us (instRecConArgTel (sigRecs sig r) ps)
  → Formed Γ (recordConstructorType (sigRecs sig r) ps)
  → Γ ⊢ⁱ TRecCon r us ∶ recordConstructorType (sigRecs sig r) ps
record-intro {r = r} {us} {Γ} {ps} (p , n , hp) (t , m , ht) (l , w) with H.merge n m
... | k , f , g with H.merge k l
... | j , i , h = TyRecCon {pars = ps} t , suc j ,
  H.form h Γ (recordConstructorType (sigRecs sig r) ps) w ,
  (p , H.fields i p (H.fields f p hp)) , H.fields i t (H.fields g t ht)

@0 cons : ∀ {Γ : Context α} {q} {u a} {@0 r} {us : TermS α r} {tel : Telescope (α ▸ x) r}
  → Γ ⊢ⁱ u ∶ a → Spine Γ us (substTelescope (idSubst (singScope Γ) ▹ x ↦ u) tel)
  → Spine Γ (TSCons {x = x} u us) (ExtendTel q x a tel)
cons (t , n , p) (ts , m , ps) with H.merge n m
... | k , l , r = TyCons t ts , k , H.inspect l t p , H.fields r ts ps

@0 lambda-intro : ∀ {Γ : Context α} {q} {dom : Type α} {body : Term (α ▸ x)} {cod}
  → Formed Γ dom → (Γ , x ∶ dom) ⊢ⁱ body ∶ cod
  → Formed Γ (El (piSort (typeSort dom) (typeSort cod)) (TPi q x dom cod))
  → Γ ⊢ⁱ TLam x body ∶ El (piSort (typeSort dom) (typeSort cod)) (TPi q x dom cod)
lambda-intro {x = x} {Γ} {q} {dom} {body} {cod} (n , w) (t , m , p) (l , wf)
  with H.merge n m
... | k , f , g with H.merge k l
... | j , i , r = TyLam t , suc j ,
  H.form r Γ (El (piSort (typeSort dom) (typeSort cod)) (TPi q x dom cod)) wf ,
  H.form i Γ dom (H.form f Γ dom w) , H.inspect i t (H.inspect g t p)

@0 let-intro : ∀ {Γ : Context α} {v : Term (α ▸ x)} {u a} {b : Type (α ▸ x)}
  → Γ ⊢ⁱ u ∶ a → CtxLet Γ x u a ⊢ⁱ v ∶ b
  → Formed Γ (substTop {t = Type} (singScope Γ) u b)
  → Γ ⊢ⁱ TLet x u v ∶ substTop {t = Type} (singScope Γ) u b
let-intro {Γ = Γ} {u = u} {b = b} (d , n , p) (t , m , h) (l , wf) with H.merge n m
... | k , f , g with H.merge k l
... | j , i , r = TyLet d t , suc j , H.form r Γ (substTop {t = Type} (singScope Γ) u b) wf ,
  H.inspect i d (H.inspect f d p) , H.inspect i t (H.inspect g t h)
