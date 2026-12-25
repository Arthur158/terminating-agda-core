{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; embed)
import Agda.Core.Checkers.ScopeCheck as SC

import Agda.Core.Metatheory.ScopedSignatureExtension as ScopeMap

module Agda.Core.Metatheory.GlobalTyping
  {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry) where

private
  src = SC.buildGlobals (MkRawSignature xs ds rs)
  dst = SC.buildGlobals (MkRawSignature ys ds rs)
  open module @0 G = Globals src
  variable
    @0 α : Scope Name


open ScopeMap p ds rs

import Agda.Core.Rules.Typing as T
import Agda.Core.Metatheory.GlobalUnification as Unify
import Agda.Core.Metatheory.GlobalCases as CaseMap
import Agda.Core.Metatheory.GlobalDeclarations as Decls
import Agda.Core.Metatheory.GlobalLevelConversion as Conversion
import Agda.Core.Metatheory.GlobalStrengthening as Strength
import Agda.Core.Metatheory.GlobalSubstitution as Sub

module Lift (@0 old : Signature {{src}}) (@0 new : Signature {{dst}}) where
  module A = T {{src}} {{old}}
  module B = T {{dst}} {{new}}
  module C = Conversion.Lift p ds rs old new
  module S = Sub p ds rs
  module D = Decls p ds rs
  module L = D.Tables old new
  module U = Unify.Lift p ds rs old new
  module K = CaseMap.Cases p ds rs old new
  module P = Strength p ds rs

  @0 Fields : NameRec → Set
  Fields r = tel (recConArgTel {{src}} (sigRecs {{src}} old r)) ≡
                 recConArgTel {{dst}} (sigRecs {{dst}} new r)

  opaque
    unfolding term
    @0 prop : (s : Sort {{src}} α) →
      isPropSort {{src}} s ≡ isPropSort {{dst}} (kind s)
    prop (STyp _) = refl
    prop (SProp _) = refl
    prop (SSSet _) = refl
    prop (SInf _) = refl
    prop (SPropInf _) = refl
    prop (SSSetInf _) = refl

    @0 permit : (s : Sort {{src}} α) (a : Type {{src}} α) →
      A.propProjOk s (typeSort {{src}} a) ≡ True →
      B.propProjOk (kind s) (typeSort {{dst}} (ty a)) ≡ True
    permit s (El t _) e rewrite sym (prop s) | sym (prop t) = e

    @0 projection : (Γ : Context {{src}} α) (r : NameRec) (u : Term {{src}} α)
      (ps : TermS {{src}} α (recParScope r)) (f : NameProj r)
      (t : Singleton (recFieldScope r)) → Fields r →
      ty (projectionType {{src}} Γ (etaProjTermS {{src}} t (TProj {{src}} {rn = r} u))
        (sigRecs {{src}} old r) ps f) ≡
      projectionType {{dst}} (context Γ) (etaProjTermS {{dst}} t (TProj {{dst}} {rn = r} (term u)))
        (sigRecs {{dst}} new r) (args ps) f
    projection Γ r u ps f t e
      rewrite D.field-type (singScope {{src}} Γ) (etaProjTermS {{src}} t (TProj {{src}} {rn = r} u))
                (instRecConArgTel {{src}} (sigRecs {{src}} old r) ps) f
            | D.eta t (TProj {{src}} {rn = r} u)
            | D.fields ps e | C.M.scope Γ = refl

    @0 absurdity : ∀ {@0 d cs} (bs : Branches {{src}} α d cs) →
      A.allBranchesAbsurd bs ≡ B.allBranchesAbsurd (branches bs)
    absurdity BsNil = refl
    absurdity (BsCons (BAbsurd _ _) bs) = absurdity bs
    absurdity (BsCons (BBranch _ _ _) _) = refl

    @0 elimination : ∀ {@0 β d cs} (s : Sort {{src}} α) (t : Sort {{src}} β)
      (bs : Branches {{src}} α d cs) → A.propElimOk s t bs ≡ True →
      B.propElimOk (kind s) (kind t) (branches bs) ≡ True
    elimination s t bs e rewrite sym (prop s) | sym (prop t) | sym (absurdity bs) = e

  @0 align : ∀ {Γ Γ′ : Context {{dst}} α} {u u′ a a′} →
    Γ ≡ Γ′ → u ≡ u′ → a ≡ a′ → B.TyTerm Γ u a → B.TyTerm Γ′ u′ a′
  align refl refl refl h = h

  opaque
    unfolding term tel
    @0 unified : ∀ {@0 x β} (Γ : Context {{src}} α) (d : NameData) (c : NameDataCon d)
      (ps : TermS {{src}} α (dataParScope d)) (is : TermS {{src}} α (dataIxScope d))
      (u : Term {{src}} α) (a : Type {{src}} (α ◂▸ dataIxScope d ▸ x))
      (rhs : Term {{src}} (α ◂▸ dataFieldScope c)) (Γ′ : Context {{src}} β)
      (w : Subst {{src}} (α ◂▸ dataFieldScope c) β)
      (let r = sing (dataFieldScope c)
           decl = sigCons {{dst}} new d c) →
      L.Con d c →
      U.Replay (branchCtx {{dst}} (context Γ) decl (args ps))
        (U.B.branchIndexEq (context Γ) (sigData {{dst}} new d) decl r (args ps) (args is))
        (context Γ′) (U.B.TelEq TSNil TSNil EmptyTel) (S.images w) →
      B.TyTerm (context Γ′) (term (substTerm {{src}} w rhs))
        (ty (substType {{src}} w (branchReturnType {{src}} Γ {d} c (sigCons {{src}} old d c) r ps a))) →
      B.TyBranch {x = x} (context Γ) {d = d} (sigData {{dst}} new d) (args ps) (args is)
        (term u) (ty a) (BBranch (sing c) r (term rhs))
    unified {α} Γ d c ps is u a rhs Γ′ w con (U.replay z′ eq) t =
      B.TyBBranchUnify c (term rhs) z′
        (align refl (trans (S.commute w rhs) (cong (λ v → substTerm {{dst}} v (term rhs)) eq))
          (trans (S.commute-ty w result)
            (cong₂ (substType {{dst}}) eq (K.branch-result Γ d c r ps a con))) t)
      where
      @0 r : Singleton (dataFieldScope c)
      r = sing (dataFieldScope c)
      @0 result : Type {{src}} (α ◂▸ dataFieldScope c)
      result = branchReturnType {{src}} Γ {d} c (sigCons {{src}} old d c) r ps a

  @0 Lookup : (@0 α : Scope Name) → NameIn defScope → Set
  Lookup α f = ty (getType {{src}} {α = α} old f) ≡ getType {{dst}} new (embed p f)

  -- The raw instance supplies source syntax at each reference.
  module Over (@0 Allowed : (@0 α : Scope Name) → NameIn defScope → Set)
    (@0 stable : ∀ {@0 α} f → Allowed α f → Lookup α f) where
    @0 Supported : ∀ {Γ : Context {{src}} α} {u a} → A.TyTerm Γ u a → Set
    @0 Spine : ∀ {@0 r} {Γ : Context {{src}} α} {us : TermS {{src}} α r} {Δ} →
      A.TyTermS Γ us Δ → Set
    @0 Arms : ∀ {@0 x d cs} {Γ : Context {{src}} α} {ps is u}
      {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {bs : Branches {{src}} α d cs} →
      A.TyBranches {x = x} Γ {d = d} (sigData {{src}} old d) ps is u a bs → Set
    @0 Arm : ∀ {@0 x d c} {Γ : Context {{src}} α} {ps is u}
      {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {b : Branch {{src}} α {d = d} c} →
      A.TyBranch {x = x} Γ {d = d} (sigData {{src}} old d) ps is u a b → Set
    Spine A.TyNil = ⊤
    Spine (A.TyCons d ds′) = Supported d × Spine ds′
    Arms A.TyBsNil = ⊤
    Arms (A.TyBsCons b bs) = Arm b × Arms bs
    Arm {d = d} (A.TyBBranch c _ t) = L.Con d c × Supported t
    Arm (A.TyBBranchRed _ _ _ t) = Supported t
    Arm (A.TyBAbsurdRed _ _ _ _) = ⊤
    Arm {d = d} (A.TyBBranchUnify c _ z t) = L.Data d × (L.Con d c × (U.Steps z × Supported t))
    Arm {d = d} (A.TyBAbsurd c z) = L.Data d × (L.Con d c × U.Stops z)
    Supported A.TyTVar = ⊤
    Supported {α = α} (A.TyDef {f}) = Allowed α f
    Supported (A.TyData {d} a b) = L.Data d × (Spine a × Spine b)
    Supported (A.TyRec {r} a) = L.Rec r × Spine a
    Supported (A.TyDataCon {d} {c} a) = L.Con d c × Spine a
    Supported (A.TyRecCon {r} a) = L.RecCon r × Spine a
    Supported (A.TyLam b) = Supported b
    Supported (A.TyApp f v) = Supported f × Supported v
    Supported (A.TyCase {d = d} _ m bs u) = L.Data d × (Supported m × (Arms bs × Supported u))
    Supported (A.TyProj {r} _ _ d) = Fields r × Supported d
    Supported (A.TyPi i j a b) = Supported i × (Supported j × (Supported a × Supported b))
    Supported (A.TyType i) = Supported i
    Supported (A.TyProp i) = Supported i
    Supported (A.TySSet i) = Supported i
    Supported A.TyInf = ⊤
    Supported A.TyPropInf = ⊤
    Supported A.TySSetInf = ⊤
    Supported A.TyLevel = ⊤
    Supported A.TyLZero = ⊤
    Supported (A.TyLSuc i) = Supported i
    Supported (A.TyLMax i j) = Supported i × Supported j
    Supported (A.TyPrimTy _) = ⊤
    Supported (A.TyLit _) = ⊤
    Supported (A.TyLet a b) = Supported a × Supported b
    Supported (A.TyAnn i a u) = Supported i × (Supported a × Supported u)
    Supported (A.TyConv u c) = Supported u × C.Types c

    opaque
      unfolding term tel context S.images Globals.AllNameCon ScopeThings RScope extScope
      @0 universe : (k : Sort {{src}} α) →
        ty (sortType {{src}} k) ≡ sortType {{dst}} (kind k)
      @0 index : (k : Sort {{src}} α) →
        term (A.annotationLevel k) ≡ B.annotationLevel (kind k)
      universe (STyp _) = refl
      universe (SProp _) = refl
      universe (SSSet _) = refl
      universe (SInf _) = refl
      universe (SPropInf _) = refl
      universe (SSSetInf _) = refl
      index (STyp _) = refl
      index (SProp _) = refl
      index (SSSet _) = refl
      index (SInf _) = refl
      index (SPropInf _) = refl
      index (SSSetInf _) = refl

      @0 move-typing : C.M.Bodies → ∀ {Γ : Context {{src}} α} {u a}
        (d : A.TyTerm Γ u a) → Supported d → B.TyTerm (context Γ) (term u) (ty a)
      @0 move-spine : C.M.Bodies → ∀ {@0 r} {Γ : Context {{src}} α}
        {us : TermS {{src}} α r} {Δ} (d : A.TyTermS Γ us Δ) → Spine d →
        B.TyTermS (context Γ) (args us) (tel Δ)
      @0 move-arms : C.M.Bodies → ∀ {@0 x d cs} {Γ : Context {{src}} α} {ps is u}
        {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {bs : Branches {{src}} α d cs} →
        (e : A.TyBranches {x = x} Γ {d = d} (sigData {{src}} old d) ps is u a bs) → Arms e →
        B.TyBranches {x = x} (context Γ) {d = d} (sigData {{dst}} new d) (args ps) (args is)
          (term u) (ty a) (branches bs)
      @0 move-arm : C.M.Bodies → ∀ {@0 x d c} {Γ : Context {{src}} α} {ps is u}
        {a : Type {{src}} (α ◂▸ dataIxScope d ▸ x)} {b : Branch {{src}} α {d = d} c} →
        (e : A.TyBranch {x = x} Γ {d = d} (sigData {{src}} old d) ps is u a b) → Arm e →
        B.TyBranch {x = x} (context Γ) {d = d} (sigData {{dst}} new d) (args ps) (args is)
          (term u) (ty a) (branch b)
      move-arms h A.TyBsNil _ = B.TyBsNil
      move-arms h (A.TyBsCons b bs) (i , j) = B.TyBsCons (move-arm h b i) (move-arms h bs j)
      move-arm h {d = d} {Γ = Γ} {ps = ps} {a = a} (A.TyBBranch c rhs t) (e , i) =
        B.TyBBranch c (term rhs) (align (K.branch-ctx Γ d c ps e) refl
          (K.branch-result Γ d c (sing (dataFieldScope c)) ps a e) (move-typing h t i))
      move-arm h {d = d} {Γ = Γ} {is = is} {u} {a} (A.TyBBranchRed c rhs {vs} red t) i =
        B.TyBBranchRed c (term rhs) {args₀ = args vs} (C.M.preserves h red)
          (align refl (K.reduced Γ vs rhs) (K.returned Γ d u is a) (move-typing h t i))
      move-arm h (A.TyBAbsurdRed c c′ {vs} red ne) _ =
        B.TyBAbsurdRed c c′ {args₀ = args vs} (C.M.preserves h red) ne
      move-arm h {d = d} {Γ = Γ} {ps = ps} {is = is} {u} {a}
        (A.TyBBranchUnify c rhs {Γ' = Γ′} z t) (dt , con , j , i) =
        unified Γ d c ps is u a rhs Γ′
          (U.A.unifStepsSubst (singScope {{src}} (branchCtx {{src}} Γ (sigCons {{src}} old d c) ps)) z)
          con (U.align (K.branch-ctx Γ d c ps con)
            (U.problem Γ d c (sing (dataFieldScope c)) ps is dt con) (U.play h z j))
          (move-typing h t i)
      move-arm h {d = d} {Γ = Γ} {ps = ps} {is = is} (A.TyBAbsurd c z) (dt , con , i) =
        B.TyBAbsurd c (U.blocked h (K.branch-ctx Γ d c ps con)
          (U.problem Γ d c (sing (dataFieldScope c)) ps is dt con) z i)
      move-spine h A.TyNil _ = B.TyNil
      move-spine h {Γ = Γ} {us = TSCons u us} (A.TyCons {Δ = Δ} d e) (i , j) =
        B.TyCons (move-typing h d i)
          (subst0 (B.TyTermS (context Γ) (args us))
            (trans (D.tail-type (singScope {{src}} Γ) u Δ)
              (cong (λ s → substTelescope {{dst}} (SCons (idSubst {{dst}} s) (term u)) (tel Δ))
                (C.M.scope Γ))) (move-spine h e j))

      move-typing h {Γ = Γ} (A.TyTVar {x}) _ rewrite variable-type Γ x = B.TyTVar
      move-typing {α = α} h (A.TyDef {f}) e rewrite stable {α} f e = B.TyDef
      move-typing h (A.TyData {d} {ps} a b) ((s , par , ix) , i , j)
        rewrite universe (instDataSort {{src}} (sigData {{src}} old d) ps)
              | D.result-sort ps s =
          B.TyData (subst0 (B.TyTermS _ _) (D.instantiate SNil par) (move-spine h a i))
                   (subst0 (B.TyTermS _ _) (D.fields ps ix) (move-spine h b j))
      move-typing h (A.TyRec {r} {ps} a) ((s , par) , i)
        rewrite universe (instRecSort {{src}} (sigRecs {{src}} old r) ps)
              | D.result-sort ps s =
          B.TyRec (subst0 (B.TyTermS _ _) (D.instantiate SNil par) (move-spine h a i))
      move-typing h (A.TyDataCon {d} {c} {ps} {us} a) ((s , fs , ix) , i)
        rewrite D.result-sort ps s | D.indices ps us ix =
          B.TyDataCon {d = d} {c = c} {pars = args ps}
            (subst0 (B.TyTermS _ _) (D.fields ps fs) (move-spine h a i))
      move-typing h (A.TyRecCon {r} {ps} a) ((s , fs) , i)
        rewrite D.result-sort ps s =
          B.TyRecCon {rn = r} {pars = args ps}
            (subst0 (B.TyTermS _ _) (D.fields ps fs) (move-spine h a i))
      move-typing h {a = El _ (TPi q x (El k a) (El l b))} (A.TyLam d) i
        rewrite P.pi-sort k l = B.TyLam (move-typing h d i)
      move-typing h {Γ = Γ} {u = TApp _ v} (A.TyApp {c = c} f d) (i , j)
        rewrite S.top-ty (singScope {{src}} Γ) v c | C.M.scope Γ =
          B.TyApp (move-typing h f i) (move-typing h d j)
      move-typing h {Γ = Γ} {u = TCase {x} d _ u bs (El k a)}
        (A.TyCase {pars = ps} {ixs = is} ok m es t) (e@(s , _ , _) , i , j , l)
        rewrite K.returned Γ d u is (El k a) =
        let eq = D.result-sort ps s
            permit′ = elimination (instDataSort {{src}} (sigData {{src}} old d) ps) k bs ok
        in B.TyCase {d = d} {pars = args ps} {ixs = args is}
          (subst0 (λ z → B.propElimOk z (kind k) (branches bs) ≡ True) eq permit′)
          (align (K.motive Γ d (sing (dataIxScope d)) ps x e) refl (universe k) (move-typing h m i))
          (move-arms h es j)
          (align refl refl (cong (λ z → dataType {{dst}} d z (args ps) (args is)) eq) (move-typing h t l))
      move-typing h {Γ = Γ} {a = a} (A.TyProj {r} {u} {s} {f} {ps} t ok d) (e , i) =
        let eq = projection Γ r u ps f t e
            permission = subst0 (λ b → B.propProjOk (kind s) (typeSort {{dst}} b) ≡ True)
              eq (permit s a ok)
        in subst0 (B.TyTerm (context Γ) (TProj {{dst}} {rn = r} (term u) f)) (sym eq)
          (B.TyProj {rn = r} {instPars = args ps} t permission (move-typing h d i))
      move-typing h {u = TPi q x (El k a) (El l b)} (A.TyPi i j r s) (i′ , j′ , r′ , s′)
        rewrite universe (piSort {{src}} k l) | P.pi-sort k l =
          B.TyPi (subst0 (λ v → B.TyTerm _ v _) (index k) (move-typing h i i′))
                 (subst0 (λ v → B.TyTerm _ v _) (index l) (move-typing h j j′))
                 (subst0 (B.TyTerm _ _) (universe k) (move-typing h r r′))
                 (subst0 (B.TyTerm _ _) (universe l) (move-typing h s s′))
      move-typing h (A.TyType i) e = B.TyType (move-typing h i e)
      move-typing h (A.TyProp i) e = B.TyProp (move-typing h i e)
      move-typing h (A.TySSet i) e = B.TySSet (move-typing h i e)
      move-typing h A.TyInf _ = B.TyInf
      move-typing h A.TyPropInf _ = B.TyPropInf
      move-typing h A.TySSetInf _ = B.TySSetInf
      move-typing h A.TyLevel _ = B.TyLevel
      move-typing h A.TyLZero _ = B.TyLZero
      move-typing h (A.TyLSuc i) e = B.TyLSuc (move-typing h i e)
      move-typing h (A.TyLMax i j) (e , f) = B.TyLMax (move-typing h i e) (move-typing h j f)
      move-typing h (A.TyPrimTy t) _ = B.TyPrimTy t
      move-typing h (A.TyLit l) _ = B.TyLit l
      move-typing h {Γ = Γ} {u = TLet x v _} (A.TyLet {b = b} d r) (i , j)
        rewrite S.top-ty (singScope {{src}} Γ) v b | C.M.scope Γ =
          B.TyLet (move-typing h d i) (move-typing h r j)
      move-typing h {a = El k a} (A.TyAnn i r d) (i′ , r′ , d′) =
        B.TyAnn (subst0 (λ v → B.TyTerm _ v _) (index k) (move-typing h i i′))
                (subst0 (B.TyTerm _ _) (universe k) (move-typing h r r′))
                (move-typing h d d′)
      move-typing h (A.TyConv d c) (i , j) = B.TyConv (move-typing h d i) (C.types h c j)

  open Over Lookup (λ _ e → e) public
