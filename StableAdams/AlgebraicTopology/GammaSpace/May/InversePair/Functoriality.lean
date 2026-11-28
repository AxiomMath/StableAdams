module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.FixedSmashHom
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the inverse-pair May Γ-space, and naturality of the forgetful comparison `w`

For `φ : FixedSmashHom P Q` (in particular every simplicial operator of a simplicial family):

* `inv_val_eq`: in an arrow category the inverse of an isomorphism is the unique right-inverse value; hence
  `invCmpVal_pushObj`: a strict functor carries inverse comparisons to inverse comparisons, so `φ` is continuous for the
  inverse-pair topologies (`continuous_pushObjE`, `continuous_pushEnr`);
* `mayMapKE`, `maySingGammaMapKE`, `gradedMapKE`, **`rigHomKE φ : RigSHom (mayRigSKE P) (mayRigSKE Q)`**, functorial;
* **`rigHomW_natural φ`**: `w_P ≫ φ = φ^± ≫ w_Q` as morphisms of Γ-spaces with rigid sections (`W` is the identity on
  records), i.e. `w` is natural in maps of continuous fixed-smash action data.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-! ### Inverse values -/

theorem inv_val_eq {C : ArrowCat.{u}} {X Y : C.Obj} (f : X ⟶ Y) [IsIso f] (m : C.Mor)
    (h₁ : C.tgt (f : ArrowCat.Hom _ X Y).val = C.src m) (e₁ : C.comp (f : ArrowCat.Hom _ X Y).val m h₁ = C.ident X) :
    ((inv f : Y ⟶ X) : ArrowCat.Hom _ Y X).val = m := by
  have hs : C.src m = Y := h₁.symm.trans (f : ArrowCat.Hom _ X Y).tgt_eq
  have ht : C.tgt m = X := (C.tgt_comp _ _ h₁).symm.trans ((congrArg C.tgt e₁).trans (C.tgt_ident X))
  have hg : f ≫ (⟨m, hs, ht⟩ : ArrowCat.Hom _ Y X) = 𝟙 X := ArrowCat.hom_ext e₁
  rw [IsIso.inv_eq_of_hom_inv_id hg]

variable {P Q R : FixedSmashData.{u}} (φ : FixedSmashHom P Q)

/-- **A map of fixed-smash data carries inverse comparisons to inverse comparisons.** -/
theorem invCmpVal_pushObj {A : Type} [DecidableEq A] {a₀ : A} (a : MayObj P.toPermCat A a₀) (S T : RigidSubset A a₀)
    (h : Disj S T) : invCmpVal (φ.toStrict.pushObj a) S T h = φ.morMap (invCmpVal a S T h) := by
  haveI := a.isIso_cmp S T h
  obtain ⟨h₁, -, e₁, -⟩ := cmp_inv_facts (P := P) a S T h
  unfold invCmpVal
  refine inv_val_eq (C := Q.toArrowCat) _ _ ((φ.toStrict.tgt_morMap _).trans ((congrArg φ.obMap h₁).trans
    (φ.toStrict.src_morMap _).symm)) ?_
  change Q.comp (φ.toStrict.morMap (a.cmpVal S T h)) (φ.toStrict.morMap _) _ = Q.ident (φ.obMap (a.ob (S ⊔ T)))
  rw [← φ.toStrict.morMap_comp _ _ h₁, e₁, φ.toStrict.morMap_ident, MayObj.src_cmpVal]
  rfl

/-! ### The inverse-pair May functor -/

variable {A : Type} [DecidableEq A] {a₀ : A}

theorem continuous_pushObjE :
    Continuous fun a : KMayEnrTop P.toKPermCat A a₀ => (show KMayEnrTop Q.toKPermCat A a₀ from
      φ.toStrict.pushObj (show MayObj P.toPermCat A a₀ from a)) := by
  refine continuous_toMayEnrTop _ (fun S => (continuous_obMap φ).comp (continuous_enr_ob S))
    (fun S T h => (continuous_morMap φ).comp (continuous_enr_cmpVal S T h)) (fun S T h => ?_)
  refine (continuous_congr fun a => (invCmpVal_pushObj φ _ S T h).symm).mp ?_
  exact (continuous_morMap φ).comp (continuous_invCmpVal S T h)

theorem continuous_pushArrE :
    Continuous fun f : KMayEnrArrTop P.toKPermCat A a₀ => (show KMayEnrArrTop Q.toKPermCat A a₀ from
      φ.toStrict.pushArr (show MayArr P.toPermCat A a₀ from f)) :=
  continuous_toMayEnrArrTop _ ((continuous_pushObjE φ).comp continuous_enrArrSrc)
    ((continuous_pushObjE φ).comp continuous_enrArrTgt) (fun S => (continuous_morMap φ).comp (continuous_enrCv S))

variable (A a₀) in
/-- **The inverse-pair May internal functor of a map of fixed-smash action data.** -/
def mayMapKE : KArrowFunctor (mayEnrK P.toKPermCat A a₀) (mayEnrK Q.toKPermCat A a₀) where
  obMap a := φ.toStrict.pushObj a
  morMap f := φ.toStrict.pushArr f
  continuous_obMap := continuous_pushObjE φ
  continuous_morMap := continuous_pushArrE φ
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := pushArr_ident φ a
  morMap_comp f g h := pushArr_comp φ f g h

theorem mayMapKE_W : (mayMapKE φ A a₀).comp (WMay Q.toKPermCat A a₀) = (WMay P.toKPermCat A a₀).comp (mayMapK φ A a₀) :=
  rfl

theorem mayMapKE_reindex [Fintype A] {B : Type} [DecidableEq B] (d : A → B) (b₀ : B) :
    (mayReindexEK P.toKPermCat (a₀ := a₀) d b₀).comp (mayMapKE φ B b₀) =
      (mayMapKE φ A a₀).comp (mayReindexEK Q.toKPermCat d b₀) := by
  have h := congrArg (fun F : KArrowFunctor (mayK P.toKPermCat A a₀) (mayK Q.toKPermCat B b₀) => (F.obMap, F.morMap))
    (mayMapK_reindex (a₀ := a₀) φ d b₀)
  exact kfunctor_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **May functoriality of the inverse-pair Γ-space.** -/
def maySingGammaMapKE : maySingGammaE P.toKPermCat ⟶ maySingGammaE Q.toKPermCat where
  hom :=
    { app n := ptSingMap (mayMapKE φ (Fin (n.n + 1)) 0) (mayMapK_unit φ)
      naturality m n f := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => by
        change (mayMapKE φ (Fin (n.n + 1)) 0).singNerveMap.app K
            ((mayEMapAt P.toKPermCat f).singNerveMap.app K σ) =
          (mayEMapAt Q.toKPermCat f).singNerveMap.app K ((mayMapKE φ (Fin (m.n + 1)) 0).singNerveMap.app K σ)
        exact (singNerveMap_comp_apply _ _ K σ).symm.trans
          ((congrArg (fun Φ => (KArrowFunctor.singNerveMap Φ).app K σ) (mayMapKE_reindex φ f.toFun 0)).trans
            (singNerveMap_comp_apply _ _ K σ)))) }

/-- The inverse-pair map over `𝒩`. -/
def gradedMapKE : GradedHom (mayGradedE P) (mayGradedE Q) where
  f := maySingGammaMapKE φ
  grade_f n K σ := congrArg objGrade (gRank_singNerveMap (C := mayECatAt P n) (D := mayECatAt Q n)
    (continuous_rankE (P := P) (n := n)) (rank_arrE P n) (mayMapKE φ (Fin (n + 1)) 0) (rankE Q n) id
    (fun a => rank_pushObj φ a) σ)

/-- **`w` commutes with maps of fixed-smash data** on the underlying Γ-spaces. -/
theorem gradedW_natural : (gradedW P).comp (gradedMapK φ) = (gradedMapKE φ).comp (gradedW Q) := by
  apply GradedHom.ext
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_)))
  change (mayMapK φ (Fin (n.n + 1)) 0).singNerveMap.app K ((WMay P.toKPermCat (Fin (n.n + 1)) 0).singNerveMap.app K σ) =
    (WMay Q.toKPermCat (Fin (n.n + 1)) 0).singNerveMap.app K ((mayMapKE φ (Fin (n.n + 1)) 0).singNerveMap.app K σ)
  exact (singNerveMap_comp_apply _ _ K σ).symm.trans
    ((congrArg (fun Φ => (KArrowFunctor.singNerveMap Φ).app K σ) (mayMapKE_W φ).symm).trans
      (singNerveMap_comp_apply _ _ K σ))

/-! ### Rigid sections -/

variable {I : NatGrade A a₀}

lemma invLabel_pushFwd (a : FwdOb P I) (p : DisjPair A a₀) :
    invLabel (pushFwd φ a) p = φ.fM _ (invLabel a p) :=
  (Q.labelAt_congr (invCmpVal_pushObj φ a.1 p.1.1 p.1.2 p.2) _ ((φ.morGrade_morMap _).trans (inv_grade a p))).trans
    (φ.labelAt_morMap _ _ (inv_grade a p))

theorem continuous_pushEnr : Continuous (pushEnr (I := I) φ) := by
  refine continuous_to_enrOb ((continuous_fwdRec.comp ((continuous_pushFwd φ).comp continuous_W)).prodMk
    (continuous_pi fun p => ?_))
  rw [continuous_unitsP_iff]
  refine ⟨(continuous_cmpLabel p).comp ((continuous_pushFwd φ).comp continuous_W), ?_⟩
  exact ((φ.continuous_fM _).comp (continuous_invLabelE p)).congr fun a =>
    (invLabel_pushFwd φ (show FwdOb P I from a) p).symm

theorem continuous_pushEnrMor : Continuous fun f : EnrMor P I => (show EnrMor Q I from pushMor φ (show FwdMor P I from f)) := by
  refine continuous_to_enrMor ?_
  have e : (fun f : EnrMor P I => enrArrRec (show EnrMor Q I from pushMor φ (show FwdMor P I from f))) =
      fun f => (pushEnr φ (enrSrc f), pushEnr φ (enrTgt f), fun T => φ.fM _ ((show FwdMor P I from f).compLabel T)) :=
    funext fun f => Prod.ext rfl (Prod.ext rfl (funext fun T => compLabel_pushMor φ _ T))
  rw [e]
  exact ((continuous_pushEnr φ).comp continuous_enrSrc).prodMk (((continuous_pushEnr φ).comp continuous_enrTgt).prodMk
    (continuous_pi fun T => (φ.continuous_fM _).comp (continuous_enrCompLabel T)))

variable (I) in
/-- The pushed inverse-pair functor `𝓜_I^{±,P}(A) → 𝓜_I^{±,Q}(A)`. -/
def pushKE : KArrowFunctor (enrK P I) (enrK Q I) where
  obMap := pushEnr φ
  morMap f := show EnrMor Q I from pushMor φ (show FwdMor P I from f)
  continuous_obMap := continuous_pushEnr φ
  continuous_morMap := continuous_pushEnrMor φ
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := Subtype.ext (pushArr_ident φ (show FwdOb P I from a).1)
  morMap_comp f g h := Subtype.ext (pushArr_comp φ (show FwdMor P I from f).1 (show FwdMor P I from g).1
    (congrArg Subtype.val h))

variable [LinearOrder A] [Fintype A]

variable (I) in
/-- The pushed functor on an inverse-pair rigid section. -/
def pushRigidKE (S : RigidSubset A a₀) : KArrowFunctor (rigidK P I S) (rigidK Q I S) :=
  restrictF (pushKE φ I) _ _ _ _ fun a ha => pushFwd_mem φ S (show FwdOb P I from a) ha

theorem fiberIsoE_push {n : ℕ} (J : Vec n) :
    (gradedMapKE φ).fiberMap n J ≫ (fiberIsoE Q J).hom = (fiberIsoE P J).hom ≫ sdiag.map (pushKE φ (toNG J)).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((enrK Q (toNG J)).internalNerve.obj K) K).injective
  ext w
  exact KArrowCat.coords_injective (A := enrK Q (toNG J)) _ (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIsoE_inv_push {n : ℕ} (J : Vec n) :
    (fiberIsoE P J).inv ≫ (gradedMapKE φ).fiberMap n J = sdiag.map (pushKE φ (toNG J)).nerveMap ≫ (fiberIsoE Q J).inv := by
  refine (Iso.eq_comp_inv (fiberIsoE Q J)).2 ?_
  rw [Category.assoc, fiberIsoE_push]
  exact Iso.inv_hom_id_assoc (fiberIsoE P J) _

/-- **A map of fixed-smash data is a morphism of inverse-pair Γ-spaces with rigid sections.** -/
def rigHomKE : RigSHom (mayRigSKE P) (mayRigSKE Q) where
  base := gradedMapKE φ
  φ n J S := sdiag.map (pushRigidKE φ (toNG J) S).nerveMap
  φ_emb n J S := by
    have H : sdiag.map (pushRigidKE φ (toNG J) S).nerveMap ≫
        sdiag.map (inclF (A := enrK Q (toNG J)) (rigidObSet Q (toNG J) S) _ _).nerveMap =
        sdiag.map (inclF (A := enrK P (toNG J)) (rigidObSet P (toNG J) S) _ _).nerveMap ≫
          sdiag.map (pushKE φ (toNG J)).nerveMap :=
      sdiag_comp_eq _ _ _ _ (kfext (fun a => rfl) fun f => rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIsoE Q J).inv) H).trans ((Category.assoc _ _ _).trans
      ((congrArg (rigidEmbE P (toNG J) S ≫ ·) (fiberIsoE_inv_push φ J).symm).trans (Category.assoc _ _ _).symm)))
  φ_natural n J S T g := sdiag_comp_eq _ _ _ _ (kfext (fun a => Subtype.ext (pushFwd_resetFwd φ _ a.1))
    fun f => Subtype.ext (pushMor_resetMor φ _ f.1))

/-- **Naturality of `w`**: `w_P ≫ φ = φ^± ≫ w_Q` as morphisms of Γ-spaces with rigid sections. -/
theorem rigHomW_natural : (rigHomW P).comp (rigHomK φ) = (rigHomKE φ).comp (rigHomW Q) :=
  RigSHom.ext (gradedW_natural φ)

end StableAdams.ConnectiveComplexKTheory.MayGamma
