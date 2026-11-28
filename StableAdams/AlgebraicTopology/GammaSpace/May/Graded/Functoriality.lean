module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedFunctor
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graded functors induce maps of Γ-spaces with rigid sections

Let `Φ : GradedContPermFunctor P Q` be a graded strict continuous permutative functor between graded categories with
constant symmetry and pointed labels, satisfying the fixed-smash compatibilities `hΦ : FixedCompat hCP hCQ Φ`.

* `pushK hΦ I : 𝓜_I^P(𝐧) → 𝓜_I^Q(𝐧)`: May functoriality `Φ.F.mayMap` as a continuous internal functor of the forward
  models. It is continuous for the forward coherent-family topologies: by `StableAdams/AlgebraicTopology/GammaSpace/May/Graded/TopologyComparison.lean` these agree with the May
  topologies on compactly generated tests, and the forward spaces are compactly generated.
* `pushRigidK hΦ I S`: its restriction to the rigid sections. Fixed records go to fixed records by
  `FixedCompat.mayMap_fixed`.
* `gradedPush hΦ : GradedHom (mayGraded P) (mayGraded Q)`, with underlying map `maySingGammaMap Φ.F`; ranks are
  preserved.
* **`rigSPush hΦ : RigSHom (mayRigS hCP hptP) (mayRigS hCQ hptQ)`**, with section maps `sdiag(pushRigidK)`:
  * `φ_emb`: compatible with the embeddings, through `fiberIso` (`fiberIso_push`);
  * `φ_natural`: compatible with every rigid map, by the reset compatibility `pushFwd_resetFwd` /
    `pushMor_resetMor` of maps of fixed-smash data.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {P Q : GradedTPC.{0}} {hCP : P.ConstantSymmetry} {hptP : PointedLabels P} {hCQ : Q.ConstantSymmetry}
  {hptQ : PointedLabels Q} {Φ : GradedContPermFunctor P Q} (hΦ : FixedCompat hCP hCQ Φ)

theorem grade_obMap' (x : P.Ob) : (P' hCQ hptQ).grade (Φ.F.obMap x) = (P' hCP hptP).grade x :=
  congrArg Sigma.fst (Φ.obEquiv_obMap x)

variable {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {J : NatGrade A a₀}

include hΦ in
theorem gradeI_push {a : MayObj P.toPermCat A a₀} (h : GradeI (P' hCP hptP) J a) :
    GradeI (P' hCQ hptQ) J (Φ.F.toStrictPerm.pushObj a) :=
  fun T => (grade_obMap' (hptP := hptP) (hptQ := hptQ) (a.ob T)).trans (h T)

/-- May functoriality on forward objects. -/
def pushOb (a : FwdOb (P' hCP hptP) J) : FwdOb (P' hCQ hptQ) J :=
  ⟨Φ.F.toStrictPerm.pushObj a.1, gradeI_push hΦ a.2⟩

/-- May functoriality on forward total arrows. -/
def pushArrF (f : FwdMor (P' hCP hptP) J) : FwdMor (P' hCQ hptQ) J :=
  ⟨Φ.F.toStrictPerm.pushArr f.1, gradeI_push hΦ f.2.1, gradeI_push hΦ f.2.2⟩

theorem pushOb_eq (a : FwdOb (P' hCP hptP) J) :
    pushOb hΦ a = pushFwd (hΦ.toHom (hptP := hptP) (hptQ := hptQ)) a :=
  Subtype.ext (hΦ.pushObj_eq a.1).symm

theorem pushArrF_eq (f : FwdMor (P' hCP hptP) J) :
    pushArrF hΦ f = pushMor (hΦ.toHom (hptP := hptP) (hptQ := hptQ)) f :=
  Subtype.ext (hΦ.pushArr_eq f.1).symm

theorem continuous_pushOb : Continuous (pushOb (hptP := hptP) (hptQ := hptQ) (J := J) hΦ) := by
  have hcg : UCompactlyGeneratedSpace.{0} (FwdOb (P' hCP hptP) J) := (fwdK (P' hCP hptP) J).cgOb
  exact toFwdOb_continuous hCQ hptQ ((Φ.F.continuous_pushObj A a₀).comp
    (ofFwdOb_continuous hCP hptP continuous_id)) (fun a => gradeI_push hΦ a.2)

theorem continuous_pushArrF : Continuous (pushArrF (hptP := hptP) (hptQ := hptQ) (J := J) hΦ) := by
  have hcg : UCompactlyGeneratedSpace.{0} (FwdMor (P' hCP hptP) J) := (fwdK (P' hCP hptP) J).cgMor
  exact toFwdMor_continuous hCQ hptQ ((Φ.F.continuous_pushArr A a₀).comp
    (ofFwdMor_continuous hCP hptP continuous_id)) (fun f => gradeI_push hΦ f.2.1) (fun f => gradeI_push hΦ f.2.2)

variable (J) in
/-- **May functoriality as a continuous internal functor of the forward models.** -/
def pushK : KArrowFunctor (fwdK (P' hCP hptP) J) (fwdK (P' hCQ hptQ) J) where
  obMap := pushOb hΦ
  morMap := pushArrF hΦ
  continuous_obMap := continuous_pushOb hΦ
  continuous_morMap := continuous_pushArrF hΦ
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := Subtype.ext ((Φ.F.mayMap A a₀).morMap_ident a.1)
  morMap_comp f g h := Subtype.ext ((Φ.F.mayMap A a₀).morMap_comp f.1 g.1 (congrArg Subtype.val h))

theorem pushOb_fixed (S : RigidSubset A a₀) (a : FwdOb (P' hCP hptP) J) (ha : resetFwd S a = a) :
    resetFwd S (pushOb (hptQ := hptQ) hΦ a) = pushOb (hptQ := hptQ) hΦ a := by
  rw [pushOb_eq]
  exact hΦ.mayMap_fixed S a ha

variable (J) in
/-- **The restriction to the rigid sections.** -/
def pushRigidK (S : RigidSubset A a₀) : KArrowFunctor (fwdRigidK (P' hCP hptP) J S) (fwdRigidK (P' hCQ hptQ) J S) :=
  restrictF (pushK hΦ J) _ _ _ _ fun a ha => pushOb_fixed hΦ S a ha

/-- **The push commutes with every reset.** -/
theorem pushK_resetFwdK (S : RigidSubset A a₀) :
    compK (resetFwdK (P' hCP hptP) J S) (pushK hΦ J) = compK (pushK hΦ J) (resetFwdK (P' hCQ hptQ) J S) :=
  kfext (fun a => (pushOb_eq hΦ _).trans ((pushFwd_resetFwd _ S a).trans (congrArg _ (pushOb_eq hΦ a).symm)))
    fun f => (pushArrF_eq hΦ _).trans ((pushMor_resetMor _ S f).trans (congrArg _ (pushArrF_eq hΦ f).symm))

/-! ### The graded map of May Γ-spaces -/

theorem rank_mayMap (n : ℕ) (a : (mayCatAt P n).Ob) :
    Q.rank n ((arrowOf (mayMapAt Φ.F (FinPt.of n))).obMap a) = P.rank n a :=
  funext fun _ => congrArg Sigma.fst (Φ.obEquiv_obMap _)

/-- **The graded map `B(Φ) : BA_P → BA_Q` over `𝒩`.** -/
def gradedPush (Φ : GradedContPermFunctor P Q) : GradedHom (mayGraded P) (mayGraded Q) where
  f := maySingGammaMap Φ.F
  grade_f n K σ := by
    change objGrade (gRank (C := mayCatAt Q n) (Q.rank n)
      ((arrowOf (mayMapAt Φ.F (FinPt.of n))).singNerveMap.app K σ)) = objGrade (simplexRank P σ)
    exact congrArg objGrade (gRank_singNerveMap (C := mayCatAt P n) (D := mayCatAt Q n)
      (GradedTPC.continuous_rank (P := P) (n := n)) (rank_arr P n) _ (Q.rank n) id (rank_mayMap n) σ)

/-! ### Compatibility with the fiber identification -/

theorem fiberIso_push {n : ℕ} (I : Vec n) :
    (gradedPush Φ).fiberMap n I ≫ (fiberIso Q hCQ hptQ I).hom =
      (fiberIso P hCP hptP I).hom ≫ sdiag.map (pushK hΦ (toNG I)).nerveMap := by
  ext K x
  apply (TopCat.toSSetObjEquiv ((fwdKI hCQ hptQ I).internalNerve.obj K) K).injective
  ext w
  exact KBar.KArrowCat.coords_injective (A := fwdKI hCQ hptQ I) _
    (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))

theorem fiberIso_inv_push {n : ℕ} (I : Vec n) :
    (fiberIso P hCP hptP I).inv ≫ (gradedPush Φ).fiberMap n I =
      sdiag.map (pushK hΦ (toNG I)).nerveMap ≫ (fiberIso Q hCQ hptQ I).inv := by
  refine (Iso.eq_comp_inv (fiberIso Q hCQ hptQ I)).2 ?_
  rw [Category.assoc, fiberIso_push]
  exact Iso.inv_hom_id_assoc (fiberIso P hCP hptP I) _

/-! ### The map of rigid sections -/

/-- **`Φ` induces a morphism of Γ-spaces with rigid sections.** -/
def rigSPush : RigSHom (mayRigS hCP hptP) (mayRigS hCQ hptQ) where
  base := gradedPush Φ
  φ n I S := sdiag.map (pushRigidK hΦ (toNG I) S).nerveMap
  φ_emb n I S := by
    have e1 : sdiag.map (pushRigidK hΦ (toNG I) S).nerveMap ≫ rigidEmb (P' hCQ hptQ) (toNG I) S =
        rigidEmb (P' hCP hptP) (toNG I) S ≫ sdiag.map (pushK hΦ (toNG I)).nerveMap :=
      sdiag_comp_eq _ _ _ _ (kfext (fun _ => rfl) fun _ => rfl)
    change sdiag.map (pushRigidK hΦ (toNG I) S).nerveMap ≫ rigidEmb (P' hCQ hptQ) (toNG I) S ≫
        (fiberIso Q hCQ hptQ I).inv =
      (rigidEmb (P' hCP hptP) (toNG I) S ≫ (fiberIso P hCP hptP I).inv) ≫ (gradedPush Φ).fiberMap n I
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIso Q hCQ hptQ I).inv) e1).trans
      ((Category.assoc _ _ _).trans ((congrArg (rigidEmb (P' hCP hptP) (toNG I) S ≫ ·)
        (fiberIso_inv_push hΦ I).symm).trans (Category.assoc _ _ _).symm)))
  φ_natural n I {S T} g := by
    change sdiag.map (rigMap (P' hCP hptP) (toNG I) g).nerveMap ≫ sdiag.map (pushRigidK hΦ (toNG I) T).nerveMap =
      sdiag.map (pushRigidK hΦ (toNG I) S).nerveMap ≫ sdiag.map (rigMap (P' hCQ hptQ) (toNG I) g).nerveMap
    refine sdiag_comp_eq _ _ _ _ (kfext (fun a => Subtype.ext ?_) fun f => Subtype.ext ?_)
    · exact congrArg (fun F : KArrowFunctor _ _ => F.obMap a.1) (pushK_resetFwdK hΦ (suppRS g))
    · exact congrArg (fun F : KArrowFunctor _ _ => F.morMap f.1) (pushK_resetFwdK hΦ (suppRS g))

/-- The morphism in the category `RigSObj`. -/
def rigSObjPush : mayRigSObj hCP hptP ⟶ mayRigSObj hCQ hptQ := rigSPush hΦ

/-! ### The chosen constant symmetry labels -/

theorem choose_constantSymmetry {R : GradedTPC.{0}} (hC : R.ConstantSymmetry) (i j : ℕ) :
    ((Classical.choose hC) i j : R.G (i + j)) = R.sig i j (R.pt i) (R.pt j) :=
  (Classical.choose_spec hC i j (R.pt i) (R.pt j)).symm

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
