/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConstantOnCover
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteStalk
public import StableAdams.Topology.Sheaves.DirectImage.IsZeroOfVanishingStalks
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SerreLocusRestriction

@[expose] public section

/-!
# Sections as `Ext⁰`, the pushforward `π_* K`, and the empty stratum

* `secExt`, `extRes_secExt`, `res_bijective_iff_extRes`: sections are `Ext⁰(ℤ_U, -)`, compatibly
  with restriction;
* `iso_res_bijective`: bijectivity of restriction passes along an isomorphism of sheaves;
* `pushK`: the pushforward `π_* K` of a sheaf `K` on `AffPt A` along `π : AffPt A ⟶ ℂ^m`;
* `isEmpty_affPt_quot_top`, `isZero_push_of_isEmpty`, `kernelTopIso`: for `J = ⊤` the restriction
  target is zero and `ker(k ⟶ i_* k) ≅ k`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section secs

variable {X : TopCat.{0}} (F : OSh X)

/-- Sections over `U` are `Ext⁰(ℤ_U, F)`. -/
def secExt (U : Opens X) : F.obj.obj (op U) ≃ Ext.{0} (freeOpen U) F 0 :=
  (secEquiv U F).toEquiv.symm.trans (Equiv.ofBijective Ext.mk₀ (Ext.mk₀_bijective _ _))

lemma extRes_secExt {V U : Opens X} (h : V ≤ U) (s : F.obj.obj (op U)) :
    extRes h (secExt F U s) = secExt F V (F.obj.map (homOfLE h).op s) := by
  change (Ext.mk₀ (freeOpenMap (homOfLE h))).comp (Ext.mk₀ ((secEquiv U F).symm s)) (zero_add 0) =
    Ext.mk₀ ((secEquiv V F).symm (F.obj.map (homOfLE h).op s))
  rw [Ext.mk₀_comp_mk₀]
  congr 1
  apply (secEquiv V F).injective
  rw [secEquiv_restr, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **Restriction of sections is bijective iff degree-`0` `extRes` is.** -/
theorem res_bijective_iff_extRes {V U : Opens X} (h : V ≤ U) :
    Function.Bijective (F.obj.map (homOfLE h).op) ↔
      Function.Bijective (extRes h : Ext.{0} (freeOpen U) F 0 → Ext.{0} (freeOpen V) F 0) :=
  bijective_iff_of_square _ _ (secExt F U) (secExt F V) (secExt F U).bijective (secExt F V).bijective
    fun s => (extRes_secExt F h s).symm

/-- **Bijectivity of restriction passes along an isomorphism of sheaves.** -/
theorem iso_res_bijective {F' : OSh X} (ι : F ≅ F') {V U : Opens X} (h : V ≤ U)
    (hb : Function.Bijective (F'.obj.map (homOfLE h).op)) : Function.Bijective (F.obj.map (homOfLE h).op) := by
  have hsq : ∀ s, ι.hom.hom.app (op V) (F.obj.map (homOfLE h).op s) =
      F'.obj.map (homOfLE h).op (ι.hom.hom.app (op U) s) := fun s =>
    congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (ι.hom.hom.naturality (homOfLE h).op)) s
  have bU : Function.Bijective (ι.hom.hom.app (op U)) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  have bV : Function.Bijective (ι.hom.hom.app (op V)) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    exact inferInstance
  exact (bijective_iff_of_square _ _ _ _ bU bV hsq).2 hb

end secs

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {m : ℕ} (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (K : OSh (TopCat.of (AffPt A))) (ι : K ≅ kX k A)

/-- `π_* K`. -/
abbrev pushK : OSh (TopCat.of (Fin m → ℂ)) := (oPush π).obj K

variable (O : Opens (TopCat.of (Fin m → ℂ))) (hOD : (O : Set (Fin m → ℂ)) ⊆ D)

/-! ### The empty stratum -/

omit [Algebra.FiniteType ℂ A] in
lemma isEmpty_affPt_quot_top : IsEmpty (AffPt (A ⧸ (⊤ : Ideal A))) := by
  refine ⟨fun χ => ?_⟩
  have h1 : χ 1 = 1 := map_one χ
  have h0 : (1 : A ⧸ (⊤ : Ideal A)) = 0 := Subsingleton.elim _ _
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **A pushforward from an empty space is zero.** -/
theorem isZero_push_of_isEmpty {Z X : TopCat.{0}} [IsEmpty Z] (i : Z ⟶ X) (G : OSh Z) : IsZero ((oPush i).obj G) :=
  isZero_of_sections_zero fun W r => section_zero_of_locally_zero G ((Opens.map i).obj W) r fun y _ => isEmptyElim y

/-- **For the empty stratum, `ker(k ⟶ i_* k) ≅ k`.** -/
def kernelTopIso (M : AddCommGrpCat.{0}) :
    kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ (⊤ : Ideal A))) M) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj M :=
  have : IsEmpty (TopCat.of (AffPt (A ⧸ (⊤ : Ideal A)))) := isEmpty_affPt_quot_top
  kernelIsoOfEq ((isZero_push_of_isEmpty _ _).eq_of_tgt _ 0) ≪≫ kernelZeroIsoSource

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
