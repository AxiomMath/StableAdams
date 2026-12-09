module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.Topology.ContinuousMap.Sigma
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitSigmaPi
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev singReal : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet

section SingularCoproduct

variable {J : Type u} (T : J → TopCat.{u})

private abbrev topSigmaIncl (j : J) : T j ⟶ TopCat.of (Σ i, T i) :=
  TopCat.ofHom (ContinuousMap.sigmaMk (X := fun i => (T i : Type u)) j)

private def singSigmaMap : sigmaSSet (fun i => TopCat.toSSet.obj (T i)) ⟶
    TopCat.toSSet.obj (TopCat.of (Σ i, T i)) where
  app K := TypeCat.ofHom fun q => (TopCat.toSSet.map (topSigmaIncl T q.1)).app K q.2
  naturality K L θ := by
    ext ⟨i, x⟩
    exact (NatTrans.naturality_apply (TopCat.toSSet.map (topSigmaIncl T i)) θ x).symm

private theorem singSigmaMap_ι (i : J) :
    sigmaSSetι (fun j => TopCat.toSSet.obj (T j)) i ≫ singSigmaMap T =
      TopCat.toSSet.map (topSigmaIncl T i) := rfl

private theorem singSigmaMap_equiv (K : SimplexCategoryᵒᵖ) (j : J)
    (x : (TopCat.toSSet.obj (T j)).obj K) :
    (TopCat.of (Σ i, T i)).toSSetObjEquivSet K ((singSigmaMap T).app K ⟨j, x⟩) =
      (ContinuousMap.sigmaMk j).comp ((T j).toSSetObjEquivSet K x) := rfl

private theorem isIso_singSigmaMap : IsIso (singSigmaMap T) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  induction K using Opposite.rec with | op K =>
  induction K using SimplexCategory.rec with | _ m =>
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have e := congrArg ((TopCat.of (Σ k, T k)).toSSetObjEquivSet _) h
    rw [singSigmaMap_equiv, singSigmaMap_equiv] at e
    have htag := ContinuousMap.isEmbedding_sigmaMk_comp
      (X := stdSimplex ℝ (Fin (m + 1))) (Y := fun k => T k)
      |>.injective (a₁ := ⟨i, (T i).toSSetObjEquivSet _ x⟩) (a₂ := ⟨j, (T j).toSSetObjEquivSet _ y⟩) e
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj htag
    exact Sigma.ext rfl (heq_of_eq (((T i).toSSetObjEquivSet _).injective (eq_of_heq hx)))
  · intro y
    obtain ⟨i, f, hf⟩ :=
      ContinuousMap.exists_lift_sigma ((TopCat.of (Σ k, T k)).toSSetObjEquivSet _ y)
    refine ⟨⟨i, (T i).toSSetObjEquivSet _ |>.symm f⟩, ?_⟩
    apply ((TopCat.of (Σ k, T k)).toSSetObjEquivSet _).injective
    rw [singSigmaMap_equiv, Equiv.apply_symm_apply, ← hf]

end SingularCoproduct

section RealizedCoproduct

variable {J : Type u} (Z : J → SSet.{u}) {Y : SSet.{u}} (e : sigmaSSet Z ≅ Y)

private abbrev toRealSigma : TopCat.of (Σ i, SSet.toTop.obj (Z i)) ⟶ SSet.toTop.obj Y :=
  realizationSigmaHom Z ≫ SSet.toTop.map ((sigmaIsoSigmaSSet Z).hom ≫ e.hom)

private def singRealSigmaMap : sigmaSSet (fun j => singReal.obj (Z j)) ⟶ singReal.obj Y :=
  singSigmaMap (fun j => SSet.toTop.obj (Z j)) ≫ TopCat.toSSet.map (toRealSigma Z e)

private theorem isIso_singRealSigmaMap : IsIso (singRealSigmaMap Z e) := by
  haveI := isIso_singSigmaMap (fun j => SSet.toTop.obj (Z j))
  unfold singRealSigmaMap
  infer_instance

private theorem singRealSigmaMap_ι (j : J) :
    sigmaSSetι (fun i => singReal.obj (Z i)) j ≫ singRealSigmaMap Z e =
      singReal.map (sigmaSSetι Z j ≫ e.hom) := by
  have hι : topSigmaIncl (fun i => SSet.toTop.obj (Z i)) j ≫ realizationSigmaHom Z =
      SSet.toTop.map (Sigma.ι Z j) := by
    apply ConcreteCategory.hom_ext
    intro x
    exact realizationSigmaHom_apply Z j x
  have hsing :
      sigmaSSetι (fun i => singReal.obj (Z i)) j ≫ singSigmaMap (fun i => SSet.toTop.obj (Z i)) =
        TopCat.toSSet.map (topSigmaIncl (fun i => SSet.toTop.obj (Z i)) j) :=
    singSigmaMap_ι (fun i => SSet.toTop.obj (Z i)) j
  rw [singRealSigmaMap, ← Category.assoc, hsing, ← TopCat.toSSet.map_comp]
  change TopCat.toSSet.map (topSigmaIncl (fun i => SSet.toTop.obj (Z i)) j ≫
    realizationSigmaHom Z ≫ SSet.toTop.map ((sigmaIsoSigmaSSet Z).hom ≫ e.hom)) = _
  rw [← Category.assoc, hι, ← SSet.toTop.map_comp, ι_sigmaIsoSigmaSSet_hom_assoc] <;> rfl

end RealizedCoproduct

private def gradeSumSigmaIso (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (n : ℕ) :
    zeroRigidBarGradeSum A X n ≅
      sigmaSSet (fun I : ULift.{u} (Vec n) => (rigidBar A X I.down (zeroRS n)).singNerve) where
  hom :=
    { app _ := TypeCat.ofHom fun q => ⟨⟨q.1⟩, q.2⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := TypeCat.ofHom fun q => ⟨q.1.down, q.2⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (h : IsSectioned X A)

private abbrev hR : IsSectioned X (RF.obj A) :=
  (StableAdams.SectionedFibrationInvariance.replacement_isSectioned_iff A h.fibration X).1 h

end StableAdams.SectionedFibrationClassification.CBar
