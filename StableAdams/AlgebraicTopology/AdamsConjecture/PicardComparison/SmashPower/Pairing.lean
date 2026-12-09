module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplexParametrizedFamily
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedData
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (Y : PtSSet.{0})

def mayRealPower (n : ℕ) : PtTop.{0} := ⟨TopCat.of (RV Y n), rpt Y n⟩

def maySingularTensorValue {i j : ℕ} (U : SimplexCategoryᵒᵖ)
    (x : (PtTop.sing (mayRealPower Y i)).obj U) (y : (PtTop.sing (mayRealPower Y j)).obj U) :
    (PtTop.sing (mayRealPower Y (i + j))).obj U :=
  ((mayRealPower Y (i + j)).X.toSSetObjEquivSet U).symm
    ⟨fun z ↦ tV Y ((mayRealPower Y i).X.toSSetObjEquivSet U x z)
      ((mayRealPower Y j).X.toSSetObjEquivSet U y z),
      (continuous_tV Y i j).comp (StableAdams.ConnectiveComplexKTheory.ContData.continuous_toKSpace
        (((mayRealPower Y i).X.toSSetObjEquivSet U x).continuous.prodMk
          ((mayRealPower Y j).X.toSSetObjEquivSet U y).continuous))⟩

theorem maySingularTensorValue_read {i j : ℕ} (U : SimplexCategoryᵒᵖ)
    (x : (PtTop.sing (mayRealPower Y i)).obj U) (y : (PtTop.sing (mayRealPower Y j)).obj U)
    (z : simplexParameter U.unop.len) :
    (mayRealPower Y (i + j)).X.toSSetObjEquivSet U (maySingularTensorValue Y U x y) z =
      tV Y ((mayRealPower Y i).X.toSSetObjEquivSet U x z)
        ((mayRealPower Y j).X.toSSetObjEquivSet U y z) := by
  simp only [maySingularTensorValue, Equiv.apply_symm_apply]
  rfl

theorem maySingularTensorValue_natural {i j : ℕ} {U V : SimplexCategoryᵒᵖ}
    (θ : U ⟶ V) (x : (PtTop.sing (mayRealPower Y i)).obj U)
    (y : (PtTop.sing (mayRealPower Y j)).obj U) :
    maySingularTensorValue Y V
      (((PtTop.sing (mayRealPower Y i)).map θ).toFun x)
      (((PtTop.sing (mayRealPower Y j)).map θ).toFun y) =
      ((PtTop.sing (mayRealPower Y (i + j))).map θ).toFun (maySingularTensorValue Y U x y) := by
  apply ((mayRealPower Y (i + j)).X.toSSetObjEquivSet V).injective
  apply ContinuousMap.ext
  intro z
  rw [maySingularTensorValue_read]
  change tV Y ((mayRealPower Y i).X.toSSetObjEquivSet V
      ((TopCat.toSSet.obj _).map θ x) z)
      ((mayRealPower Y j).X.toSSetObjEquivSet V ((TopCat.toSSet.obj _).map θ y) z) =
    (mayRealPower Y (i + j)).X.toSSetObjEquivSet V
      ((TopCat.toSSet.obj _).map θ (maySingularTensorValue Y U x y)) z
  have ha := TopCat.toSSetObjEquivSet_naturality_apply (X := (mayRealPower Y i).X) θ.unop
    (show (TopCat.toSSet.obj (mayRealPower Y i).X).obj U from x) z
  have hb := TopCat.toSSetObjEquivSet_naturality_apply (X := (mayRealPower Y j).X) θ.unop
    (show (TopCat.toSSet.obj (mayRealPower Y j).X).obj U from y) z
  have hc := TopCat.toSSetObjEquivSet_naturality_apply (X := (mayRealPower Y (i + j)).X) θ.unop
    (show (TopCat.toSSet.obj (mayRealPower Y (i + j)).X).obj U from maySingularTensorValue Y U x y) z
  exact (congrArg₂ (tV Y (i := i) (j := j)) ha hb).trans
    ((maySingularTensorValue_read Y U x y _).symm.trans hc.symm)

def maySingularTensor {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    smash (PtTop.sing (mayRealPower Y i)) (PtTop.sing (mayRealPower Y j)) ⟶
      PtTop.sing (mayRealPower Y (i + j)) where
  app U := PointedSmash.lift (maySingularTensorValue Y U)
    (fun y ↦ by
      apply ((mayRealPower Y (i + j)).X.toSSetObjEquivSet U).injective
      apply ContinuousMap.ext
      intro z
      rw [maySingularTensorValue_read]
      exact tV_pt_left hi hj _)
    (fun x ↦ by
      apply ((mayRealPower Y (i + j)).X.toSSetObjEquivSet U).injective
      apply ContinuousMap.ext
      intro z
      rw [maySingularTensorValue_read]
      exact tV_pt_right hi hj _)
  naturality {U V} θ := PointedSmash.hom_ext fun x y ↦ maySingularTensorValue_natural Y θ x y

end StableAdams.EvenPicardSpectrum.MayRectification
