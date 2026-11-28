module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkSmashPower
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLiftSimplex
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.SectionedFibrationClassification.SmashPow StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.PtSSet (toSSet ptSimplex)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem smallPowerTensorHomeo_simplex (n : ℕ) {q : ℕ}
    (x : (toSSet.obj (FX X (n + 1))) _⦋q⦌) (t : stdSimplex ℝ (Fin (q + 1))) :
    smallPowerTensorHomeo X n (simplex x t) =
      simplex (K := toSSet.obj (FX (smallPointed X) (n + 1)))
        (Equiv.optionCongr (smallTuple X (n + 1) (op ⦋q⦌)) x) t := by
  change realULiftHomeo.{u, 0} _
      ((SSet.toTop.map (smallPowerTensorIso X n).hom) (simplex x t)) = _
  rw [simplex_naturality]
  exact realULiftHomeo_simplex _ _ t

theorem smallPowerTensorHomeo_point (n : ℕ) :
    smallPowerTensorHomeo X n (rpt X (n + 1)) = rpt (smallPointed X) (n + 1) := by
  rw [rpt_eq_simplex (X := X) (n + 1) 0 default, smallPowerTensorHomeo_simplex,
    rpt_eq_simplex (X := smallPointed X) (n + 1) 0 default]
  rfl

theorem smallPowerTensorHomeo_mul (i j : ℕ) (x : RV X (i + 1)) (y : RV X (j + 1)) :
    smallPowerTensorHomeo X (i + 1 + j) (tV X (i := i + 1) (j := j + 1) x y) =
      tV (smallPointed X) (i := i + 1) (j := j + 1)
        (smallPowerTensorHomeo X i x) (smallPowerTensorHomeo X j y) := by
  obtain ⟨q, a, b, t, rfl, rfl⟩ := pair_rep x y
  rw [tV_simplex (i := i + 1) (j := j + 1), smallPowerTensorHomeo_simplex,
    smallPowerTensorHomeo_simplex, smallPowerTensorHomeo_simplex]
  let a' : (toSSet.obj (FX (smallPointed X) (i + 1))) _⦋q⦌ :=
    Equiv.optionCongr (smallTuple X (i + 1) (op ⦋q⦌)) a
  let b' : (toSSet.obj (FX (smallPointed X) (j + 1))) _⦋q⦌ :=
    Equiv.optionCongr (smallTuple X (j + 1) (op ⦋q⦌)) b
  exact (congrArg (fun z ↦ simplex (K := toSSet.obj (FX (smallPointed X) (i + 1 + (j + 1)))) z t)
    (smallTuple_multiplication X a b)).trans
    (tV_simplex (X := smallPointed X) (i := i + 1) (j := j + 1) a' b' t).symm

end StableAdams.EvenPicardSpectrum.MayRectification
