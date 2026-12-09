module

public import StableAdams.Geometry.ComplexAnalytic.Unibranch.IdempotentOfGermRing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
public import StableAdams.Analysis.Complex.Polydisc.Osgood
public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.UniqueFactorization
public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.SeriesAnalytic
public import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermRingCriterion
public import StableAdams.Geometry.ComplexAnalytic.Unibranch.FactorialFlatCriterion
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.AffineOfNormalUnibranch
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional Riemann existence, `DenseOpenRE` and `H¹` killing

The two analytic premises are discharged:

* `SCV.SeriesAnalytic` by `StableAdams.AlgebraicPermutativeCategories.GermAlgebra.seriesAnalytic` (literally the same body);
* `GermRingInputs` by `AnalyticNormal.germRingInputs_of_ufd_flat` applied to
  `StableAdams.AlgebraicPermutativeCategories.GermAlgebra.anGermAt_ufd` and `StableAdams.AlgebraicPermutativeCategories.GermAlgebra.flat_polyAt` (scalar action
  `(polyAt y).toRingHom.toAlgebra`).

Consequently `NormalUnibranch`, `DenseOpenRE`, `RiemannExistenceAffine Z` for every affine `Z` locally
of finite type over `ℂ`, and the killing of `H¹(Pt Z; 𝔽_p)` by a finite étale surjection hold with no
premise.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace RDom

open Artin ConstCoh AnalyticLocal AnalyticNormal

/-- The series interface, from `seriesAnalytic`. -/
theorem seriesAnalytic_delivered : SCV.SeriesAnalytic := StableAdams.AlgebraicPermutativeCategories.GermAlgebra.seriesAnalytic

/-- The germ ring inputs, from the factoriality and flatness of `anGermAt`. -/
theorem germRingInputs_delivered : GermRingInputs :=
  germRingInputs_of_ufd_flat (fun _ y => StableAdams.AlgebraicPermutativeCategories.GermAlgebra.anGermAt_ufd y)
    (fun _ y => StableAdams.AlgebraicPermutativeCategories.GermAlgebra.flat_polyAt y)

/-- **Normal points are analytically unibranch** (unconditional). -/
theorem normalUnibranch : NormalUnibranch :=
  normalUnibranch_of_germRing seriesAnalytic_delivered germRingInputs_delivered

/-- **Riemann existence for every affine scheme locally of finite type over `ℂ`** (unconditional). -/
theorem riemannExistenceAffine (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    RiemannExistenceAffine Z :=
  riemannExistenceAffine_of_suppliers seriesAnalytic_delivered germRingInputs_delivered Z

/-- **Killing `H¹(Pt Z; 𝔽_p)` by a finite étale surjection** (unconditional). -/
theorem h1_killing (p : ℕ) [Fact p.Prime] (Z : Over SpecC) [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) 1 c = 0 :=
  h1_killing_of_suppliers seriesAnalytic_delivered germRingInputs_delivered p Z c

end RDom

end StableAdams.EtaleHomotopyType
