module

public import StableAdams.Geometry.ComplexAnalytic.Unibranch.IdempotentOfGermRing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
public import StableAdams.Analysis.Complex.Polydisc.Osgood
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermRingCriterion
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.NormalUnibranch
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.HypersurfaceComplement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unrestricted affine Riemann existence theorem

`DenseOpenRE` is a theorem under `NormalUnibranch` (`denseOpenRE_of_normalUnibranch`). Hence:

* `riemannExistenceAffine_of_normalUnibranch`: for every affine `Z` locally of finite type over
  `ℂ` (singular, nonreduced, reducible, disconnected or empty), `RiemannExistenceAffine Z`;
* `h1_killing_of_normalUnibranch`: every class in `H¹(Pt Z; 𝔽_p)` dies on a finite étale surjection;
* `riemannExistenceAffine_of_suppliers`, `h1_killing_of_suppliers`: the same from the two
  premises `SCV.SeriesAnalytic` and `GermRingInputs`, which give
  `NormalUnibranch` (`normalUnibranch_of_germRing`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace RDom

open Artin ConstCoh AnalyticLocal AnalyticNormal

/-- **Riemann existence for all affine schemes locally of finite type**, under `NormalUnibranch`. -/
theorem riemannExistenceAffine_of_normalUnibranch (hUB : NormalUnibranch) (Z : Over SpecC)
    [IsAffine Z.left] [LocallyOfFiniteType Z.hom] : RiemannExistenceAffine Z :=
  riemannExistenceAffine_of_cores hUB (denseOpenRE_of_normalUnibranch hUB) Z

/-- **Killing `H¹(Pt Z; 𝔽_p)`**, under `NormalUnibranch`. -/
theorem h1_killing_of_normalUnibranch (hUB : NormalUnibranch) (p : ℕ) [Fact p.Prime]
    (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) 1 c = 0 :=
  h1_killing_of_cores hUB (denseOpenRE_of_normalUnibranch hUB) p Z c

/-- **Riemann existence for all affine schemes locally of finite type**, from `SCV.SeriesAnalytic` and `GermRingInputs`. -/
theorem riemannExistenceAffine_of_suppliers (hSA : SCV.SeriesAnalytic) (h : GermRingInputs)
    (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] : RiemannExistenceAffine Z :=
  riemannExistenceAffine_of_normalUnibranch (normalUnibranch_of_germRing hSA h) Z

/-- **Killing `H¹(Pt Z; 𝔽_p)`**, from `SCV.SeriesAnalytic` and `GermRingInputs`. -/
theorem h1_killing_of_suppliers (hSA : SCV.SeriesAnalytic) (h : GermRingInputs) (p : ℕ)
    [Fact p.Prime] (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) 1 c = 0 :=
  h1_killing_of_normalUnibranch (normalUnibranch_of_germRing hSA h) p Z c

end RDom

end StableAdams.EtaleHomotopyType
