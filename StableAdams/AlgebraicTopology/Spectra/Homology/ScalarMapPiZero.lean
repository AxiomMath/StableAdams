module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.AddEquiv
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexCoordinateLinear
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Multiplication by `r` is the scalar `r` on the actual coefficient chart
-/

open CategoryTheory Limits MonoidalCategory MonObj Opposite Simplicial

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
  StableAdams.EilenbergMacLaneRingSpectrum StableAdams.EilenbergMacLanePiZero StableAdams.ArithmeticFractureSquare.ReducedFree

attribute [-instance] CategoryTheory.catToReflQuiver

variable {R : Type} [CommRing R] (r : R)

/-- **Postcomposition with `multSp r` multiplies the chart coordinate by `r`.** -/
theorem normalized_post (f : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R) :
    normalized R (cls (f ≫ multSp r)) = r * normalized R (cls f) := by
  rw [normalized_strict, normalized_strict, ← Category.assoc, Adjunction.homEquiv_naturality_right]
  rw [← coordinateLinear_apply, ← coordinateLinear_apply]
  exact (coordinateLinear R).map_smul r _

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
