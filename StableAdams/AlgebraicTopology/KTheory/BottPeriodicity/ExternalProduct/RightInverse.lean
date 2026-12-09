module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.LeftInverse
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.ClutchClass
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.RightInverseOfClutch
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reverse Bott splitting composite for every virtual projection class

The finite clutch equation is now available for every genuine projection
family, so the checked conditional group assembly applies with no premise.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
  [LocallyCompactSpace X]

/-- The north-slice and signed-transition-index inverse candidate is a right
inverse of the genuine external Bott splitting map on all K₀ classes. -/
theorem bottSplittingForward_inverseCandidate_eq_id :
    (bottSplittingForward X).comp (bottSplittingInverseCandidate (X := X)) =
      AddMonoidHom.id (KZeroSpace (X × SphereTwo)) :=
  bottSplittingForward_inverseCandidate_eq_id_of_clutch
    (allParametricClutchBottClasses (X := X))

/-- The candidate reconstructs every virtual finite-projection class on the
product with the literal Bott sphere. -/
theorem bottSplittingForward_inverseCandidate (q : KZeroSpace (X × SphereTwo)) :
    bottSplittingForward X (bottSplittingInverseCandidate q) = q := by
  exact DFunLike.congr_fun (bottSplittingForward_inverseCandidate_eq_id (X := X)) q

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
