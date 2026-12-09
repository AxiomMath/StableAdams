module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.SphereAddTwo
import StableAdams.AlgebraicTopology.KTheory.Sphere.Circle.Vanishing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Literal odd-sphere finite-projection K₀ vanishing

The S¹ and S³ bases are unconditional. The generic sphere-by-Bott cofiber
step propagates vanishing two dimensions upward whenever the actual forward
finite-projection Bott map is surjective on the preceding odd sphere.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleBottSmash
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- The exact remaining Bott premise for an odd-sphere induction. -/
def PositiveOddSphereBottSurjectivity : Prop :=
  ∀ m : ℕ,
    Function.Surjective (bottSplittingForward (Sphere (2 * m + 1)))

/-- All literal odd-sphere reduced finite-projection groups vanish if the
actual Bott forward maps are onto on preceding odd spheres. -/
theorem reducedKZero_oddSphere_zero_of_forward_surjective
    (hsurj : PositiveOddSphereBottSurjectivity) (m : ℕ) :
    ∀ z : ReducedKZeroSpace (Sphere (2 * m + 1))
      (spherePoint (2 * m + 1)), z = 0 := by
  induction m with
  | zero =>
      simpa using literalSphereOne_reducedKZero_eq_zero
  | succ m ih =>
      have hstep := reducedKZero_sphere_add_two_zero_of_forward_surjective
        (2 * m + 1) (by omega) (spherePoint (2 * m + 1)) ih (hsurj m)
      have hdim : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hdim]
      exact hstep

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
