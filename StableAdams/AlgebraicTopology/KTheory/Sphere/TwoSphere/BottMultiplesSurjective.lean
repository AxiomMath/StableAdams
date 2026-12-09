module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.Generation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal S² Bott class generates pointed reduced K₀

This file records surjectivity in the functional form used by
later K-theoretic coefficient calculations.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

/-- Integer multiples of the selected Bott projection fill the pointed
reduced projection-cycle K₀ of the literal Euclidean metric two-sphere. -/
theorem bottReduced_zsmul_surjective :
    Function.Surjective
      (fun k : ℤ => k • bottReducedKZero bottNorth) := by
  intro a
  obtain ⟨k, hk⟩ := bottReduced_cyclic a
  exact ⟨k, hk.symm⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
