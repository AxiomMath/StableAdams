module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invertible matrices fix the basepoint of the sphere

`actX_ptX`: the action `actX` of an invertible matrix `a` on the sphere `SphX i` fixes the
basepoint `ptX i`.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification Topology CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Sphere actions -/

theorem actX_ptX {i : ℕ} (a : MatrixUnits i) : actX (ptX i) a = ptX i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; exact Subsingleton.elim _ _
  · exact Subtype.ext (by
      change compactAct a⁻¹ (ptX i).1 = (ptX i).1
      rw [ptX_pos h]; rfl)

end StableAdams.ConnectiveComplexKTheory.Graded
