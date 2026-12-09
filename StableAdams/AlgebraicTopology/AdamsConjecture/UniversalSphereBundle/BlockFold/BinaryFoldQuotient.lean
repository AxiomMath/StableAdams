module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.GradedSmash
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint absorbs the block smash

**`tT_base_left`**, **`tT_base_right`**: in positive rank the basepoint absorbs the actual block
smash `tT`, `∞ ∧ y = ∞` and `x ∧ ∞ = ∞` (`csSmash_infty_left`, `csSmash_infty_right`); in rank zero
`𝕊^0` is the unit instead (`tT_zero_right`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- **The basepoint absorbs the block smash on the left** (positive rank). -/
theorem tT_base_left (i j : ℕ) (hi : 0 < i) (y : SphT j) : tT i j (sphBase i, y) = sphBase (i + j) := by
  change toT (i + j) (tXs (ofT i (sphBase i)) (ofT j y)) = _
  rw [ofT_base, ← toT_pt]
  congr 1
  refine Subtype.ext ?_
  change csSmash i j ((ptX i).1, (ofT j y).1) = (ptX (i + j)).1
  rw [ptX_pos hi, csSmash_infty_left, ptX_pos (by omega)]

/-- **The basepoint absorbs the block smash on the right** (positive rank). -/
theorem tT_base_right (i j : ℕ) (hj : 0 < j) (x : SphT i) : tT i j (x, sphBase j) = sphBase (i + j) := by
  change toT (i + j) (tXs (ofT i x) (ofT j (sphBase j))) = _
  rw [ofT_base, ← toT_pt]
  congr 1
  refine Subtype.ext ?_
  change csSmash i j ((ofT i x).1, (ptX j).1) = (ptX (i + j)).1
  rw [ptX_pos hj, csSmash_infty_right, ptX_pos (by omega)]

variable (I : Fin 2 → ℕ)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
