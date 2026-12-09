module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The GL-side face-fusion pre-space

For a total dimension `N`:

* `Comp N`: block compositions `(n, d)` with `∑ d = N`;
* **`PreZ N`**: the pre-space `Σ_c (GL_N × BStr d) × Par n` of `N`-framed block strings with cube
  parameters;
* `rad_cvec_of_heq`: mapping-cone points that are equal across an equality of dimensions have
  equal radii and cone vectors.
-/

open Topology MulOpposite Matrix unitInterval CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-- Block compositions of `N`. -/
abbrev Comp (N : ℕ) := Σ n : ℕ, {d : Fin n → ℕ // ∑ i, d i = N}

/-- **The pre-space of `N`-framed block strings with cube parameters.** -/
abbrev PreZ (N : ℕ) := Σ c : Comp N, (GL (Fin N) ℂ × BStr c.2.1) × Par c.1

variable {N : ℕ}

/-- Equal radii and cone vectors across a dimension equality. -/
theorem rad_cvec_of_heq {k k' : ℕ} (hk : k = k') (z : StableAdams.SimplicialSpaceRealization.MCone (iota k))
    (z' : StableAdams.SimplicialSpaceRealization.MCone (iota k')) (h : HEq z z') :
    (rad z : ℝ) = rad z' ∧ ∀ j, cvec z j = cvec z' (Fin.cast hk j) := by
  subst hk
  cases h
  exact ⟨rfl, fun j => rfl⟩

end StableAdams.ArithmeticFractureSquare.Coherent
