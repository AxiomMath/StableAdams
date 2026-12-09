module

public import StableAdams.Geometry.Manifold.PontryaginThom.RegularFiber
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Covering.Basic
import StableAdams.Geometry.Manifold.Sard.CriticalSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Finiteness of the diagonal regular fiber

At a point of the northern fiber, the horizontal derivative is a surjective
endomorphism of a finite-dimensional real vector space and hence invertible.
The inverse function theorem isolates every fiber point.  Compactness from the
collar then turns discreteness into finiteness.
-/

noncomputable section

open Function Set
open scoped ContDiff

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

namespace DiagonalRegularValueData

variable {d : ℕ} {z : DiagonalSpherePi d} (B : DiagonalRegularValueData d z)

private lemma horizontal_derivative_det_ne_zero
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : diagonalHMapE B.approx x = B.y) :
    (fderiv ℝ (diagonalHMapE B.approx) x).det ≠ 0 := by
  intro hdet
  have hsurj : Function.Surjective (fderiv ℝ (diagonalHMapE B.approx) x) :=
    B.regular_y x hx
  have hrange : LinearMap.range
      ((fderiv ℝ (diagonalHMapE B.approx) x) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hlt := LinearMap.range_lt_top_of_det_eq_zero
    (f := (fderiv ℝ (diagonalHMapE B.approx) x).toLinearMap) hdet
  rw [hrange] at hlt
  exact lt_irrefl _ hlt

private lemma local_chart_at_northFiber
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B.northFiber) :
    ∃ φ : OpenPartialHomeomorph
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      x ∈ φ.source ∧ φ = diagonalHMapE B.approx := by
  have hh : diagonalHMapE B.approx x = B.y :=
    B.northFiber_subset_horizontal hx
  let L := fderiv ℝ (diagonalHMapE B.approx) x
  have hdet : L.det ≠ 0 := B.horizontal_derivative_det_ne_zero hh
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L.toContinuousLinearEquivOfDetNeZero hdet
  have hf : HasFDerivAt (diagonalHMapE B.approx) (e :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x := by
    have hbase : HasFDerivAt (diagonalHMapE B.approx) L x :=
      (contDiff_diagonalHMapE B.approx).differentiable infty_ne_zero
        |>.differentiableAt.hasFDerivAt
    simpa [e, L] using hbase
  have hsmooth : ContDiffAt ℝ ∞ (diagonalHMapE B.approx) x :=
    (contDiff_diagonalHMapE B.approx).contDiffAt
  let φ := hsmooth.toOpenPartialHomeomorph (diagonalHMapE B.approx) hf (by simp)
  refine ⟨φ, ?_, ?_⟩
  · exact hsmooth.mem_toOpenPartialHomeomorph_source hf (by simp)
  · exact hsmooth.toOpenPartialHomeomorph_coe hf (by simp)

lemma northFiber_isDiscrete : IsDiscrete B.northFiber := by
  apply IsDiscrete.of_openPartialHomeomorph (diagonalHMapE B.approx)
  · intro x hx
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
      (B.northFiber_subset_horizontal hx))
  · intro x hx
    exact B.local_chart_at_northFiber hx

/-- The northern regular fiber is finite. -/
theorem northFiber_finite (hd : 0 < d) : B.northFiber.Finite :=
  (B.northFiber_isCompact hd).finite B.northFiber_isDiscrete

end DiagonalRegularValueData

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
