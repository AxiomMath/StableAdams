module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separated finite-type analytic point spaces are Hausdorff, locally compact and compactly
generated
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

lemma locallyCompact_chartPt [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    LocallyCompactSpace (ChartPt s U) := by
  letI := secAlg s U
  have hft : Algebra.FiniteType ℂ Γ(X, U) := finiteType_chart s hU
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  exact (AffPt.finite_type_affine_point_closed_locus q hq).2.2.2.2

end StableAdams.AlgebraicPermutativeCategories
