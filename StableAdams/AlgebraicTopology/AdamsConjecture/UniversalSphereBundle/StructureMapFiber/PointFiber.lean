module

public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of a realization lie over simplices

`exists_point_simplex`: every point of the realization `|B|` of a simplicial set `B` has the form
`|τ| z` for a simplex `τ : Δ[n] ⟶ B` and a point `z ∈ |Δ[n]|`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
 StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- Every point of a realization lies over some simplex. -/
theorem exists_point_simplex {B : SSet.{0}} (x : |B|) :
    ∃ (n : ℕ) (s : B _⦋n⦌) (z : |(Δ[n] : SSet.{0})|), SSet.toTop.map (SSet.yonedaEquiv.symm s) z = x := by
  obtain ⟨n, s, w, rfl⟩ := exists_simplex x
  exact ⟨n, s, stdSimplexHomeo n w, (simplex_eq_map s w).symm⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
