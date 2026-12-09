module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Factor sets of the full block

`mem_sphSet_univ`: for the full block `Finset.univ`, every point of the sphere `SphT k` lies in
the factor set `sphSet k (decide (t ∈ Finset.univ))`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

theorem mem_sphSet_univ {n : ℕ} (t : Fin n) (k : ℕ) (y : SphT k) :
    y ∈ sphSet k (decide (t ∈ (Finset.univ : Finset (Fin n)))) := by
  rw [decide_eq_true (Finset.mem_univ t)]
  exact Set.mem_univ _

variable (i j : ℕ)

variable (I : Fin 2 → ℕ)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
