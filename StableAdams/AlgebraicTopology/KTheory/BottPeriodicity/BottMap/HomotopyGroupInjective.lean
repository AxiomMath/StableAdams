module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Basic
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Sphere.CubeQuotient.Collapse
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.HalfExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube sphere `Iⁿ⁺¹/∂` is Hausdorff

**`t2_csph`**: the cube sphere `CSph (n + 1)` is Hausdorff. The boundary of the cube is closed
(`isClosed_cubeBoundary`), and `StableAdams.CubeQuotientSphere.quotientCollapseHomeomorph`
identifies the quotient with the one-point compactification of the complement of the boundary.
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The cube sphere is Hausdorff -/

instance t2_csph (n : ℕ) : T2Space (CSph (n + 1)) := by
  have hb : (Cube.boundary (Fin (n + 1))).Nonempty := ⟨fun _ => 0, ⟨0, Or.inl rfl⟩⟩
  let _ : LocallyCompactSpace ↥(Cube.boundary (Fin (n + 1)))ᶜ :=
    (isClosed_cubeBoundary _).isOpen_compl.locallyCompactSpace
  exact (StableAdams.CubeQuotientSphere.quotientCollapseHomeomorph (Cube.boundary (Fin (n + 1))) (bdRel (n + 1))
    (fun _ _ => Iff.rfl) (isClosed_cubeBoundary _) hb).isEmbedding.t2Space

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
