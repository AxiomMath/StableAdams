module

import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.Pi2SingularTelescope
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquiv
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Additive
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zero class as a telescope class; the boundary of the cube is compact

* `telCmpKS_zero`: the zero class of `K⁰(X)` is the telescope class of the constant map at the
  rank-zero telescope point `telPt frBase` (any compact `X`);
* `isClosed_cubeBoundary`, `compactSpace_cubeBoundary`: the boundary `∂Iᵐ` of the cube is closed,
  hence compact.
-/

noncomputable section

open Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **`0 ∈ K⁰(X)` is the class of the constant map at the rank-zero telescope point.** -/
theorem telCmpKS_zero :
    telCmpKS (0 : KZeroS X) = ⟦ContinuousMap.const X (telPt (show FrOb from frBase))⟧ := by
  have h0 : (⟦ContinuousMap.const X (⟨0, qInf V0⟩ : MSig)⟧ : VectS X) = 0 := by
    have : (⟨0, qInf V0⟩ : MSig) = ⟨0, zeroG⟩ := congrArg (Sigma.mk 0) (subsingleton_ginf0.elim _ _)
    rw [this]
    rfl
  have e : telClassS 0 (⟦ContinuousMap.const X (⟨0, qInf V0⟩ : MSig)⟧ : VectS X) =
      ⟦ContinuousMap.const X (telPt (show FrOb from frBase))⟧ := by
    rw [telClassS_mk]
    rfl
  rw [← e, h0, ← telCmpKS_of, map_zero]

theorem isClosed_cubeBoundary (m : ℕ) : IsClosed (Cube.boundary (Fin m)) := by
  have e : Cube.boundary (Fin m) = ⋃ i, (fun y : I^(Fin m) => y i) ⁻¹' ({0, 1} : Set I) := by
    ext y
    simp [Cube.boundary]
  rw [e]
  exact isClosed_iUnion_of_finite fun i => (Set.toFinite _).isClosed.preimage (continuous_apply i)

instance compactSpace_cubeBoundary (m : ℕ) : CompactSpace (Cube.boundary (Fin m)) :=
  isCompact_iff_compactSpace.1 (isClosed_cubeBoundary m).isCompact

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
