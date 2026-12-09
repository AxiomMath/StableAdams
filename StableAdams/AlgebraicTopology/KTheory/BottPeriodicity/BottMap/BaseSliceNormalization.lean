module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.Pi2SingularTelescope
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquiv
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.HalfExact
public import StableAdams.Topology.Grassmannian.Schubert.LinearAlgebra
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base points of the telescope and of `ℂP¹`

* `tb`: the rank-zero telescope point, whose constant maps represent `0 ∈ K⁰` (`kzero_const_tb`,
  from `telCmpKS_zero`);
* `one11`, the unique point of `G(1, 1)`, and `P0 := aG one11 = diag(1, 0)`, the base point of
  `ℂP¹ = G(1, 2)`.
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.SectionedFibrationClassification.Schubert TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-! ### The rank-zero base point -/

/-- The rank-zero telescope point. -/
def tb : Tel := telPt (show FrOb from frBase)

theorem kzero_const_tb {X : Type} [TopologicalSpace X] [CompactSpace X] :
    kzeroTelEquivS.symm (⟦ContinuousMap.const X tb⟧ : TCls X) = 0 := by
  rw [tb, ← telCmpKS_zero, ← kzeroTelEquivS_apply, Equiv.symm_apply_apply]

/-! ### The base point of `ℂP¹` -/

/-- The unique point of `G(1, 1)`. -/
def one11 : Grass 1 1 := ⟨1, mem_grass_iff.2 ⟨Matrix.mul_one 1, conjTranspose_one, by simp⟩⟩

/-- The base point `diag(1, 0)` of `ℂP¹`. -/
def P0 : Grass 1 2 := aG one11

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
