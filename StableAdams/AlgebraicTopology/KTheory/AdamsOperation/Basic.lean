module

public import StableAdams.GroupTheory.MonoidLocalization.GrothendieckRing
public import StableAdams.RingTheory.PowerSeries.NewtonIdentities
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The classical Adams operations on actual geometric K-classes (Newton definition)

For a compact space `X`, with the ring `KZeroS X` (group completion of `VectS X`, with the
Grothendieck ring structure of `KRing`):

* `lamK v k = [λᵏ v]`, the λ-sequence of an actual class (`lamK_zero : [λ⁰ v] = 1`);
* **`psiV q v = Newton.psi (lamK v) q`**: the classical `q`-th Adams operation, *defined by the
  Newton formulas* from the actual exterior powers.

Additivity of `ψ^q` is the Cartan law of `λ_t`, proved separately.
-/

noncomputable section

open PowerSeries StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-! ### The λ-sequence and the Newton definition -/

/-- The λ-sequence `k ↦ [λᵏ v]` of an actual class. -/
def lamK (v : VectS X) (k : ℕ) : KZeroS X := Algebra.GrothendieckAddGroup.of (lamS k v)

theorem lamK_zero (v : VectS X) : lamK v 0 = 1 := by rw [lamK, lamS_zero]; rfl

/-- **The classical `q`-th Adams operation on an actual class, defined by the Newton formulas.** -/
def psiV (q : ℕ) (v : VectS X) : KZeroS X := Newton.psi (lamK v) q

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
