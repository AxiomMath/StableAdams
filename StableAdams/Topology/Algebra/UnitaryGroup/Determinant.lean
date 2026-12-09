module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Determinants of the finite equator unitary transitions

The matrix determinant takes any checked finite unitary transition to a
continuous circle-valued loop. Winding classification of that scalar loop and
contraction of its determinant-one matrix factor remain separate work.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

/-- The determinant of a finite unitary matrix has complex norm one. -/
theorem UnitaryMatrices.det_norm_eq_one {n : ℕ} (U : UnitaryMatrices n) :
    ‖U.1.det‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  apply Matrix.det_of_mem_unitary
  rw [Matrix.mem_unitaryGroup_iff']
  simpa only [Matrix.star_eq_conjTranspose] using U.2.1

/-- The determinant of a finite unitary matrix lies in the complex unit
circle. -/
def UnitaryMatrices.detCircle {n : ℕ} (U : UnitaryMatrices n) : Circle := by
  refine ⟨U.1.det, ?_⟩
  change U.1.det ∈ Metric.sphere (0 : ℂ) 1
  exact mem_sphere_zero_iff_norm.mpr U.det_norm_eq_one

/-- Matrix determinant is continuous on the finite unitary matrices. -/
theorem UnitaryMatrices.continuous_detCircle (n : ℕ) :
    Continuous (UnitaryMatrices.detCircle : UnitaryMatrices n → Circle) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_det

/-- The finite-unitary determinant as a bundled continuous map. -/
def unitaryDeterminant (n : ℕ) : C(UnitaryMatrices n, Circle) :=
  ⟨UnitaryMatrices.detCircle, UnitaryMatrices.continuous_detCircle n⟩

/-- The determinant loop of any finite continuous unitary loop on the exact
Euclidean circle. -/
def unitaryLoopDeterminant {n : ℕ}
    (U : C(CircleOne, UnitaryMatrices n)) : C(CircleOne, Circle) :=
  (unitaryDeterminant n).comp U

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
