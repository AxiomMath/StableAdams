module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
public import StableAdams.Topology.Sphere.Hemisphere.EquatorCircle
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sphere.Hemisphere.EquatorCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending the difference of homotopic finite unitary transitions

The pointwise difference `Vᴴ U` of two homotopic unitary loops is
nullhomotopic. The actual equator cofibration extends that difference
over the upper hemisphere, providing the matrix correction for finite
clutching recovery.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open Matrix
open scoped Matrix

namespace UnitaryMatrices

/-- The constant identity unitary. -/
def one (n : ℕ) : UnitaryMatrices n :=
  ⟨1, by constructor <;> simp⟩

/-- Adjoint of a finite unitary matrix. -/
def adjoint {n : ℕ} (U : UnitaryMatrices n) : UnitaryMatrices n := by
  refine ⟨U.1ᴴ, ?_⟩
  constructor
  · simpa only [Matrix.conjTranspose_conjTranspose] using U.2.2
  · simpa only [Matrix.conjTranspose_conjTranspose] using U.2.1

/-- Product of two finite unitary matrices. -/
def mul {n : ℕ} (U V : UnitaryMatrices n) : UnitaryMatrices n := by
  refine ⟨U.1 * V.1, ?_⟩
  constructor
  · calc
      (U.1 * V.1)ᴴ * (U.1 * V.1) = V.1ᴴ * (U.1ᴴ * U.1) * V.1 := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = V.1ᴴ * V.1 := by rw [U.2.1, Matrix.mul_one]
      _ = 1 := V.2.1
  · calc
      (U.1 * V.1) * (U.1 * V.1)ᴴ = U.1 * (V.1 * V.1ᴴ) * U.1ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = U.1 * U.1ᴴ := by rw [V.2.2, Matrix.mul_one]
      _ = 1 := U.2.2

/-- The correction that carries one unitary frame to another. -/
def difference {n : ℕ} (U V : UnitaryMatrices n) : UnitaryMatrices n :=
  mul (adjoint U) V

@[simp] theorem difference_self {n : ℕ} (U : UnitaryMatrices n) :
    difference U U = one n := by
  apply Subtype.ext
  exact U.2.1

/-- Adjoint is continuous on the unitary matrix subtype. -/
theorem continuous_adjoint (n : ℕ) :
    Continuous (adjoint : UnitaryMatrices n → UnitaryMatrices n) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_conjTranspose

/-- Matrix multiplication is continuous on the unitary subtype. -/
theorem continuous_mul (n : ℕ) :
    Continuous (fun z : UnitaryMatrices n × UnitaryMatrices n => mul z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)

end UnitaryMatrices

/-- Pointwise difference of two continuous finite unitary maps. -/
def unitaryDifferenceMap {X : Type*} [TopologicalSpace X] {n : ℕ}
    (U V : C(X, UnitaryMatrices n)) : C(X, UnitaryMatrices n) := by
  refine ⟨fun x => UnitaryMatrices.difference (U x) (V x), ?_⟩
  apply Continuous.subtype_mk
  change Continuous (fun x => (U x).1ᴴ * (V x).1)
  exact (continuous_subtype_val.comp U.continuous).matrix_conjTranspose.matrix_mul
    (continuous_subtype_val.comp V.continuous)

/-- A homotopy from `U` to `V` nullhomotopes the correction `Vᴴ U`. -/
def unitaryDifferenceHomotopy {X : Type*} [TopologicalSpace X] {n : ℕ}
    {U V : C(X, UnitaryMatrices n)} (H : U.Homotopy V) :
    (ContinuousMap.const X (UnitaryMatrices.one n)).Homotopy
      (unitaryDifferenceMap V U) := by
  let H' := H.symm
  let W : C(unitInterval × X, UnitaryMatrices n) := by
    refine ⟨fun st => UnitaryMatrices.difference (V st.2) (H' st), ?_⟩
    apply Continuous.subtype_mk
    change Continuous (fun st => (V st.2).1ᴴ * (H' st).1)
    exact (continuous_subtype_val.comp (V.continuous.comp continuous_snd)).matrix_conjTranspose.matrix_mul
      (continuous_subtype_val.comp H'.continuous)
  refine { toContinuousMap := W, map_zero_left := ?_, map_one_left := ?_ }
  · intro x
    change UnitaryMatrices.difference (V x) (H' (0, x)) = UnitaryMatrices.one n
    calc
      UnitaryMatrices.difference (V x) (H' (0, x)) =
          UnitaryMatrices.difference (V x) (V x) :=
            congrArg _ (H'.map_zero_left x)
      _ = UnitaryMatrices.one n := UnitaryMatrices.difference_self _
  · intro x
    change UnitaryMatrices.difference (V x) (H' (1, x)) =
      unitaryDifferenceMap V U x
    calc
      UnitaryMatrices.difference (V x) (H' (1, x)) =
          UnitaryMatrices.difference (V x) (U x) :=
            congrArg _ (H'.map_one_left x)
      _ = unitaryDifferenceMap V U x := rfl

/-- Homotopic literal circle transitions admit an upper-hemisphere
unitary correction whose equator value is exactly `Vᴴ U`. -/
theorem exists_upperUnitaryDifference {n : ℕ}
    (U V : C(CircleOne, UnitaryMatrices n))
    (h : U.Homotopic V) :
    ∃ A : C(Upper, UnitaryMatrices n),
      ∀ z : Equator,
        A (equatorToUpper z) = UnitaryMatrices.difference
          (V (circleEquatorHomeomorph.symm z))
          (U (circleEquatorHomeomorph.symm z)) := by
  obtain ⟨H⟩ := h
  let e : C(Equator, CircleOne) :=
    ⟨circleEquatorHomeomorph.symm, circleEquatorHomeomorph.symm.continuous⟩
  let Ue : C(Equator, UnitaryMatrices n) := U.comp e
  let Ve : C(Equator, UnitaryMatrices n) := V.comp e
  have He : Ue.Homotopy Ve := H.compContinuousMap e
  obtain ⟨A, hA⟩ := exists_upperExtension_of_nullhomotopic
    (UnitaryMatrices.one n) (unitaryDifferenceMap Ve Ue)
    (unitaryDifferenceHomotopy He)
  exact ⟨A, by intro z; exact hA z⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
