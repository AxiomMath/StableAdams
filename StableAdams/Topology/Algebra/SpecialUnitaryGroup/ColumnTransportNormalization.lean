module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Normalize a unitary transport at its anchor

The checked complement-frame construction gives a unitary transport of a
column family, but does not assert that the transport is the identity at
the anchor. Multiplying by its value's inverse makes it based at identity
while preserving the column transport equation.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnNormalizedTransportSucc

open Matrix

variable {X : Type*} [TopologicalSpace X]

/-- Normalize a unitary family to be the identity at `x₀`. -/
def normalizeTransport (n : ℕ)
    (T : C(X, Matrix.unitaryGroup (Fin (1+n)) ℂ)) (x₀ : X) :
    C(X, Matrix.unitaryGroup (Fin (1+n)) ℂ) :=
  ⟨fun x => T x * (T x₀)⁻¹, T.continuous.mul continuous_const⟩

@[simp]
theorem normalizeTransport_at_anchor (n : ℕ)
    (T : C(X, Matrix.unitaryGroup (Fin (1+n)) ℂ)) (x₀ : X) :
    normalizeTransport n T x₀ x₀ = 1 := by
  change T x₀ * (T x₀)⁻¹ = 1
  exact mul_inv_cancel _

/-- Normalization preserves a unit-column transport equation. -/
theorem normalizeTransport_mulVec (n : ℕ)
    (F : C(X, Fin (1+n) → ℂ))
    (T : C(X, Matrix.unitaryGroup (Fin (1+n)) ℂ)) (x₀ : X)
    (hT : ∀ x, (T x).1 *ᵥ F x₀ = F x) (x : X) :
    (normalizeTransport n T x₀ x).1 *ᵥ F x₀ = F x := by
  have hinv : ((T x₀)⁻¹).1 *ᵥ F x₀ = F x₀ := by
    calc
      _ = ((T x₀)⁻¹).1 *ᵥ ((T x₀).1 *ᵥ F x₀) := by rw [hT x₀]
      _ = (((T x₀)⁻¹ * T x₀).1) *ᵥ F x₀ := by
        simp only [Submonoid.coe_mul, mulVec_mulVec]
      _ = F x₀ := by rw [inv_mul_cancel]; simp
  calc
    (normalizeTransport n T x₀ x).1 *ᵥ F x₀ =
        (T x).1 *ᵥ (((T x₀)⁻¹).1 *ᵥ F x₀) := by
          rw [mulVec_mulVec]
          rfl
    _ = (T x).1 *ᵥ F x₀ := by rw [hinv]
    _ = F x := hT x

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnNormalizedTransportSucc
