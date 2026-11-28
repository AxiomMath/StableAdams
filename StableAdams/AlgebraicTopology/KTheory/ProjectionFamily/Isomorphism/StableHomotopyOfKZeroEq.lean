module

public import Mathlib.Topology.UnitInterval
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableOfKZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A stable projection homotopy produced by equality in genuine K₀

The full trivial stabilizer criterion supplies a continuous rectangular
partial isometry. Its cosine-sine rotation is an actual finite projection
homotopy, with the existing zero-padded families as exact endpoints.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- Equality of projection-cycle K₀ classes gives a finite, continuous
projection homotopy after adding the same full trivial projection to both
families and placing them in opposite zero-padded blocks. -/
theorem stableProjectionHomotopy_of_toKZero_eq
    (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n))
    (h : p.toKZero = q.toKZero) :
    ∃ k : ℕ, ∃ H : ProjectionFamily (X × unitInterval)
        (Fin ((m + k) + (n + k))),
      H.timeSlice 0 = (p.blockDirectSum (fullFamily X k)).leftPad (n + k) ∧
      H.timeSlice 1 = ProjectionFamily.rightPad (m + k)
        (q.blockDirectSum (fullFamily X k)) := by
  obtain ⟨k, ⟨e⟩⟩ := stableProjectionIso_of_toKZero_eq p q h
  refine ⟨k, rotationFamily e, ?_, ?_⟩
  · apply ProjectionFamily.ext
    intro x
    exact rotationFamily_zero_eq_leftPad e x
  · apply ProjectionFamily.ext
    intro x
    exact rotationFamily_one_eq_rightPad e x

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
