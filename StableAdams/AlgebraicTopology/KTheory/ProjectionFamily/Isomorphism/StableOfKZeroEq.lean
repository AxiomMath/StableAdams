module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfMurrayVonNeumann
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A stable continuous projection isomorphism from genuine K₀ equality

The checked full-stabilizer criterion turns equality of two classes in the
projection-cycle Grothendieck group into one rectangular partial isometry
after adding the same full identity projection.  Evaluating its matrix of
continuous functions gives an actual `ProjectionIso` of the stabilized
projection families.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- Equality of two genuine projection-cycle K₀ classes yields a continuous
rectangular isomorphism after a full trivial stabilization. -/
theorem stableProjectionIso_of_toKZero_eq
    (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n))
    (h : p.toKZero = q.toKZero) :
    ∃ k : ℕ, Nonempty
      (ProjectionIso (p.blockDirectSum (fullFamily X k))
        (q.blockDirectSum (fullFamily X k))) := by
  have hcycle : KZero.mk p.toCycle = KZero.mk q.toCycle := h
  obtain ⟨k, hrect⟩ :=
    (KZero.mk_eq_iff_exists_full_rectMvN p.toCycle q.toCycle).mp hcycle
  have hp : (p.blockDirectSum (fullFamily X k)).toCycle =
      p.toCycle + Cycle.full (X := X) k := by
    rw [ProjectionFamily.toCycle_blockDirectSum, fullFamily_toCycle]
  have hq : (q.blockDirectSum (fullFamily X k)).toCycle =
      q.toCycle + Cycle.full (X := X) k := by
    rw [ProjectionFamily.toCycle_blockDirectSum, fullFamily_toCycle]
  rw [← hp, ← hq] at hrect
  exact ⟨k, ProjectionIso.nonempty_of_rectMvN hrect⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
