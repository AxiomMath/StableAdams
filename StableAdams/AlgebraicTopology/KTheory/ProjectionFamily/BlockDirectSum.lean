module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Fin-indexed block projection families and zero padding

These are the concrete block families for the addition on projection cycles.
The two summands are placed in orthogonal corners of one matrix algebra.
Stable cycle equivalence identifies each zero-padded corner with its original
projection, also after taking exterior squares.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory

namespace ProjectionFamily

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- The `Fin (m+n)` version of a block direct sum, matching the actual
projection-cycle addition. -/
def blockDirectSum (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) : ProjectionFamily X (Fin (m + n)) :=
  ofMatrixSection (blockSum p.toMatrixSection q.toMatrixSection)
    (KTheory.isStarProjection_blockSum p.isStarProjection_toMatrixSection
      q.isStarProjection_toMatrixSection)

@[simp] theorem toMatrixSection_blockDirectSum (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) :
    (p.blockDirectSum q).toMatrixSection =
      blockSum p.toMatrixSection q.toMatrixSection :=
  toMatrixSection_ofMatrixSection _ _

theorem toCycle_blockDirectSum (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) :
    (p.blockDirectSum q).toCycle = p.toCycle + q.toCycle := by
  exact Cycle.eq_of_proj_eq (toMatrixSection_blockDirectSum p q)

theorem toKZero_blockDirectSum (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) :
    (p.blockDirectSum q).toKZero = p.toKZero + q.toKZero := by
  change KZero.mk (p.blockDirectSum q).toCycle =
    KZero.mk p.toCycle + KZero.mk q.toCycle
  rw [toCycle_blockDirectSum, KZero.mk_add]

/-- Embed a family in the first block, padding its matrix with zero. -/
def leftPad (p : ProjectionFamily X (Fin m)) (n : ℕ) :
    ProjectionFamily X (Fin (m + n)) :=
  p.blockDirectSum (zero X (Fin n))

/-- Embed a family in the second block. -/
def rightPad (m : ℕ) (q : ProjectionFamily X (Fin n)) :
    ProjectionFamily X (Fin (m + n)) :=
  (zero X (Fin m)).blockDirectSum q

private theorem toMatrixSection_zero (n : ℕ) :
    (zero X (Fin n)).toMatrixSection = 0 := by
  apply matrixEval_ext
  intro x
  simp only [matrixEval_toMatrixSection]
  rfl

@[simp] theorem toMatrixSection_leftPad (p : ProjectionFamily X (Fin m)) (n : ℕ) :
    (p.leftPad n).toMatrixSection = blockSum p.toMatrixSection 0 := by
  rw [leftPad, toMatrixSection_blockDirectSum, toMatrixSection_zero]

/-- Padding by a zero block preserves the stable projection class. -/
theorem toCycle_rel_leftPad (p : ProjectionFamily X (Fin m)) (n : ℕ) :
    Cycle.Rel p.toCycle (p.leftPad n).toCycle := by
  have hcycle : (p.leftPad n).toCycle =
      (⟨m + n, blockSum p.toMatrixSection
        (0 : Matrix (Fin n) (Fin n) C(X, ℂ)),
        KTheory.isStarProjection_blockSum p.isStarProjection_toMatrixSection
          (IsStarProjection.zero _)⟩ : KTheory.Cycle C(X, ℂ)) :=
    Cycle.eq_of_proj_eq (toMatrixSection_leftPad p n)
  rw [hcycle]
  exact Cycle.rel_of_step (Cycle.Step.pad n)

/-- Zero padding leaves the K₀ class itself unchanged. -/
theorem toKZero_leftPad (p : ProjectionFamily X (Fin m)) (n : ℕ) :
    (p.leftPad n).toKZero = p.toKZero :=
  (KZero.mk_eq_mk_of_rel (toCycle_rel_leftPad p n)).symm

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
