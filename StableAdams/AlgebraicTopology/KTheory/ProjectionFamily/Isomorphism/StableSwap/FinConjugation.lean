module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.Continuity
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable swap conjugation on the finite sum axis

Reindex the rectangular block identity to the `Fin (m+n)` axis used by
continuous matrix-loop index and diagonal additivity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily X (Fin m)} {Q : ProjectionFamily X (Fin n)}

/-- On the standard finite axis, the stable swap sends a source full matrix
to its rectangular sandwich in the target block. -/
theorem stableSwapFin_conjugate_full
    (e : ProjectionIso P Q) (x : X)
    (F : Matrix (Fin m) (Fin m) ℂ)
    (hFl : (1 - P x) * F = 1 - P x)
    (hFr : F * (1 - P x) = 1 - P x) :
    stableSwapFin e x * blockSum F (1 : Matrix (Fin n) (Fin n) ℂ) *
        stableSwapFin e x =
      blockSum (1 : Matrix (Fin m) (Fin m) ℂ)
        (e.hom x * F * (e.hom x)ᴴ + (1 - Q x)) := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks F 0 0 1) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks 1 0 0
        (e.hom x * F * (e.hom x)ᴴ + (1 - Q x)))
  calc
    _ = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (stableSwapSum e x * Matrix.fromBlocks F 0 0 1 *
          stableSwapSum e x) := by
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    _ = _ := by rw [stableSwapSum_conjugate_full e x F hFl hFr]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
