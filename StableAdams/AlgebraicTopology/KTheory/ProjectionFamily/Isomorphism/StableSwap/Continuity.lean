module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.Involution
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous phase path of the stable rectangular swap

The stable swap varies continuously in the parameter. Reindexing to the
finite axis used by matrix-loop index gives a continuous involution. Its
complex phase path joins the identity to a scalar multiple of that swap.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily X (Fin m)}
variable {Q : ProjectionFamily X (Fin n)}

/-- The full rectangular swap is continuous in the parameter. -/
theorem continuous_stableSwapSum (e : ProjectionIso P Q) :
    Continuous (stableSwapSum e) := by
  change Continuous (fun x => Matrix.fromBlocks (1 - P x)
    (e.hom x)ᴴ (e.hom x) (1 - Q x))
  exact (continuous_const.sub P.continuous).matrix_fromBlocks
    e.continuous_hom.matrix_conjTranspose e.continuous_hom
    (continuous_const.sub Q.continuous)

/-- Reindex the stable swap to the canonical finite sum axis. -/
def stableSwapFin (e : ProjectionIso P Q) (x : X) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x)

/-- The reindexed stable swap remains continuous. -/
theorem continuous_stableSwapFin (e : ProjectionIso P Q) :
    Continuous (stableSwapFin e) :=
  (continuous_stableSwapSum e).matrix_reindex finSumFinEquiv finSumFinEquiv

/-- The reindexed stable swap is an involution. -/
theorem stableSwapFin_mul_self (e : ProjectionIso P Q) (x : X) :
    stableSwapFin e x * stableSwapFin e x = 1 := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) = 1
  rw [show Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (stableSwapSum e x) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (stableSwapSum e x * stableSwapSum e x) by
          simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]]
  rw [stableSwapSum_mul_self]
  exact Matrix.submatrix_one_equiv _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
