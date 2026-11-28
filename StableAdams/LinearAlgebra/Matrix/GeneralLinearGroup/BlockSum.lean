module

public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block sums of matrix groups

The numbered block sum `A ⊕ B = reindex finSumFinEquiv (fromBlocks A 0 0 B)` gives continuous
homomorphisms `GL_m × GL_n → GL_{m+n}` and `U(m) × U(n) → U(m+n)`, intertwined by the inclusions.
It carries monomial (resp. diagonal) pairs to monomial (resp. diagonal) matrices, and the restricted
polar deformations commute with it.
-/

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory

open Matrix StableAdams.PolarDeformationRetraction StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-! ### Supports under blocks and reindexing -/

theorem blockSum_one (m n : ℕ) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (1 : Mat m) (1 : Mat n) = 1 := by
  simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.fromBlocks_one]

/-! ### The block-sum homomorphisms -/

/-- `GL_m × GL_n → GL_{m+n}`. -/
def blockUnits (m n : ℕ) : MatrixUnits m × MatrixUnits n →* MatrixUnits (m + n) where
  toFun p :=
    { val := StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (p.1 : Mat m) (p.2 : Mat n)
      inv := StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum ((p.1⁻¹ : MatrixUnits m) : Mat m)
        ((p.2⁻¹ : MatrixUnits n) : Mat n)
      val_inv := by rw [blockSum_mul_blockSum, Units.mul_inv, Units.mul_inv, blockSum_one]
      inv_val := by rw [blockSum_mul_blockSum, Units.inv_mul, Units.inv_mul, blockSum_one] }
  map_one' := Units.ext (blockSum_one m n)
  map_mul' _ _ := Units.ext (blockSum_mul_blockSum _ _ _ _).symm

theorem blockUnits_val (m n : ℕ) (p : MatrixUnits m × MatrixUnits n) :
    (blockUnits m n p : Mat (m + n)) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (p.1 : Mat m) (p.2 : Mat n) := rfl

theorem blockSum_mem_unitary {m n : ℕ} {A : Mat m} {B : Mat n} (hA : A ∈ unitary (Mat m))
    (hB : B ∈ unitary (Mat n)) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum A B ∈ unitary (Mat (m + n)) := by
  rw [Unitary.mem_iff, star_blockSum, blockSum_mul_blockSum, blockSum_mul_blockSum,
    Unitary.star_mul_self_of_mem hA, Unitary.star_mul_self_of_mem hB,
    Unitary.mul_star_self_of_mem hA, Unitary.mul_star_self_of_mem hB, blockSum_one]
  exact ⟨rfl, rfl⟩

/-- `U(m) × U(n) → U(m+n)`. -/
def blockUnitary (m n : ℕ) : U m × U n →* U (m + n) where
  toFun p := ⟨StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum (p.1 : Mat m) (p.2 : Mat n),
    blockSum_mem_unitary p.1.2 p.2.2⟩
  map_one' := Subtype.ext (blockSum_one m n)
  map_mul' _ _ := Subtype.ext (blockSum_mul_blockSum _ _ _ _).symm

/-- The inclusions intertwine the block sums. -/
theorem toUnits_comp_blockUnitary (m n : ℕ) :
    Unitary.toUnits.comp (blockUnitary m n) =
      (blockUnits m n).comp (Unitary.toUnits.prodMap Unitary.toUnits) := by
  ext p
  rfl

theorem continuous_blockSum (m n : ℕ) :
    Continuous fun p : Mat m × Mat n => StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum p.1 p.2 :=
  (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex
    _ _

theorem continuous_blockUnits (m n : ℕ) : Continuous (blockUnits m n) :=
  continuous_units_of_continuous_val ((continuous_blockSum m n).comp
    ((Units.continuous_val.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd)))

theorem continuous_blockUnitary (m n : ℕ) : Continuous (blockUnitary m n) :=
  ((continuous_blockSum m n).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-! ### Blocks of monomial and diagonal matrices -/

/-! ### Polar compatibility of block sums -/

end StableAdams.ConnectiveComplexKTheory
