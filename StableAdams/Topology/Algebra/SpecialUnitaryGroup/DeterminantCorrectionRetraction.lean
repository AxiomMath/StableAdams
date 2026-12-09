module

public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.DeterminantCorrection
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The successor-index determinant correction retracts special unitary matrices
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc

open Matrix

/-- The inclusion from special unitary to unitary at the same successor size. -/
def specialToUnitary (n : ℕ)
    (g : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :
    Matrix.unitaryGroup (Fin (1+n)) ℂ :=
  ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩

/-- Correcting a special-unitary matrix leaves it unchanged. -/
theorem correctDet_special (n : ℕ) (hn : 1 ≤ n)
    (g : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :
    correctDet n hn (specialToUnitary n g) = g := by
  apply Subtype.ext
  have hdet : g.1.det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  change g.1 * (secondDiagonal n hn (unitaryDetCircle n
    (specialToUnitary n g))⁻¹).1 = g.1
  have hz : unitaryDetCircle n (specialToUnitary n g) = 1 :=
    Circle.ext hdet
  simp only [hz, inv_one]
  have hD : (secondDiagonal n hn 1).1 = 1 := by
    change Matrix.diagonal (secondDiagonalEntries n hn 1) = 1
    have he : secondDiagonalEntries n hn 1 = 1 := by
      funext i
      simp [secondDiagonalEntries]
    rw [he]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hD, Matrix.mul_one]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc
