module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

set_option backward.privateInPublic true

/-!
# Determinant correction in the successor dimension used by the SU fiber

For `n ≥ 1`, a unitary matrix indexed by `Fin (1+n)` has a second column.
Correcting that column makes the matrix special unitary without changing its
first column. This dimension presentation matches the checked SU(n) fiber
of SU(1+n) and the checked first-column disk filling exactly.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc

open Matrix
open scoped Matrix ComplexOrder

private abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin (1+n)) ℂ
private abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin (1+n)) ℂ

/-- The circle determinant of a successor-size unitary matrix. -/
def unitaryDetCircle (n : ℕ) (g : U n) : Circle := by
  refine ⟨g.1.det, ?_⟩
  change g.1.det ∈ Metric.sphere (0 : ℂ) 1
  exact mem_sphere_zero_iff_norm.mpr
    (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.2))

/-- The determinant depends continuously on the unitary matrix. -/
theorem continuous_unitaryDetCircle (n : ℕ) :
    Continuous (unitaryDetCircle n) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_det

/-- The second coordinate in a successor size at least two. -/
def secondIndex (n : ℕ) (hn : 1 ≤ n) : Fin (1+n) := ⟨1, by omega⟩

/-- Put a circle scalar into the second diagonal entry. -/
def secondDiagonalEntries (n : ℕ) (hn : 1 ≤ n)
    (z : Circle) : Fin (1+n) → ℂ :=
  fun i => if i = secondIndex n hn then z else 1

private theorem secondDiagonalEntries_star_mul (n : ℕ) (hn : 1 ≤ n)
    (z : Circle) (i : Fin (1+n)) :
    star (secondDiagonalEntries n hn z i) *
      secondDiagonalEntries n hn z i = 1 := by
  by_cases hi : i = secondIndex n hn
  · simp [secondDiagonalEntries, hi, ← Circle.coe_inv_eq_conj]
  · simp [secondDiagonalEntries, hi]

/-- The second-column diagonal correction is unitary. -/
def secondDiagonal (n : ℕ) (hn : 1 ≤ n) (z : Circle) : U n := by
  refine ⟨Matrix.diagonal (secondDiagonalEntries n hn z), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  exact secondDiagonalEntries_star_mul n hn z i

/-- The correction has precisely the chosen determinant. -/
theorem secondDiagonal_det (n : ℕ) (hn : 1 ≤ n) (z : Circle) :
    (secondDiagonal n hn z).1.det = (z : ℂ) := by
  change (Matrix.diagonal (secondDiagonalEntries n hn z)).det = (z : ℂ)
  rw [Matrix.det_diagonal]
  simp [secondDiagonalEntries]

/-- The diagonal correction varies continuously with its circle scalar. -/
theorem continuous_secondDiagonal (n : ℕ) (hn : 1 ≤ n) :
    Continuous (secondDiagonal n hn) := by
  apply Continuous.subtype_mk
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  by_cases hi : i = secondIndex n hn
  · simpa [secondDiagonalEntries, hi] using
      (show Continuous (fun z : Circle => (z : ℂ)) by fun_prop)
  · simpa [secondDiagonalEntries, hi] using
      (continuous_const : Continuous (fun _ : Circle => (1 : ℂ)))

/-- Correct the determinant of a unitary matrix, preserving column zero. -/
def correctDet (n : ℕ) (hn : 1 ≤ n) (g : U n) : SU n := by
  let z : Circle := (unitaryDetCircle n g)⁻¹
  let D := secondDiagonal n hn z
  refine ⟨g.1 * D.1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · exact mul_mem g.2 D.2
  · rw [Matrix.det_mul, secondDiagonal_det]
    change g.1.det * (g.1.det)⁻¹ = 1
    exact mul_inv_cancel₀ (unitaryDetCircle n g).coe_ne_zero

/-- The corrected matrix's first column equals the original first column. -/
theorem correctDet_firstColumn (n : ℕ) (hn : 1 ≤ n)
    (g : U n) (i : Fin (1+n)) :
    (correctDet n hn g).1 i 0 = g.1 i 0 := by
  change (g.1 * Matrix.diagonal
    (secondDiagonalEntries n hn (unitaryDetCircle n g)⁻¹)) i 0 = g.1 i 0
  rw [Matrix.mul_diagonal]
  have h01 : (0 : Fin (1+n)) ≠ secondIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [secondIndex] at hv
  simp [secondDiagonalEntries, h01]

/-- Determinant correction is continuous on successor-size matrices. -/
theorem continuous_correctDet (n : ℕ) (hn : 1 ≤ n) :
    Continuous (correctDet n hn) := by
  apply Continuous.subtype_mk
  change Continuous (fun g : U n =>
    g.1 * (secondDiagonal n hn (unitaryDetCircle n g)⁻¹).1)
  have hz : Continuous (fun g : U n => (unitaryDetCircle n g)⁻¹) :=
    continuous_inv.comp (continuous_unitaryDetCircle n)
  have hD : Continuous (fun g : U n =>
      (secondDiagonal n hn (unitaryDetCircle n g)⁻¹).1) :=
    continuous_subtype_val.comp ((continuous_secondDiagonal n hn).comp hz)
  exact continuous_subtype_val.matrix_mul hD

/-- Bundled successor-size determinant correction. -/
def correctDetContinuous (n : ℕ) (hn : 1 ≤ n) : C(U n, SU n) :=
  ⟨correctDet n hn, continuous_correctDet n hn⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc
