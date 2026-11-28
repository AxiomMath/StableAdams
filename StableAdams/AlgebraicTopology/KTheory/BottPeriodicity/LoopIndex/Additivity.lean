module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.BlockSum
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.ContinuousMap.Units
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentAdditivity
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.HomotopyInvariance
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentRepresentative
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Additivity of the index of arbitrary invertible matrix loops

Choose a finite Laurent representative independently for each loop. Their
invertible straight-line paths block sum to an invertible homotopy from the
original block-sum loop to the block sum of the Laurent representatives. The
finite Laurent diagonal theorem computes the index at the endpoint.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator unitInterval

variable (X : Type*) [TopologicalSpace X]
variable {m n : ℕ}

local instance loopDiagonalIndexMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

local instance loopDiagonalIndexMatrixTopologyMN :
    TopologicalSpace (Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin (m + n)) (Fin (m + n)) ℂ)).toUniformSpace.toTopologicalSpace

/-- The straight-line path from one continuous matrix loop to another,
viewed as a continuous family of continuous loops. -/
private def matrixLoopStraightLine {k : ℕ}
    (F A : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    C(I, C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :=
  (⟨fun tp : I × (X × Circle) =>
      F tp.2 + (tp.1 : ℝ) • (A tp.2 - F tp.2),
    by
      have hF : Continuous (fun tp : I × (X × Circle) => F tp.2) :=
        F.continuous.comp continuous_snd
      have hA : Continuous (fun tp : I × (X × Circle) => A tp.2) :=
        A.continuous.comp continuous_snd
      exact hF.add ((continuous_subtype_val.comp continuous_fst).smul
        (hA.sub hF))⟩ :
    C(I × (X × Circle), Matrix (Fin k) (Fin k) ℂ)).curry

@[simp] private theorem matrixLoopStraightLine_apply {k : ℕ}
    (F A : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (t : I) (p : X × Circle) :
    matrixLoopStraightLine X F A t p =
      F p + (t : ℝ) • (A p - F p) := rfl

@[simp] private theorem matrixLoopStraightLine_zero {k : ℕ}
    (F A : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    matrixLoopStraightLine X F A 0 = F := by
  apply ContinuousMap.ext
  intro p
  simp

@[simp] private theorem matrixLoopStraightLine_one {k : ℕ}
    (F A : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    matrixLoopStraightLine X F A 1 = A := by
  apply ContinuousMap.ext
  intro p
  simp [matrixLoopStraightLine_apply]

variable [T35Space X] [CompactSpace X]

private theorem matrixLoopSpectralIndex_congr {k : ℕ}
    (F G : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The representative-independent, genuine K₀ spectral index is additive
under the pointwise block sum of arbitrary invertible continuous matrix loops. -/
theorem matrixLoopSpectralIndex_diagonal
    (F : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p)) :
    matrixLoopSpectralIndex X (matrixLoopDiagonal X F G)
      (matrixLoopDiagonal_isUnit X F G hF hG) =
    matrixLoopSpectralIndex X F hF + matrixLoopSpectralIndex X G hG := by
  obtain ⟨a, ha, hlineF, hindexF⟩ :=
    exists_laurent_homotopy_computing_matrixLoopSpectralIndex X F hF
  obtain ⟨b, hb, hlineG, hindexG⟩ :=
    exists_laurent_homotopy_computing_matrixLoopSpectralIndex X G hG
  let AF := matrixLaurentEval X a
  let BG := matrixLaurentEval X b
  let HF := matrixLoopStraightLine X F AF
  let HG := matrixLoopStraightLine X G BG
  let H : C(I, C(X × Circle, Matrix (Fin (m + n)) (Fin (m + n)) ℂ)) :=
    ⟨fun t => matrixLoopDiagonal X (HF t) (HG t),
      (continuous_matrixLoopDiagonal X).comp
        (HF.continuous.prodMk HG.continuous)⟩
  have hHF : ∀ t : I, ∀ p, IsUnit (HF t p) := by
    intro t p
    have h := (ContinuousMap.isUnit_iff_forall_isUnit _).mp
      (hlineF (t : ℝ) t.property)
    simpa only [HF, AF, matrixLoopStraightLine_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply] using h p
  have hHG : ∀ t : I, ∀ p, IsUnit (HG t p) := by
    intro t p
    have h := (ContinuousMap.isUnit_iff_forall_isUnit _).mp
      (hlineG (t : ℝ) t.property)
    simpa only [HG, BG, matrixLoopStraightLine_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply] using h p
  have hH : ∀ t : I, ∀ p, IsUnit (H t p) := by
    intro t p
    exact matrixLoopDiagonal_isUnit X (HF t) (HG t)
      (hHF t) (hHG t) p
  have hzero : H 0 = matrixLoopDiagonal X F G := by
    change matrixLoopDiagonal X (HF 0) (HG 0) = _
    simp only [HF, HG, matrixLoopStraightLine_zero]
  have hone : H 1 = matrixLaurentEval X
      (matrixLaurentDiagonalCoefficientsOp X a b) := by
    apply ContinuousMap.ext
    intro p
    change matrixLoopDiagonal X (HF 1) (HG 1) p = _
    rw [show HF 1 = AF from matrixLoopStraightLine_one X F AF,
      show HG 1 = BG from matrixLoopStraightLine_one X G BG]
    exact (matrixLaurentEval_diagonal_apply X a b p).symm
  let c := matrixLaurentDiagonalCoefficientsOp X a b
  let hc := matrixLaurentDiagonalCoefficientsOp_unit X a b ha hb
  have hhom : matrixLoopSpectralIndex X (H 0) (hH 0) =
      matrixLoopSpectralIndex X (H 1) (hH 1) :=
    matrixLoopSpectralIndex_eq_of_homotopy X H hH
  calc
    matrixLoopSpectralIndex X (matrixLoopDiagonal X F G)
        (matrixLoopDiagonal_isUnit X F G hF hG) =
      matrixLoopSpectralIndex X (H 0) (hH 0) :=
      matrixLoopSpectralIndex_congr X _ _ _ _ hzero.symm
    _ = matrixLoopSpectralIndex X (H 1) (hH 1) := hhom
    _ = matrixLaurentSpectralIndex X c hc := by
      calc
        matrixLoopSpectralIndex X (H 1) (hH 1) =
            matrixLoopSpectralIndex X (matrixLaurentEval X c) hc :=
          matrixLoopSpectralIndex_congr X _ _ _ _ hone
        _ = matrixLaurentSpectralIndex X c hc :=
          matrixLoopSpectralIndex_laurentEval X c hc
    _ = matrixLaurentSpectralIndex X a ha +
          matrixLaurentSpectralIndex X b hb :=
      matrixLaurentSpectralIndex_diagonal X a b ha hb
    _ = matrixLoopSpectralIndex X F hF +
          matrixLoopSpectralIndex X G hG := by
      rw [hindexF, hindexG]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
