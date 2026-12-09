module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import StableAdams.Topology.Grassmannian.Finite
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The orthogonal projection onto the column space of a full-rank matrix

For `A : Matrix (Fin M) (Fin n) ℂ` with positive definite Gram matrix `AᴴA`, let `S = √(AᴴA)` and `V = A S⁻¹` (a frame,
`normFrame_mem`).

* **`colQ A = V Vᴴ`**, a rank-`n` orthogonal projection (`colQ_mem`);
* **`colQ_mul`**: it depends only on the column space, `colQ (A C) = colQ A` for invertible `C`
  (frames with the same column space have the same projection, `qMat_eq_of_frame_mul`);
* **`continuousOn_colQ`**: continuity in families on any set where the Gram matrices are
  positive definite (`continuous_normalize`).
-/

noncomputable section

open Matrix Set Function Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {M n : ℕ}

/-- The normalized frame `A (√(AᴴA))⁻¹`. -/
def normF (A : Matrix (Fin M) (Fin n) ℂ) : Matrix (Fin M) (Fin n) ℂ := A * (CFC.sqrt (Aᴴ * A))⁻¹

/-- **The projection onto the column space.** -/
def colQ (A : Matrix (Fin M) (Fin n) ℂ) : Matrix (Fin M) (Fin M) ℂ := qMat (normF A)

section Facts

variable {A : Matrix (Fin M) (Fin n) ℂ} (hA : (Aᴴ * A).PosDef)
include hA

theorem normF_mem : normF A ∈ Frame n M := normFrame_mem A hA

theorem sqrt_det_unit : IsUnit (CFC.sqrt (Aᴴ * A)).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 ((CFC.isUnit_sqrt_iff _ hA.posSemidef.nonneg).2 hA.isUnit)

theorem normF_mul_sqrt : normF A * CFC.sqrt (Aᴴ * A) = A := by
  rw [normF, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (sqrt_det_unit hA), Matrix.mul_one]

theorem colQ_mem : colQ A ∈ Grass n M := qMat_mem (normF_mem hA)

end Facts

/-- Frames related by a right factor have the same projection. -/
theorem qMat_eq_of_frame_mul {V W : Matrix (Fin M) (Fin n) ℂ} (hV : V ∈ Frame n M) (hW : W ∈ Frame n M)
    (D : Matrix (Fin n) (Fin n) ℂ) (h : W = V * D) : qMat W = qMat V := by
  have hV' : Vᴴ * V = 1 := hV
  have hW' : Wᴴ * W = 1 := hW
  have hD : Dᴴ * D = 1 := by
    rw [← hW', h, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul]
  have hD' : D * Dᴴ = 1 := mul_eq_one_comm.1 hD
  rw [qMat, qMat, h, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD', Matrix.one_mul]

/-- **The projection depends only on the column space.** -/
theorem colQ_mul {A : Matrix (Fin M) (Fin n) ℂ} (hA : (Aᴴ * A).PosDef) (C : Matrix (Fin n) (Fin n) ℂ)
    (hAC : ((A * C)ᴴ * (A * C)).PosDef) : colQ (A * C) = colQ A := by
  refine qMat_eq_of_frame_mul (normF_mem hA) (normF_mem hAC)
    (CFC.sqrt (Aᴴ * A) * C * (CFC.sqrt ((A * C)ᴴ * (A * C)))⁻¹) ?_
  rw [← Matrix.mul_assoc (normF A), ← Matrix.mul_assoc (normF A), normF_mul_sqrt hA]
  rfl

/-- **Continuity of the column projection in families.** -/
theorem continuousOn_colQ {X : Type*} [TopologicalSpace X] (A : X → Matrix (Fin M) (Fin n) ℂ) {s : Set X}
    (hA : ContinuousOn A s) (hpd : ∀ x ∈ s, ((A x)ᴴ * A x).PosDef) : ContinuousOn (fun x => colQ (A x)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hA ⊢
  exact continuous_qMat.comp (continuous_normalize (fun x : s => A x) hA fun x => hpd x x.2)

end StableAdams.ConnectiveComplexKTheory.KGeom
