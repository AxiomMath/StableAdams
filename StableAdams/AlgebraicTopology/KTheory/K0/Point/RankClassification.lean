module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
import StableAdams.AlgebraicTopology.KTheory.K0.Point.SpectralIsometry

@[expose] public section

/-!
# Finite complex projection cycles are classified by rank

The spectral partial isometry has a finite subtype for its one-eigenspace.
Reindexing that subtype by `Fin r` gives a rectangular equivalence with the
full rank-`r` projection cycle over `ℂ`.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

/-- The full identity projection cycle over the scalar complex numbers. -/
noncomputable def Cycle.fullScalar (r : ℕ) : Cycle ℂ :=
  ⟨r, 1, IsStarProjection.one _⟩

/-- Every finite complex projection cycle is rectangularly equivalent to the
full projection of its matrix rank. -/
theorem Cycle.scalar_rectMvN_full_rank (x : Cycle ℂ) :
    Cycle.RectMvN x (Cycle.fullScalar x.proj.rank) := by
  classical
  let h := x.isProj.isSelfAdjoint.isHermitian
  let S := {i : Fin x.size // h.eigenvalues i ≠ 0}
  have hr : x.proj.rank = Fintype.card S := h.rank_eq_card_non_zero_eigs
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  obtain ⟨V, hVGram, hVRange⟩ := x.scalar_projection_spectral_isometry
  let W : Matrix (Fin x.size) (Fin (Fintype.card S)) ℂ := V.submatrix id e
  have hW : Wᴴ = Vᴴ.submatrix e id := by
    simp only [W, Matrix.conjTranspose_submatrix]
  have hWGram : Wᴴ * W = 1 := by
    rw [hW]
    change Vᴴ.submatrix e id * V.submatrix id e = 1
    rw [← Matrix.submatrix_mul Vᴴ V e id e Function.bijective_id,
      hVGram, Matrix.submatrix_one e e.injective]
  have hWRange : W * Wᴴ = x.proj := by
    rw [hW]
    change V.submatrix id e * Vᴴ.submatrix e id = x.proj
    rw [Matrix.submatrix_mul_equiv V Vᴴ id e id, hVRange, Matrix.submatrix_id_id]
  rw [hr]
  change ∃ v : Matrix (Fin (Fintype.card S)) (Fin x.size) ℂ,
    vᴴ * v = x.proj ∧ v * vᴴ = 1
  refine ⟨Wᴴ, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using hWRange
  · simpa only [Matrix.conjTranspose_conjTranspose] using hWGram

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
