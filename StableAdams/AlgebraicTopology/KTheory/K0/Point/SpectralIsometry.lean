module

public import Mathlib.Analysis.Matrix.Spectrum
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.GrothendieckGroup
import StableAdams.AlgebraicTopology.KTheory.K0.Point.CoordinateInclusion
import StableAdams.AlgebraicTopology.KTheory.K0.Point.Eigenvalue

@[expose] public section

set_option backward.privateInPublic true

/-!
# Spectral partial isometry of a finite complex projection

The spectral unitary and an explicit inclusion of the one-eigenspace give a
rectangular partial isometry between an arbitrary finite complex projection
and the identity on its one-eigenspace.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

private theorem scalar_projection_diagonal_eq {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ) (hp : IsStarProjection p) :
    Matrix.diagonal (fun i => (hp.isSelfAdjoint.isHermitian.eigenvalues i : ℂ)) =
      coordinateInclusion (fun i : Fin n =>
        hp.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0) *
      (coordinateInclusion (fun i : Fin n =>
        hp.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0))ᴴ := by
  classical
  rw [coordinateInclusion_mul_star_self]
  congr 1
  funext i
  rcases (Cycle.scalar_eigenvalue_eq_zero_or_one
    (⟨n, p, hp⟩ : Cycle ℂ) i) with hz | ho
  · simp [hz]
  · simp [ho]

/-- The spectral one-eigenspace inclusion has Gram matrix identity and range
projection equal to the original finite complex star projection. -/
theorem Cycle.scalar_projection_spectral_isometry (x : Cycle ℂ) :
    ∃ v : Matrix (Fin x.size)
        {i : Fin x.size // x.isProj.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} ℂ,
      vᴴ * v = 1 ∧ v * vᴴ = x.proj := by
  classical
  let h := x.isProj.isSelfAdjoint.isHermitian
  let U : Matrix (Fin x.size) (Fin x.size) ℂ := h.eigenvectorUnitary
  let P : Fin x.size → Prop := fun i => h.eigenvalues i ≠ 0
  let E := coordinateInclusion P
  have hU : Uᴴ * U = 1 := by
    simpa only [U, ← Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self h.eigenvectorUnitary)
  have hdiag : E * Eᴴ = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    exact (scalar_projection_diagonal_eq x.proj x.isProj).symm
  have hD : Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) =
      Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rfl
  have hp : x.proj = U * Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) * Uᴴ := by
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hD] at hs
    simpa only [U, ← Matrix.star_eq_conjTranspose] using hs
  refine ⟨U * E, ?_, ?_⟩
  · calc
      (U * E)ᴴ * (U * E) = Eᴴ * (Uᴴ * U) * E := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [hU, Matrix.mul_one]
        exact coordinateInclusion_star_mul_self P
  · calc
      (U * E) * (U * E)ᴴ = U * (E * Eᴴ) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = x.proj := by rw [hdiag, ← hp]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
