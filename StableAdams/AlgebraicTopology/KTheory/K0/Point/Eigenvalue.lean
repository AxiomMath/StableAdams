module

public import Mathlib.Analysis.Matrix.Spectrum
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.GrothendieckGroup

@[expose] public section

set_option backward.privateInPublic true

/-!
# Eigenvalues of finite complex projection cycles

A finite complex star projection has only eigenvalues zero and one. This
isolated scalar calculation is a first step toward classifying `KZero ℂ` by
rank. It does not assert Bott periodicity or any topological K-theory
calculation.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

private noncomputable def scalarSpectralDiagonal {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ) (hp : IsStarProjection p) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (hp.isSelfAdjoint.isHermitian.eigenvalues i : ℂ))

private theorem scalarSpectralDiagonal_eq {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ) (hp : IsStarProjection p) :
    scalarSpectralDiagonal p hp =
      Unitary.conjStarAlgAut ℂ _
        (star hp.isSelfAdjoint.isHermitian.eigenvectorUnitary) p := by
  exact (hp.isSelfAdjoint.isHermitian.conjStarAlgAut_star_eigenvectorUnitary).symm

private theorem scalarSpectralDiagonal_idempotent {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ) (hp : IsStarProjection p) :
    scalarSpectralDiagonal p hp * scalarSpectralDiagonal p hp =
      scalarSpectralDiagonal p hp := by
  rw [scalarSpectralDiagonal_eq, ← map_mul, hp.isIdempotentElem.eq]

/-- Every eigenvalue of a finite complex star projection is zero or one. -/
theorem Cycle.scalar_eigenvalue_eq_zero_or_one (x : Cycle ℂ) (i : Fin x.size) :
    x.isProj.isSelfAdjoint.isHermitian.eigenvalues i = 0 ∨
      x.isProj.isSelfAdjoint.isHermitian.eigenvalues i = 1 := by
  let h := x.isProj.isSelfAdjoint.isHermitian
  have hdiag := scalarSpectralDiagonal_idempotent x.proj x.isProj
  have hi := congrArg (fun M : Matrix (Fin x.size) (Fin x.size) ℂ => M i i) hdiag
  have hci : (h.eigenvalues i : ℂ) * (h.eigenvalues i : ℂ) = h.eigenvalues i := by
    simpa [scalarSpectralDiagonal, Matrix.diagonal_mul_diagonal] using hi
  have hri : h.eigenvalues i * h.eigenvalues i = h.eigenvalues i := by
    exact_mod_cast hci
  exact IsIdempotentElem.iff_eq_zero_or_one.mp hri

/-- The trace of a finite complex star projection is its natural matrix rank. -/
theorem Cycle.scalar_trace_eq_rank (x : Cycle ℂ) :
    x.proj.trace = (x.proj.rank : ℂ) := by
  let h := x.isProj.isSelfAdjoint.isHermitian
  have hval (i : Fin x.size) :
      (h.eigenvalues i : ℂ) = if h.eigenvalues i ≠ 0 then 1 else 0 := by
    rcases x.scalar_eigenvalue_eq_zero_or_one i with hz | ho
    · simp [hz]
    · simp [ho]
  calc
    x.proj.trace = ∑ i, (h.eigenvalues i : ℂ) := h.trace_eq_sum_eigenvalues
    _ = ∑ i, if h.eigenvalues i ≠ 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact hval i
    _ = (Fintype.card {i : Fin x.size // h.eigenvalues i ≠ 0} : ℂ) := by
      simpa only [Fintype.card_subtype] using
        (Finset.sum_boole (R := ℂ) (fun i : Fin x.size => h.eigenvalues i ≠ 0) Finset.univ)
    _ = (x.proj.rank : ℂ) := by rw [h.rank_eq_card_non_zero_eigs]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
