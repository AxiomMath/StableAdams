
module

public import StableAdams.Analysis.Matrix.PolarDecomposition.CoherenceDefs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
universe u v w
namespace StableAdams.MatrixPolarDecomposition.PolarEquivariance

private theorem fromBlocks_isUnit {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (Matrix.fromBlocks A 0 0 B) := by
  obtain ⟨Ainv, hAleft, hAright⟩ := isUnit_iff_exists.mp hA
  obtain ⟨Binv, hBleft, hBright⟩ := isUnit_iff_exists.mp hB
  apply isUnit_iff_exists.mpr
  refine ⟨Matrix.fromBlocks Ainv 0 0 Binv, ?_, ?_⟩
  · simp [Matrix.fromBlocks_multiply, hAleft, hBleft]
  · simp [Matrix.fromBlocks_multiply, hAright, hBright]

private theorem permMatrix_mem_unitary {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) : Equiv.Perm.permMatrix ℂ e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  rw [← Matrix.permMatrix_mul]
  simp

private theorem permMatrix_reindex {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    Matrix.reindex e e A =
      Equiv.Perm.permMatrix ℂ e.symm * A *
        Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e.symm) := by
  calc
    Matrix.reindex e e A = A.submatrix e.symm e.symm := Matrix.reindex_apply e e A
    _ = (A.submatrix e.symm id).submatrix id e.symm := by ext; rfl
    _ = (Equiv.Perm.permMatrix ℂ e.symm * A) *
          Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e.symm) := by
      rw [Matrix.conjTranspose_permMatrix]
      change (A.submatrix e.symm id).submatrix id e.symm =
        (e.symm.toPEquiv.toMatrix * A) * e.toPEquiv.toMatrix
      rw [← PEquiv.mul_toMatrix_toPEquiv (A.submatrix e.symm id) e,
        ← PEquiv.toMatrix_toPEquiv_mul e.symm A]

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
theorem polarCoherence : PolarCoherence.{u,v,w} := by
  refine {
    permutation_unitary := ?_
    permutation_reindex := ?_
    permutation_gram := ?_
    permutation_polar := ?_
    permutation_homotopy := ?_
    reindex_identity := ?_
    reindex_composition := ?_
    block_associativity := ?_
    block_symmetry := ?_
    block_empty_right := ?_
    block_empty_left := ?_
    numbered_block := ?_
    numbered_gram := ?_
    numbered_polar := ?_
    numbered_homotopy := ?_
    numbered_empty_right := ?_
    numbered_empty_left := ?_
    retraction_bridge := ?_
    homotopy_bridge := ?_ }
  · intro ι _ _ e
    exact permMatrix_mem_unitary e
  · intro ι _ _ e A
    exact permMatrix_reindex e A
  · intro ι _ _ e A
    calc
      gramSqrt (Equiv.Perm.permMatrix ℂ e * A *
          Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e)) =
          gramSqrt (Matrix.reindex e.symm e.symm A) := by
            congr 1
            simpa using (permMatrix_reindex e.symm A).symm
      _ = Matrix.reindex e.symm e.symm (gramSqrt A) := gramSqrt_reindex e.symm A
      _ = Equiv.Perm.permMatrix ℂ e * gramSqrt A *
            Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e) := by
        simpa using permMatrix_reindex e.symm (gramSqrt A)
  · intro ι _ _ e A hA
    apply polarFactor_unitary_covariant A (Equiv.Perm.permMatrix ℂ e)
      (Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e)) hA
      (permMatrix_mem_unitary e) ?_
    rw [Matrix.conjTranspose_permMatrix]
    exact permMatrix_mem_unitary e.symm
  · intro ι _ _ e A hA t
    apply polarHomotopy_unitary_covariant A (Equiv.Perm.permMatrix ℂ e)
      (Matrix.conjTranspose (Equiv.Perm.permMatrix ℂ e)) hA
      (permMatrix_mem_unitary e) ?_ t
    rw [Matrix.conjTranspose_permMatrix]
    exact permMatrix_mem_unitary e.symm
  · intro ι A
    exact Matrix.reindex_refl_refl A
  · intro ι κ μ e f A
    simpa only [Equiv.trans_apply] using
      congrArg (fun E : Matrix ι ι ℂ ≃ Matrix μ μ ℂ => E A)
        (Matrix.reindex_trans e e f f)
  · intro ι κ μ A B C
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · simp [Matrix.reindex_apply]
      · rcases j with j | j <;> simp [Matrix.reindex_apply]
    · rcases i with i | i
      · rcases j with j | j
        · simp [Matrix.reindex_apply]
        · rcases j with j | j <;> simp [Matrix.reindex_apply]
      · rcases j with j | j
        · simp [Matrix.reindex_apply]
        · rcases j with j | j <;> simp [Matrix.reindex_apply]
  · intro ι κ A B
    ext i j
    cases i <;> cases j <;> simp [Matrix.reindex_apply]
  · intro ι E _ A
    ext i j
    simp [Matrix.reindex_apply]
  · intro E ι _ A
    ext i j
    simp [Matrix.reindex_apply]
  · intro m n A B
    rfl
  · intro m n A B
    change gramSqrt (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (gramSqrt A) 0 0 (gramSqrt B))
    rw [gramSqrt_reindex, gramSqrt_fromBlocks]
  · intro m n A B hA hB
    have hBlock := fromBlocks_isUnit A B hA hB
    change polarFactor (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (polarFactor A) 0 0 (polarFactor B))
    rw [polarFactor_reindex finSumFinEquiv _ hBlock, polarFactor_fromBlocks A B hA hB]
  · intro m n A B hA hB t
    have hBlock := fromBlocks_isUnit A B hA hB
    change polarHomotopy t (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A 0 0 B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (polarHomotopy t A) 0 0 (polarHomotopy t B))
    rw [polarHomotopy_reindex finSumFinEquiv _ hBlock t,
      polarHomotopy_fromBlocks A B hA hB t]
  · intro n A
    ext i j
    have hmap (i : Fin n) :
        (finSumFinEquiv (m := n) (n := 0)).symm i = Sum.inl i := by
      simpa [Fin.castAdd] using
        (finSumFinEquiv_symm_apply_castAdd (m := n) (n := 0) i)
    simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply, hmap]
  · intro n A
    ext i j
    have hmap (i : Fin n) :
        (finSumFinEquiv (m := 0) (n := n)).symm
          (Fin.cast (Nat.zero_add n).symm i) = Sum.inr i := by
      have hcast : Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := by
        apply Fin.ext
        simp [Fin.natAdd]
      rw [hcast, finSumFinEquiv_symm_apply_natAdd]
    simp [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum, Matrix.reindex_apply, hmap]
  · intro n d a
    exact d.retraction_formula a
  · intro n d a t
    change (d.homotopy (t, a) : StableAdams.PolarDeformationRetraction.Mat n) =
      polarFactor (a : StableAdams.PolarDeformationRetraction.Mat n) *
        ((1 - (t : ℝ)) • gramSqrt (a : StableAdams.PolarDeformationRetraction.Mat n) +
          (t : ℝ) • (1 : StableAdams.PolarDeformationRetraction.Mat n))
    exact d.homotopy_formula t a

end StableAdams.MatrixPolarDecomposition.PolarEquivariance
