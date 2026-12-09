module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.TorusNormalizer
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The maximal torus theorem for `U(ι)`

Every unitary matrix is conjugate, by a unitary matrix, into the compact diagonal torus. The proof
diagonalizes the commuting Hermitian pair `U + U*`, `i (U - U*)` simultaneously (joint eigenspaces
of commuting symmetric operators) and assembles a unitary matrix from an orthonormal joint
eigenbasis. Combined with Weyl-conjugacy of conjugate torus elements, conjugacy classes of `U(ι)`
correspond to `Σ_ι`-orbits on `T_ι^c`, so a conjugation-invariant function on `U(ι)` is determined
by its (Weyl-invariant) restriction to `T_ι^c`.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix Module Module.End

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- An orthonormal eigenbasis of `U` gives a unitary matrix conjugating `U` to a diagonal. -/
theorem conj_diagonal_of_eigenbasis (U : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (μ : ι → ℂ) (hb : ∀ j, U *ᵥ ⇑(b j) = μ j • ⇑(b j)) :
    let W := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
    W ∈ unitaryGroup ι ℂ ∧ star W * U * W = diagonal μ := by
  intro W
  have hW : W ∈ unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨hW, ?_⟩
  have hcol : ∀ j, W *ᵥ Pi.single j 1 = ⇑(b j) := fun j => by
    rw [mulVec_single_one]; rfl
  have hstar : ∀ j, star W *ᵥ ⇑(b j) = Pi.single j 1 := fun j => by
    rw [← hcol, mulVec_mulVec, (mem_unitaryGroup_iff').mp hW, one_mulVec]
  ext i j
  have key : (star W * U * W) *ᵥ Pi.single j 1 = diagonal μ *ᵥ Pi.single j 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hcol, hb, mulVec_smul, hstar, diagonal_mulVec_single]
    ext l
    by_cases h : l = j <;> simp [h]
  have := congrFun key i
  rw [mulVec_single_one, mulVec_single_one] at this
  exact this

variable {U : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
private theorem hermitian_add (U : Matrix ι ι ℂ) : (U + Uᴴ).IsHermitian := by
  simp [IsHermitian, conjTranspose_add, add_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem hermitian_sub (U : Matrix ι ι ℂ) : (Complex.I • (U - Uᴴ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

private theorem commute_parts (hU : U ∈ unitaryGroup ι ℂ) :
    Commute (U + Uᴴ) (Complex.I • (U - Uᴴ)) := by
  have h1 : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp hU
  have h2 : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hU
  refine (Commute.smul_right ?_ _)
  change (U + Uᴴ) * (U - Uᴴ) = (U - Uᴴ) * (U + Uᴴ)
  simp only [add_mul, mul_sub, sub_mul, mul_add, h1, h2]
  abel

omit [Fintype ι] [DecidableEq ι] in
private theorem two_mul_eq_parts (U : Matrix ι ι ℂ) :
    (2 : ℂ) • U = (U + Uᴴ) - Complex.I • (Complex.I • (U - Uᴴ)) := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
  abel

/-- Commuting symmetric operators on a finite-dimensional complex inner product space have an
orthonormal joint eigenbasis. -/
theorem exists_joint_eigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : finrank ℂ E = n) {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAB : Commute A B) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (α β : Fin n → ℂ),
      ∀ j, A (b j) = α j • b j ∧ B (b j) = β j • b j := by
  classical
  let V : ℂ × ℂ → Submodule ℂ E := fun i => eigenspace A i.2 ⊓ eigenspace B i.1
  have hV0 : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB
  have hV0' : OrthogonalFamily ℂ (fun i => V i) fun i => (V i).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB
  have hN : {i | V i ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hV0.submodule_iSupIndep
  let _ : Fintype {i // V i ≠ ⊥} := hN.fintype
  have hV : DirectSum.IsInternal fun i : {i // V i ≠ ⊥} => V i :=
    DirectSum.isInternal_ne_bot_iff.mpr hV0
  have hV' : OrthogonalFamily ℂ (fun i : {i // V i ≠ ⊥} => V i) fun i => (V i).subtypeₗᵢ :=
    hV0'.comp Subtype.val_injective
  refine ⟨hV.subordinateOrthonormalBasis hn hV',
    fun a => (hV.subordinateOrthonormalBasisIndex hn a hV').1.2,
    fun a => (hV.subordinateOrthonormalBasisIndex hn a hV').1.1, fun a => ?_⟩
  have hmem := hV.subordinateOrthonormalBasis_subordinate hn a hV'
  rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff] at hmem
  exact hmem

/-- Every unitary matrix has an orthonormal eigenbasis. -/
theorem exists_eigenbasis_of_unitary (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (μ : ι → ℂ),
      ∀ j, U *ᵥ ⇑(b j) = μ j • ⇑(b j) := by
  have hA : (toEuclideanLin (U + Uᴴ)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (hermitian_add U)
  have hB : (toEuclideanLin (Complex.I • (U - Uᴴ))).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (hermitian_sub U)
  have hAB : Commute (toEuclideanLin (U + Uᴴ)) (toEuclideanLin (Complex.I • (U - Uᴴ))) := by
    change _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← toLpLin_mul_same, ← toLpLin_mul_same,
      (commute_parts hU).eq]
  obtain ⟨b0, α, β, hb0⟩ := exists_joint_eigenbasis (E := EuclideanSpace ℂ ι)
    (n := Fintype.card ι) finrank_euclideanSpace hA hB hAB
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine ⟨b0.reindex e, fun j => (1 / 2 : ℂ) * (α (e.symm j) - Complex.I * β (e.symm j)),
    fun j => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  obtain ⟨ha, hb⟩ := hb0 (e.symm j)
  have ha' : (U + Uᴴ) *ᵥ ⇑(b0 (e.symm j)) = α (e.symm j) • ⇑(b0 (e.symm j)) :=
    congrArg WithLp.ofLp ha
  have hb' : (Complex.I • (U - Uᴴ)) *ᵥ ⇑(b0 (e.symm j)) = β (e.symm j) • ⇑(b0 (e.symm j)) :=
    congrArg WithLp.ofLp hb
  have h2 : (2 : ℂ) • (U *ᵥ ⇑(b0 (e.symm j))) = (2 : ℂ) • (((1 / 2 : ℂ) *
      (α (e.symm j) - Complex.I * β (e.symm j))) • ⇑(b0 (e.symm j))) := by
    rw [← smul_mulVec, two_mul_eq_parts, sub_mulVec, smul_mulVec, ha', hb', smul_smul, smul_smul,
      ← sub_smul]
    congr 1
    ring
  exact smul_right_injective _ two_ne_zero h2

/-- **Maximal torus theorem for `U(ι)`**: every unitary is unitarily conjugate into `T_ι^c`. -/
theorem exists_conj_mem_torusU (u : UG ι) : ∃ w : UG ι, w * u * w⁻¹ ∈ torusU ι := by
  obtain ⟨b, μ, hb⟩ := exists_eigenbasis_of_unitary u.2
  obtain ⟨hW, hdiag⟩ := conj_diagonal_of_eigenbasis (u : Matrix ι ι ℂ) b μ hb
  set W := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  let w : UG ι := ⟨star W, Unitary.star_mem hW⟩
  refine ⟨w, ?_⟩
  rw [mem_torusU_iff]
  change ((star W * (u : Matrix ι ι ℂ) * star (star W)) : Matrix ι ι ℂ).IsDiag
  rw [star_star, hdiag]
  exact isDiag_diagonal _

end StableAdams.ConnectiveComplexKTheory
