module

/-
Adapted from SauersML/group-approximation@f541c13486b24a4986380f16f97e6b61ee4da55f,
GroupApproximation/KTheory/MatrixProjection.lean (SHA256 6181b55735aaf5e78aa9ca39d1c72aaa1bd533f15ad3822d4731d841aeb42500)
and GroupApproximation/Analysis/FiniteCStarMurrayVonNeumann.lean (Apache License 2.0).
-/
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Matrix.Block
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open Matrix

/-- Murray–von Neumann equivalence, implemented by a partial isometry. -/
def MurrayVonNeumannEquiv {A : Type*} [Mul A] [Star A] (p q : A) : Prop :=
  ∃ v : A, star v * v = p ∧ v * star v = q

/-- A star projection is Murray–von Neumann equivalent to itself. -/
theorem MurrayVonNeumannEquiv.refl {A : Type*} [Mul A] [Star A] {p : A}
    (hp : IsStarProjection p) : MurrayVonNeumannEquiv p p :=
  ⟨p, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

variable {A : Type*} {m n N M : ℕ}

section Defs

variable [Zero A]

/-- **The block-diagonal sum** of a square matrix of size `m` and a square
matrix of size `n`, reindexed along `finSumFinEquiv` to a square matrix of size
`m + n`.

Over `A = C(X, ℂ)` and for projections this is the direct sum of the two
vector bundles they present. -/
def blockSum (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin (m + n)) (Fin (m + n)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p 0 0 q)

@[simp]
theorem blockSum_apply_castAdd_castAdd (p : Matrix (Fin m) (Fin m) A)
    (q : Matrix (Fin n) (Fin n) A) (i j : Fin m) :
    blockSum p q (Fin.castAdd n i) (Fin.castAdd n j) = p i j := by
  simp [blockSum, Matrix.submatrix_apply]

@[simp]
theorem blockSum_apply_natAdd_natAdd (p : Matrix (Fin m) (Fin m) A)
    (q : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    blockSum p q (Fin.natAdd m i) (Fin.natAdd m j) = q i j := by
  simp [blockSum, Matrix.submatrix_apply]

end Defs

section Ring

variable [NonUnitalNonAssocSemiring A]

/-- **Block sums multiply blockwise.**  This is the identity that makes the
direct sum of bundles a monoid operation on projections. -/
@[simp]
theorem blockSum_mul_blockSum (p₁ p₂ : Matrix (Fin m) (Fin m) A)
    (q₁ q₂ : Matrix (Fin n) (Fin n) A) :
    blockSum p₁ q₁ * blockSum p₂ q₂ = blockSum (p₁ * p₂) (q₁ * q₂) := by
  simp [blockSum, Matrix.fromBlocks_multiply]

variable [StarRing A]

/-- Block sums are `star`-compatible: the adjoint of a block sum is the block
sum of the adjoints. -/
@[simp]
theorem star_blockSum (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A) :
    star (blockSum p q) = blockSum (star p) (star q) := by
  simp [blockSum, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]

/-- **A block sum of projections is a projection.** -/
theorem isStarProjection_blockSum {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (blockSum p q) := by
  refine ⟨?_, ?_⟩
  · show blockSum p q * blockSum p q = blockSum p q
    rw [blockSum_mul_blockSum, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  · show star (blockSum p q) = blockSum p q
    rw [star_blockSum, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

/-- **Murray--von Neumann equivalence is additive under block sums.**

Over `C(X, ℂ)` this is the statement that isomorphic bundles have isomorphic
direct sums, and it is the reason the quotient by Murray--von Neumann
equivalence carries an addition at all.  The implementer of the sum is the
block sum of the implementers -- no projection hypothesis is needed. -/
theorem murrayVonNeumannEquiv_blockSum {p₁ p₂ : Matrix (Fin m) (Fin m) A}
    {q₁ q₂ : Matrix (Fin n) (Fin n) A}
    (hp : MurrayVonNeumannEquiv p₁ p₂) (hq : MurrayVonNeumannEquiv q₁ q₂) :
    MurrayVonNeumannEquiv (blockSum p₁ q₁) (blockSum p₂ q₂) := by
  obtain ⟨v, hv₁, hv₂⟩ := hp
  obtain ⟨w, hw₁, hw₂⟩ := hq
  refine ⟨blockSum v w, ?_, ?_⟩
  · rw [star_blockSum, blockSum_mul_blockSum, hv₁, hw₁]
  · rw [star_blockSum, blockSum_mul_blockSum, hv₂, hw₂]

/-- Reindexing preserves projections. -/
theorem isStarProjection_submatrix {p : Matrix (Fin N) (Fin N) A}
    (e : Fin M ≃ Fin N) (hp : IsStarProjection p) :
    IsStarProjection (p.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · show p.submatrix e e * p.submatrix e e = p.submatrix e e
    rw [Matrix.submatrix_mul_equiv, hp.isIdempotentElem.eq]
  · show star (p.submatrix e e) = p.submatrix e e
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
    rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]

end Ring


end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
