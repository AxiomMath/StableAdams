module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Add a target complement to a rectangular finite projection frame

A partial isometry from P to S becomes a frame from P plus the orthogonal
complement of S to a full trivial family. The matrix is the concatenation
of the original partial isometry with `1-S`, relabelled to the finite block
index used by projection-cycle K₀.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {n : ℕ}

/-- A rectangular frame together with the complement of its target. -/
def complementFrameMatrix
    (v q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin (n + n)) ℂ :=
  (Matrix.fromCols v (1 - q)).submatrix (Equiv.refl (Fin n))
    finSumFinEquiv.symm

private theorem complementFrameMatrix_adjoint_mul
    (v p q : Matrix (Fin n) (Fin n) ℂ)
    (hq : IsStarProjection q)
    (hvp : vᴴ * v = p) (hvq : v * vᴴ = q) :
    (complementFrameMatrix v q)ᴴ * complementFrameMatrix v q =
      blockSum p (1 - q) := by
  have hqstar : qᴴ = q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hq.isSelfAdjoint.star_eq
  have hvq_support : q * v = v :=
    targetProjection_mul_rectangular v q hq hvq
  have hcv : (1 - q) * v = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hvq_support, sub_self]
  have hvc : vᴴ * (1 - q) = 0 := by
    have h := congrArg Matrix.conjTranspose hcv
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hqstar,
      Matrix.conjTranspose_conjTranspose] using h
  have hcc : (1 - q) * (1 - q) = 1 - q :=
    hq.one_sub.isIdempotentElem.eq
  unfold complementFrameMatrix
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromRows_mul_fromCols, hvp, hvc]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hqstar,
    hcv, hcc]
  rfl

/-- Matrix multiplication of two complement-extended frames reads as the
ordinary partial-isometry transition plus the fixed complement. -/
theorem complementFrameMatrix_mul_adjoint
    (v w q : Matrix (Fin n) (Fin n) ℂ)
    (hq : IsStarProjection q) :
    complementFrameMatrix v q * (complementFrameMatrix w q)ᴴ =
      v * wᴴ + (1 - q) := by
  have hqstar : qᴴ = q := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hq.isSelfAdjoint.star_eq
  have hcc : (1 - q) * (1 - q) = 1 - q :=
    hq.one_sub.isIdempotentElem.eq
  unfold complementFrameMatrix
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hqstar,
    hcc]
  rfl

variable {Y : Type*} [TopologicalSpace Y]
variable {P S : ProjectionFamily Y (Fin n)}

/-- Any continuous rectangular frame into S extends, after adding S's
orthogonal complement, to a frame into the full rank n family. -/
def ProjectionIso.adjoinTargetComplement (e : ProjectionIso P S) :
    ProjectionIso (P.blockDirectSum S.complement) (fullFamily Y n) where
  hom y := complementFrameMatrix (e.hom y) (S y)
  continuous_hom := by
    refine continuous_matrix fun i j => ?_
    change Continuous (fun y =>
      Matrix.fromCols (e.hom y) (1 - S y)
        i (finSumFinEquiv.symm j))
    cases hj : finSumFinEquiv.symm j with
    | inl k =>
        simpa only [hj, Matrix.fromCols_apply_inl] using
          e.continuous_hom.matrix_elem i k
    | inr k =>
        have hc : Continuous (fun y : Y =>
            (1 : Matrix (Fin n) (Fin n) ℂ) - S y) :=
          continuous_const.sub S.continuous
        simpa only [hj, Matrix.fromCols_apply_inr] using hc.matrix_elem i k
  adjoint_mul y := by
    rw [ProjectionFamily.blockDirectSum_apply, ProjectionFamily.complement_apply]
    exact complementFrameMatrix_adjoint_mul (e.hom y) (P y) (S y)
      (S.isStarProjection y) (e.adjoint_mul y) (e.mul_adjoint y)
  mul_adjoint y := by
    rw [fullFamily_apply]
    rw [complementFrameMatrix_mul_adjoint _ _ _ (S.isStarProjection y),
      e.mul_adjoint y]
    abel

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
