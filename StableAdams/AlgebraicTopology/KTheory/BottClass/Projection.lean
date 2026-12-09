module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# An explicit projection on the exact Euclidean two-sphere

The standard 2 × 2 Bott projection is an elementary matrix-valued function
on the sphere in the benchmark. This file constructs the continuous projection matrix and proves its trace
is one. It does not prove a reduced K₀(S²) calculation, Bott periodicity, or
any Adams property.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix

abbrev SphereTwo := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The Euclidean sphere equation in three real coordinates. -/
theorem sphereTwo_sq_sum (s : SphereTwo) :
    (s.1 0)^2 + (s.1 1)^2 + (s.1 2)^2 = 1 := by
  have hn : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hsq : ‖s.1‖^2 = ∑ i : Fin 3, (s.1 i)^2 := by
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_congr rfl (fun _ _ => by rw [Real.norm_eq_abs, sq_abs])]
  rw [hn] at hsq
  norm_num at hsq
  simpa [Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using hsq.symm

/-- The first two sphere coordinates, viewed as a complex number. -/
noncomputable def sphereTwo_complex (s : SphereTwo) : ℂ :=
  Complex.equivRealProdCLM.symm (s.1 0, s.1 1)

@[simp] theorem sphereTwo_complex_re (s : SphereTwo) :
    (sphereTwo_complex s).re = s.1 0 := rfl

@[simp] theorem sphereTwo_complex_im (s : SphereTwo) :
    (sphereTwo_complex s).im = s.1 1 := rfl

/-- The complex coordinate is continuous on the sphere. -/
theorem continuous_sphereTwo_complex : Continuous sphereTwo_complex := by
  have h₀ : Continuous (fun s : SphereTwo => s.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  have h₁ : Continuous (fun s : SphereTwo => s.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  exact Complex.equivRealProdCLM.symm.continuous.comp (h₀.prodMk h₁)

/-- The sphere equation in one complex and one real coordinate. -/
theorem sphereTwo_complex_normSq (s : SphereTwo) :
    Complex.normSq (sphereTwo_complex s) + (s.1 2)^2 = 1 := by
  simpa only [Complex.normSq_apply, sphereTwo_complex_re, sphereTwo_complex_im,
    pow_two] using sphereTwo_sq_sum s

/-- The algebraic two by two projection formula in complex coordinates. -/
private noncomputable def bottMatrixOf (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + z) / 2, star w / 2;
     w / 2, (1 - z) / 2]

private theorem bottMatrixOf_isStarProjection (z w : ℂ)
    (hz : star z = z) (hw : star w * w = 1 - z^2) :
    IsStarProjection (bottMatrixOf z w) := by
  apply isStarProjection_iff'.mpr
  constructor
  · unfold bottMatrixOf
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp <;> (try simp only [starRingEnd_apply]) <;> ring_nf <;>
        linear_combination (1 / 4 : ℂ) * hw
  · rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bottMatrixOf, Matrix.conjTranspose_apply, star_div₀, hz]

/-- The standard rank-one Bott projection matrix on the exact two-sphere. -/
noncomputable def bottMatrix (s : SphereTwo) : Matrix (Fin 2) (Fin 2) ℂ :=
  bottMatrixOf (s.1 2) (sphereTwo_complex s)

/-- The Bott matrix is self-adjoint and idempotent at every sphere point. -/
theorem bottMatrix_isStarProjection (s : SphereTwo) : IsStarProjection (bottMatrix s) := by
  have hz : star (s.1 2 : ℂ) = (s.1 2 : ℂ) := by simp
  have hr : Complex.normSq (sphereTwo_complex s) = 1 - (s.1 2)^2 := by
    linarith [sphereTwo_complex_normSq s]
  have hw : star (sphereTwo_complex s) * sphereTwo_complex s =
      1 - (s.1 2 : ℂ)^2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast hr
  exact bottMatrixOf_isStarProjection _ _ hz hw

/-- The Bott projection matrix varies continuously over the sphere. -/
theorem continuous_bottMatrix : Continuous bottMatrix := by
  have h₂ : Continuous (fun s : SphereTwo => (s.1 2 : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)
  have hw : Continuous sphereTwo_complex := continuous_sphereTwo_complex
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa [bottMatrix, bottMatrixOf] using (continuous_const.add h₂).div_const (2 : ℂ)
  · simpa [bottMatrix, bottMatrixOf] using hw.star.div_const (2 : ℂ)
  · simpa [bottMatrix, bottMatrixOf] using hw.div_const (2 : ℂ)
  · simpa [bottMatrix, bottMatrixOf] using (continuous_const.sub h₂).div_const (2 : ℂ)

/-- The Bott matrix has trace one at every point. -/
theorem bottMatrix_trace (s : SphereTwo) : (bottMatrix s).trace = 1 := by
  simp only [bottMatrix, bottMatrixOf, Matrix.trace_fin_two_of]
  ring

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
