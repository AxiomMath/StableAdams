module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.FreeSummand
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

namespace StableAdams.ProjectiveLineSphere

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def bloch (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + x 0) / 2 : ℝ), ((x 1 : ℂ) - Complex.I * x 2) / 2;
      ((x 1 : ℂ) + Complex.I * x 2) / 2, ((1 - x 0) / 2 : ℝ)]

theorem sphere_equation (x : Sphere) :
    (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.1
  have hn : ‖x.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  simpa [hn, Fin.sum_univ_succ, add_assoc] using h.symm

theorem bloch_trace (x : EuclideanSpace ℝ (Fin 3)) : trace (bloch x) = 1 := by
  simp [bloch, trace, Fin.sum_univ_two]
  ring

theorem bloch_hermitian (x : EuclideanSpace ℝ (Fin 3)) : (bloch x)ᴴ = bloch x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch, conjTranspose_apply, sub_eq_add_neg]

theorem bloch_idempotent (x : Sphere) : bloch x.1 * bloch x.1 = bloch x.1 := by
  have h := sphere_equation x
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bloch, mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

def toGrass (x : Sphere) : Grass 1 2 :=
  ⟨bloch x.1, isStarProjection_iff'.mpr
    ⟨bloch_idempotent x, by rw [star_eq_conjTranspose]; exact bloch_hermitian x.1⟩,
    by
      have h := rank_eq_trace (bloch_idempotent x)
      rw [bloch_trace] at h
      exact_mod_cast h⟩

def coordinates (P : Grass 1 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(P.1 0 0 - P.1 1 1).re, 2 * (P.1 0 1).re, -2 * (P.1 0 1).im]

theorem grass_diag_im (P : Grass 1 2) (i : Fin 2) : (P.1 i i).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun (herm_grass P) i) i)
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  linarith

theorem grass_lower_re (P : Grass 1 2) : (P.1 1 0).re = (P.1 0 1).re := by
  have h := congrArg Complex.re (congrFun (congrFun (herm_grass P) 0) 1)
  simpa [conjTranspose_apply] using h

theorem grass_lower_im (P : Grass 1 2) : (P.1 1 0).im = -(P.1 0 1).im := by
  have h := congrArg Complex.im (congrFun (congrFun (herm_grass P) 0) 1)
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  linarith

theorem grass_trace_re (P : Grass 1 2) : (P.1 0 0).re + (P.1 1 1).re = 1 := by
  simpa [trace, Fin.sum_univ_two] using congrArg Complex.re (trace_grass12 P)

theorem coordinates_norm (P : Grass 1 2) : ‖coordinates P‖ = 1 := by
  have hi := congrArg Complex.re
    (congrFun (congrFun P.2.1.isIdempotentElem.eq 0) 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    grass_diag_im, grass_lower_re, grass_lower_im] at hi
  have ht := grass_trace_re P
  have hd : (P.1 1 1).re = 1 - (P.1 0 0).re := by linarith
  have hn : ‖coordinates P‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [coordinates, Fin.sum_univ_succ, hd]
    nlinarith
  nlinarith [norm_nonneg (coordinates P)]

def toSphere (P : Grass 1 2) : Sphere :=
  ⟨coordinates P, by simpa only [Metric.mem_sphere, dist_zero_right] using coordinates_norm P⟩

theorem toSphere_toGrass (x : Sphere) : toSphere (toGrass x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [toSphere, coordinates, toGrass, bloch] <;> ring

theorem toGrass_toSphere (P : Grass 1 2) : toGrass (toSphere P) = P := by
  apply Subtype.ext
  have ht := grass_trace_re P
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toGrass, bloch, toSphere, coordinates, grass_diag_im,
      grass_lower_re, grass_lower_im] <;> linarith

theorem continuous_bloch : Continuous bloch := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [bloch] <;> fun_prop

theorem continuous_toGrass : Continuous toGrass :=
  (continuous_bloch.comp continuous_subtype_val).subtype_mk _

theorem continuous_coordinates : Continuous coordinates := by
  have hc (i j : Fin 2) : Continuous (fun P : Grass 1 2 ↦ P.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold coordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Complex.continuous_re.comp (hc 0 0)).sub (Complex.continuous_re.comp (hc 1 1))
  · exact continuous_const.mul (Complex.continuous_re.comp (hc 0 1))
  · exact continuous_const.mul (Complex.continuous_im.comp (hc 0 1))

theorem continuous_toSphere : Continuous toSphere :=
  continuous_coordinates.subtype_mk _

def sphereGrassHomeomorph : Sphere ≃ₜ Grass 1 2 where
  toFun := toGrass
  invFun := toSphere
  left_inv := toSphere_toGrass
  right_inv := toGrass_toSphere
  continuous_toFun := continuous_toGrass
  continuous_invFun := continuous_toSphere

def sphereBasepoint : Sphere :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_succ]⟩

theorem sphereGrassHomeomorph_basepoint : sphereGrassHomeomorph sphereBasepoint = cp1Pt := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sphereGrassHomeomorph, toGrass, sphereBasepoint, bloch, cp1Pt, phiM,
      rho, dotProduct, Fin.sum_univ_two, vecMulVec, Matrix.cons_val_succ] <;> rfl

end StableAdams.ProjectiveLineSphere
