module

public import StableAdams.Analysis.Complex.Wirtinger.Dbar
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Cauchy–Riemann equations in several variables

* `differentiableAt_of_dbarJ_eq_zero`: a real-differentiable function with `∂F/∂z̄_j = 0` for
  every `j` is complex-differentiable.
-/

noncomputable section

open Set Filter Topology Function

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (dbar dbarCLM)

variable {n : ℕ}

lemma incl_apply (j : Fin n) (a : ℂ) : incl j a = Pi.single j a := by
  ext i
  by_cases h : i = j
  · subst h; simp [incl]
  · simp [incl, h]

lemma differentiableAt_of_dbarJ_eq_zero {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) (h0 : ∀ j, dbarJ j F z = 0) : DifferentiableAt ℂ F z := by
  classical
  rw [differentiableAt_iff_restrictScalars ℝ hF]
  set D := fderiv ℝ F z
  have hDI : ∀ j, D (Pi.single j Complex.I) = Complex.I * D (Pi.single j 1) := by
    intro j
    have h := h0 j
    rw [dbarJ_eq_of_differentiableAt j hF, Artin.dbarCLM_apply] at h
    simp only [ContinuousLinearMap.comp_apply, incl_apply] at h
    have : D (Pi.single j 1) + Complex.I * D (Pi.single j Complex.I) = 0 := by
      have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.1 h).resolve_left h2
    linear_combination (-Complex.I) * this + D (Pi.single j Complex.I) * Complex.I_sq
  have hDs : ∀ j (a : ℂ), D (Pi.single j a) = a * D (Pi.single j 1) := by
    intro j a
    have ha : (Pi.single j a : Fin n → ℂ) =
        (a.re : ℝ) • (Pi.single j (1 : ℂ) : Fin n → ℂ) +
          (a.im : ℝ) • (Pi.single j Complex.I : Fin n → ℂ) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [Complex.real_smul, Complex.re_add_im]
      · simp [hi]
    rw [ha, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hDI]
    conv_rhs => rw [← Complex.re_add_im a]
    ring
  refine ⟨∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).smulRight
    (D (Pi.single j 1)), ?_⟩
  ext v
  simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hv : v = ∑ j, (Pi.single j (v j) : Fin n → ℂ) := (Finset.univ_sum_single v).symm
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hDs j (v j)]

end SCV

end StableAdams.EtaleHomotopyType
