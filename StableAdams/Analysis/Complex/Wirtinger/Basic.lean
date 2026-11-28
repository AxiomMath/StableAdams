module

public import StableAdams.Analysis.Complex.Wirtinger.Dbar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Wirtinger.CauchyRiemann

@[expose] public section

/-!
# Wirtinger derivatives on `ℂⁿ` and integration by parts

* `dzJ j F z = ∂F/∂z_j (z) = ½ (DF(z) eⱼ - i DF(z)(i eⱼ))`, alongside `dbarJ j F z = ∂F/∂z̄_j (z)`.
* `dbarJ_conj`: `∂(F̄)/∂z̄_j = conj (∂F/∂z_j)`.
* **`integral_mul_dbarJ`**, **`integral_mul_dzJ`**: for `C¹` functions `F`, `G`, one of them
  compactly supported, `∫ F · ∂G/∂z̄_j = -∫ ∂F/∂z̄_j · G` and likewise for `∂/∂z_j`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV
open Artin (dbarCLM)

variable {n : ℕ}

/-- The functional `φ ↦ ½ (φ 1 - i φ i)`. -/
def dzCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1 / 2 : ℂ) • ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) -
    (Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ))

lemma dzCLM_apply (φ : ℂ →L[ℝ] ℂ) : dzCLM φ = (1 / 2 : ℂ) * (φ 1 - Complex.I * φ Complex.I) := by
  simp [dzCLM, smul_eq_mul]

/-- `∂/∂z_j`. -/
def dzJ (j : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  dzCLM ((fderiv ℝ F z).comp (incl j))

lemma dbarJ_apply' {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z) :
    dbarJ j F z = (1 / 2 : ℂ) * (fderiv ℝ F z (Pi.single j 1) +
      Complex.I * fderiv ℝ F z (Pi.single j Complex.I)) := by
  rw [dbarJ_eq_of_differentiableAt j hF, Artin.dbarCLM_apply]
  simp [incl_apply]

lemma dzJ_apply' (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    dzJ j F z = (1 / 2 : ℂ) * (fderiv ℝ F z (Pi.single j 1) -
      Complex.I * fderiv ℝ F z (Pi.single j Complex.I)) := by
  rw [dzJ, dzCLM_apply]
  simp [incl_apply]

lemma fderiv_conj {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hF : DifferentiableAt ℝ F z)
    (v : Fin n → ℂ) : fderiv ℝ (fun w => conj (F w)) z v = conj (fderiv ℝ F z v) := by
  have h : HasFDerivAt (fun w => conj (F w)) (Complex.conjCLE.toContinuousLinearMap.comp
      (fderiv ℝ F z)) z := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hF.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- `∂(F̄)/∂z̄_j = conj (∂F/∂z_j)`. -/
lemma dbarJ_conj {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z) :
    dbarJ j (fun w => conj (F w)) z = conj (dzJ j F z) := by
  have hc : DifferentiableAt ℝ (fun w => conj (F w)) z :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp z hF
  rw [dbarJ_apply' j hc, dzJ_apply', fderiv_conj hF, fderiv_conj hF]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- Integration by parts in a real direction. -/
lemma integral_mul_fderiv {F G : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport F ∨ HasCompactSupport G) (v : Fin n → ℂ) :
    ∫ z, F z * fderiv ℝ G z v = -∫ z, fderiv ℝ F z v * G z := by
  have hFd : ∀ z, DifferentiableAt ℝ F z := fun z => hF.differentiable (by simp) z
  have hGd : ∀ z, DifferentiableAt ℝ G z := fun z => hG.differentiable (by simp) z
  have hFc' : Continuous fun z => fderiv ℝ F z v :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc' : Continuous fun z => fderiv ℝ G z v :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {A B : (Fin n → ℂ) → ℂ}, Continuous A → Continuous B →
      (HasCompactSupport A ∨ HasCompactSupport B) → Integrable fun z => A z * B z := by
    intro A B hA hB hAB
    rcases hAB with h | h
    · exact (hA.mul hB).integrable_of_hasCompactSupport h.mul_right
    · exact (hA.mul hB).integrable_of_hasCompactSupport h.mul_left
  have hFsupp : HasCompactSupport F → HasCompactSupport fun z => fderiv ℝ F z v := fun h =>
    (h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)
  have hGsupp : HasCompactSupport G → HasCompactSupport fun z => fderiv ℝ G z v := fun h =>
    (h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ (fun z _ => hFd z)
    (fun z _ => hGd z)
  · exact hint hFc' hG.continuous (hc.imp hFsupp id)
  · exact hint hF.continuous hGc' (hc.imp id hGsupp)
  · exact hint hF.continuous hG.continuous hc

/-- **Integration by parts for `∂/∂z̄_j`.** -/
theorem integral_mul_dbarJ {F G : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport F ∨ HasCompactSupport G) (j : Fin n) :
    ∫ z, F z * dbarJ j G z = -∫ z, dbarJ j F z * G z := by
  have hFd : ∀ z, DifferentiableAt ℝ F z := fun z => hF.differentiable (by simp) z
  have hGd : ∀ z, DifferentiableAt ℝ G z := fun z => hG.differentiable (by simp) z
  have e1 := integral_mul_fderiv hF hG hc (Pi.single j 1)
  have e2 := integral_mul_fderiv hF hG hc (Pi.single j Complex.I)
  have hint : ∀ v, Integrable fun z => F z * fderiv ℝ G z v := by
    intro v
    have hGc' : Continuous fun z => fderiv ℝ G z v :=
      (hG.continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hc with h | h
    · exact (hF.continuous.mul hGc').integrable_of_hasCompactSupport h.mul_right
    · exact (hF.continuous.mul hGc').integrable_of_hasCompactSupport
        ((h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)).mul_left
  have hint' : ∀ v, Integrable fun z => fderiv ℝ F z v * G z := by
    intro v
    have hFc' : Continuous fun z => fderiv ℝ F z v :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hc with h | h
    · exact (hFc'.mul hG.continuous).integrable_of_hasCompactSupport
        ((h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)).mul_right
    · exact (hFc'.mul hG.continuous).integrable_of_hasCompactSupport h.mul_left
  simp_rw [dbarJ_apply' j (hGd _), dbarJ_apply' j (hFd _)]
  have l1 : ∫ z, F z * ((1 / 2 : ℂ) * (fderiv ℝ G z (Pi.single j 1) +
      Complex.I * fderiv ℝ G z (Pi.single j Complex.I))) =
      (1 / 2 : ℂ) * ((∫ z, F z * fderiv ℝ G z (Pi.single j 1)) +
        Complex.I * ∫ z, F z * fderiv ℝ G z (Pi.single j Complex.I)) := by
    rw [← integral_const_mul, ← integral_add (hint _) ((hint _).const_mul _), ← integral_const_mul]
    congr 1; funext z; ring
  have l2 : ∫ z, (1 / 2 : ℂ) * (fderiv ℝ F z (Pi.single j 1) +
      Complex.I * fderiv ℝ F z (Pi.single j Complex.I)) * G z =
      (1 / 2 : ℂ) * ((∫ z, fderiv ℝ F z (Pi.single j 1) * G z) +
        Complex.I * ∫ z, fderiv ℝ F z (Pi.single j Complex.I) * G z) := by
    rw [← integral_const_mul, ← integral_add (hint' _) ((hint' _).const_mul _), ← integral_const_mul]
    congr 1; funext z; ring
  rw [l1, l2, e1, e2]
  ring

/-- **Integration by parts for `∂/∂z_j`.** -/
theorem integral_mul_dzJ {F G : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hc : HasCompactSupport F ∨ HasCompactSupport G) (j : Fin n) :
    ∫ z, F z * dzJ j G z = -∫ z, dzJ j F z * G z := by
  have hint : ∀ v, Integrable fun z => F z * fderiv ℝ G z v := by
    intro v
    have hGc' : Continuous fun z => fderiv ℝ G z v :=
      (hG.continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hc with h | h
    · exact (hF.continuous.mul hGc').integrable_of_hasCompactSupport h.mul_right
    · exact (hF.continuous.mul hGc').integrable_of_hasCompactSupport
        ((h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)).mul_left
  have hint' : ∀ v, Integrable fun z => fderiv ℝ F z v * G z := by
    intro v
    have hFc' : Continuous fun z => fderiv ℝ F z v :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hc with h | h
    · exact (hFc'.mul hG.continuous).integrable_of_hasCompactSupport
        ((h.fderiv ℝ).comp_left (g := fun L : (Fin n → ℂ) →L[ℝ] ℂ => L v) (by simp)).mul_right
    · exact (hFc'.mul hG.continuous).integrable_of_hasCompactSupport h.mul_left
  have e1 := integral_mul_fderiv hF hG hc (Pi.single j 1)
  have e2 := integral_mul_fderiv hF hG hc (Pi.single j Complex.I)
  simp_rw [dzJ_apply']
  have l1 : ∫ z, F z * ((1 / 2 : ℂ) * (fderiv ℝ G z (Pi.single j 1) -
      Complex.I * fderiv ℝ G z (Pi.single j Complex.I))) =
      (1 / 2 : ℂ) * ((∫ z, F z * fderiv ℝ G z (Pi.single j 1)) -
        Complex.I * ∫ z, F z * fderiv ℝ G z (Pi.single j Complex.I)) := by
    rw [← integral_const_mul, ← integral_sub (hint _) ((hint _).const_mul _), ← integral_const_mul]
    congr 1; funext z; ring
  have l2 : ∫ z, (1 / 2 : ℂ) * (fderiv ℝ F z (Pi.single j 1) -
      Complex.I * fderiv ℝ F z (Pi.single j Complex.I)) * G z =
      (1 / 2 : ℂ) * ((∫ z, fderiv ℝ F z (Pi.single j 1) * G z) -
        Complex.I * ∫ z, fderiv ℝ F z (Pi.single j Complex.I) * G z) := by
    rw [← integral_const_mul, ← integral_sub (hint' _) ((hint' _).const_mul _), ← integral_const_mul]
    congr 1; funext z; ring
  rw [l1, l2, e1, e2]
  ring

end L2

end StableAdams.EtaleHomotopyType
