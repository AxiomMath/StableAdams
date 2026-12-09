module

public import StableAdams.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Calculus of Wirtinger derivatives

* `dirD v F z = DF(z) v`; `dzJ`/`dbarJ` as combinations of `dirD` (`dzJ_eq_dirD`, `dbarJ_eq_dirD`).
* `dirD_comm`: directional derivatives commute on `C²` functions.
* **`dbarJ_dzJ_comm`**: `∂/∂z̄_k ∂/∂z_j F = ∂/∂z_j ∂/∂z̄_k F` for smooth `F`.
* Product rules `dzJ_mul`, `dbarJ_mul`; `dzJ_conj` (`∂(F̄)/∂z_j = conj (∂F/∂z̄_j)`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ContDiff ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

/-- The directional derivative. -/
def dirD (v : Fin n → ℂ) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ := fderiv ℝ F z v

lemma dzJ_eq_dirD (j : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dzJ j F z = (1 / 2 : ℂ) * (dirD (Pi.single j 1) F z -
      Complex.I * dirD (Pi.single j Complex.I) F z) := dzJ_apply' F z j

lemma dbarJ_eq_dirD {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z) :
    dbarJ j F z = (1 / 2 : ℂ) * (dirD (Pi.single j 1) F z +
      Complex.I * dirD (Pi.single j Complex.I) F z) := dbarJ_apply' j hF

lemma contDiff_dirD {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (v : Fin n → ℂ) :
    ContDiff ℝ ∞ (dirD v F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasFDerivAt_dirD {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (v : Fin n → ℂ)
    (z : Fin n → ℂ) :
    HasFDerivAt (dirD v F) ((ContinuousLinearMap.apply ℝ ℂ v).comp
      (fderiv ℝ (fderiv ℝ F) z)) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt

lemma dirD_dirD {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (v w : Fin n → ℂ) (z : Fin n → ℂ) :
    dirD v (dirD w F) z = fderiv ℝ (fderiv ℝ F) z v w := by
  rw [dirD, (hasFDerivAt_dirD hF w z).fderiv]
  rfl

/-- **Directional derivatives commute.** -/
lemma dirD_comm {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (v w : Fin n → ℂ) (z : Fin n → ℂ) :
    dirD v (dirD w F) z = dirD w (dirD v F) z := by
  rw [dirD_dirD hF, dirD_dirD hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma dirD_add {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dirD v (fun w => F w + G w) z = dirD v F z + dirD v G z := by
  simp only [dirD]
  rw [show (fun w => F w + G w) = F + G from rfl, fderiv_add hF hG]
  rfl

lemma dirD_sub {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dirD v (fun w => F w - G w) z = dirD v F z - dirD v G z := by
  simp only [dirD]
  rw [show (fun w => F w - G w) = F - G from rfl, fderiv_sub hF hG]
  rfl

lemma dirD_const_mul {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ) (c : ℂ)
    (hF : DifferentiableAt ℝ F z) : dirD v (fun w => c * F w) z = c * dirD v F z := by
  simp only [dirD]
  rw [(hF.hasFDerivAt.const_mul c).fderiv]
  simp

lemma dirD_mul {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dirD v (fun w => F w * G w) z = dirD v F z * G z + F z * dirD v G z := by
  simp only [dirD]
  rw [show (fun w => F w * G w) = F * G from rfl, (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma dirD_comb_add {G₁ G₂ : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ) (a b : ℂ)
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) :
    dirD v (fun w => a * (G₁ w + b * G₂ w)) z = a * (dirD v G₁ z + b * dirD v G₂ z) := by
  have h : HasFDerivAt (fun w => a * (G₁ w + b * G₂ w))
      (a • (fderiv ℝ G₁ z + b • fderiv ℝ G₂ z)) z :=
    (h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_mul b)).const_mul a
  simp only [dirD]
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

lemma dirD_comb_sub {G₁ G₂ : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (v : Fin n → ℂ) (a b : ℂ)
    (h₁ : DifferentiableAt ℝ G₁ z) (h₂ : DifferentiableAt ℝ G₂ z) :
    dirD v (fun w => a * (G₁ w - b * G₂ w)) z = a * (dirD v G₁ z - b * dirD v G₂ z) := by
  have h : HasFDerivAt (fun w => a * (G₁ w - b * G₂ w))
      (a • (fderiv ℝ G₁ z - b • fderiv ℝ G₂ z)) z :=
    (h₁.hasFDerivAt.sub (h₂.hasFDerivAt.const_mul b)).const_mul a
  simp only [dirD]
  rw [h.fderiv]
  simp [smul_eq_mul]
  try ring

/-- **`∂/∂z̄_k` and `∂/∂z_j` commute on smooth functions.** -/
theorem dbarJ_dzJ_comm {F : (Fin n → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) (j k : Fin n)
    (z : Fin n → ℂ) : dbarJ k (dzJ j F) z = dzJ j (dbarJ k F) z := by
  have hd : ∀ v, ContDiff ℝ ∞ (dirD v F) := contDiff_dirD hF
  have hdd : ∀ v w, DifferentiableAt ℝ (dirD v F) w := fun v w =>
    (hd v).differentiable (by simp) w
  have hdzJ : dzJ j F = fun w => (1 / 2 : ℂ) * (dirD (Pi.single j 1) F w -
      Complex.I * dirD (Pi.single j Complex.I) F w) := funext fun w => dzJ_eq_dirD j F w
  have hFd : ∀ w, DifferentiableAt ℝ F w := fun w => hF.differentiable (by simp) w
  have hdbarJ : dbarJ k F = fun w => (1 / 2 : ℂ) * (dirD (Pi.single k 1) F w +
      Complex.I * dirD (Pi.single k Complex.I) F w) := funext fun w => dbarJ_eq_dirD k (hFd w)
  have hA : ContDiff ℝ ∞ (dzJ j F) := by
    rw [hdzJ]; exact contDiff_const.mul ((hd _).sub (contDiff_const.mul (hd _)))
  have hB : ContDiff ℝ ∞ (dbarJ k F) := by
    rw [hdbarJ]; exact contDiff_const.mul ((hd _).add (contDiff_const.mul (hd _)))
  rw [dbarJ_eq_dirD k (hA.differentiable (by simp) z), dzJ_eq_dirD j, hdzJ, hdbarJ]
  rw [dirD_comb_sub _ _ _ (hdd _ z) (hdd _ z), dirD_comb_sub _ _ _ (hdd _ z) (hdd _ z),
    dirD_comb_add _ _ _ (hdd _ z) (hdd _ z), dirD_comb_add _ _ _ (hdd _ z) (hdd _ z)]
  rw [dirD_comm hF (Pi.single k 1) (Pi.single j 1), dirD_comm hF (Pi.single k 1)
    (Pi.single j Complex.I), dirD_comm hF (Pi.single k Complex.I) (Pi.single j 1),
    dirD_comm hF (Pi.single k Complex.I) (Pi.single j Complex.I)]
  ring

/-- Product rule for `∂/∂z_j`. -/
lemma dzJ_mul {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dzJ j (fun w => F w * G w) z = dzJ j F z * G z + F z * dzJ j G z := by
  rw [dzJ_eq_dirD, dzJ_eq_dirD, dzJ_eq_dirD, dirD_mul _ hF hG, dirD_mul _ hF hG]
  ring

/-- Product rule for `∂/∂z̄_j`. -/
lemma dbarJ_mul {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dbarJ j (fun w => F w * G w) z = dbarJ j F z * G z + F z * dbarJ j G z := by
  change dbarJ j (F * G) z = _
  rw [dbarJ_eq_dirD j (hF.mul hG), dbarJ_eq_dirD j hF, dbarJ_eq_dirD j hG]
  change 1 / 2 * (dirD (Pi.single j 1) (fun w => F w * G w) z + Complex.I *
    dirD (Pi.single j Complex.I) (fun w => F w * G w) z) = _
  rw [dirD_mul _ hF hG, dirD_mul _ hF hG]
  ring

/-- `∂(F̄)/∂z_j = conj (∂F/∂z̄_j)`. -/
lemma dzJ_conj {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (j : Fin n) (hF : DifferentiableAt ℝ F z) :
    dzJ j (fun w => conj (F w)) z = conj (dbarJ j F z) := by
  rw [dzJ_apply', dbarJ_apply' j hF, fderiv_conj hF, fderiv_conj hF]
  simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

end L2

end StableAdams.EtaleHomotopyType
