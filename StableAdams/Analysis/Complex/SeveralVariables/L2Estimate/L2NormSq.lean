module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Squared `L²` norms for weighted measures

* `eLpNorm_two_sq`, `eLpNorm_sq_eq_lintegral`: the square of the `L²` norm is the `lintegral` of
  `‖F‖²`;
* `lintegral_wmeas`: `lintegral` against the weighted measure `wmeas Ω w` is the `lintegral` of
  `e^{-w} G` over `Ω`;
* `tendsto_zero_of_sq_le`: a sequence whose squares are dominated by a null sequence tends to `0`;
* `norm_sum_mul_sq_le`: `‖∑ⱼ aⱼ bⱼ‖² ≤ (∑ⱼ ‖aⱼ‖²) (∑ⱼ ‖bⱼ‖²)`;
* `tendsto_eLpNorm_of_tendsto_sub'`: convergence in `L²` to a function of finite `L²` norm implies
  convergence of the `L²` norms.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

lemma eLpNorm_two_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] (F : α → E)
    (μ : Measure α) (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ z, ‖F z‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := μ) (p := 2) two_ne_zero hF
  simpa [ENNReal.rpow_two] using h

lemma lintegral_wmeas {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) (G : (Fin n → ℂ) → ℝ≥0∞) :
    ∫⁻ z, G z ∂(wmeas Ω w) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-w z)) * G z ∂(volume.restrict Ω) :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_wdens hΩ hw)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) G

lemma eLpNorm_sq_eq_lintegral (F : (Fin n → ℂ) → ℂ) (μ : Measure (Fin n → ℂ))
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂μ := by
  rw [eLpNorm_two_sq F μ hF]
  congr 1; funext z
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma tendsto_zero_of_sq_le {l : Filter ℕ} {a D : ℕ → ℝ≥0∞} (h : ∀ m, a m ^ 2 ≤ D m)
    (hD : Tendsto D l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  have hup : Tendsto (fun m => D m ^ ((2 : ℕ)⁻¹ : ℝ)) l (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ)⁻¹ : ℝ))).tendsto 0).comp hD
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => zero_le) fun m => ?_
  calc a m = (a m ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) := (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
    _ ≤ D m ^ ((2 : ℕ)⁻¹ : ℝ) := ENNReal.rpow_le_rpow (h m) (by norm_num)

lemma norm_sum_mul_sq_le (a b : Fin n → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp_rw [norm_mul]))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖) (fun j => ‖b j‖)
  have h0 : 0 ≤ ‖∑ j, a j * b j‖ := norm_nonneg _
  nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    mul_nonneg (norm_nonneg (a j)) (norm_nonneg (b j))]

lemma tendsto_eLpNorm_of_tendsto_sub' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {l : Filter ι} {F : ι → α → E} {G : α → E}
    (hF : ∀ᶠ t in l, AEStronglyMeasurable (F t) μ) (hG : AEStronglyMeasurable G μ)
    (hGfin : eLpNorm G 2 μ ≠ ⊤)
    (h : Tendsto (fun t => eLpNorm (fun z => F t z - G z) 2 μ) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (F t) 2 μ) l (𝓝 (eLpNorm G 2 μ)) := by
  have hup : ∀ᶠ t in l, eLpNorm (F t) 2 μ ≤ eLpNorm G 2 μ + eLpNorm (fun z => F t z - G z) 2 μ := by
    filter_upwards [hF] with t _
    calc eLpNorm (F t) 2 μ = eLpNorm ((fun z => F t z - G z) + G) 2 μ := by
          congr 1; funext z; simp
      _ ≤ eLpNorm (fun z => F t z - G z) 2 μ + eLpNorm G 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ = _ := add_comm _ _
  have hlo : ∀ᶠ t in l, eLpNorm G 2 μ - eLpNorm (fun z => F t z - G z) 2 μ ≤ eLpNorm (F t) 2 μ := by
    filter_upwards [hF] with t _
    refine tsub_le_iff_right.2 ?_
    calc eLpNorm G 2 μ = eLpNorm (F t - (fun z => F t z - G z)) 2 μ := by
          congr 1; funext z; simp
      _ ≤ eLpNorm (F t) 2 μ + eLpNorm (fun z => F t z - G z) 2 μ :=
          eLpNorm_sub_le (by norm_num)
  have hA : Tendsto (fun t => eLpNorm G 2 μ + eLpNorm (fun z => F t z - G z) 2 μ) l
      (𝓝 (eLpNorm G 2 μ)) := by
    simpa using (tendsto_const_nhds (x := eLpNorm G 2 μ)).add h
  have hB : Tendsto (fun t => eLpNorm G 2 μ - eLpNorm (fun z => F t z - G z) 2 μ) l
      (𝓝 (eLpNorm G 2 μ)) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm G 2 μ)) h (Or.inl hGfin)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hA hlo hup

end L2

end StableAdams.EtaleHomotopyType
