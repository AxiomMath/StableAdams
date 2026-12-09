module

public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MollificationHolomorphic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MollificationRadius

@[expose] public section

/-!
# The Weyl lemma for `∂̄`

**`exists_holomorphic_of_weakHol`**: if `u` is weakly holomorphic on an open `Ω ⊆ ℂⁿ` (locally integrable,
with `∫ u ∂φ/∂z̄_j = 0` for all test functions `φ` supported in `Ω`), then there is `F` holomorphic
on `Ω` with `u = F` almost everywhere on `Ω`.

The function `F` is defined pointwise by a mollification `moll ε u z` with `ε` small relative to the
distance from `z` to the complement of `Ω`. It is well defined and holomorphic by `moll_consistent`
and `moll_holo`. Testing against a smooth `g`: `∫ g F = ∫ u (g ⋆ m̌_ε)` for all small `ε`, and
`g ⋆ m̌_ε → g` uniformly. Hence `∫ g (u - F) = 0`, and `u = F` a.e. by the fundamental lemma of the
calculus of variations.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Convolution

namespace StableAdams.EtaleHomotopyType

namespace SCV

open Artin (mulL)

variable {n : ℕ}

lemma cpoly_eq_closedBall {z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    cpoly z (fun _ => r) = closedBall z r := by
  ext w
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  simp [cpoly]

lemma exists_rad {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    ∃ r > 0, cpoly z (fun _ => 4 * r) ⊆ Ω := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  refine ⟨ρ / 8, by positivity, ?_⟩
  rw [cpoly_eq_closedBall (by positivity)]
  exact (closedBall_subset_ball (by linarith)).trans hball

/-- Two-step consistency: from the radius `R₁` at `z` to any small radius valid at `z`. -/
lemma moll_eq_of_small {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℂ) → ℂ} (hu : WeakHol Ω u)
    {z : Fin n → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hK₁ : cpoly z (fun _ => 4 * R₁) ⊆ Ω)
    (hR₂ : 0 < R₂) (hK₂ : cpoly z (fun _ => 4 * R₂) ⊆ Ω) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ R₂ / 2) :
    moll (R₁ / 4) u z = moll ε u z := by
  have hm : 0 < min R₁ R₂ := lt_min hR₁ hR₂
  have hz₁ : z ∈ ball z R₁ := mem_ball_self hR₁
  have hz₂ : z ∈ ball z R₂ := mem_ball_self hR₂
  rw [moll_consistent hu hR₁ hK₁ (by positivity) (by linarith) (by positivity : 0 < min R₁ R₂ / 4)
    (by linarith [min_le_left R₁ R₂]) hz₁,
    moll_consistent hu hR₂ hK₂ (by positivity : 0 < min R₁ R₂ / 4)
      (by linarith [min_le_right R₁ R₂]) hε hε' hz₂]

/-- **The Weyl lemma for `∂̄`.** -/
theorem exists_holomorphic_of_weakHol {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {u : (Fin n → ℂ) → ℂ} (hu : WeakHol Ω u) :
    ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ᵐ z ∂volume, z ∈ Ω → u z = F z := by
  classical
  have hrad : ∀ z ∈ Ω, ∃ r > 0, cpoly z (fun _ => 4 * r) ⊆ Ω := fun z hz => exists_rad hΩ hz
  choose! rad hrad0 hradK using hrad
  set F : (Fin n → ℂ) → ℂ := fun z => moll (rad z / 4) u z
  -- local identification
  have hloc : ∀ z₀ ∈ Ω, ∀ z ∈ ball z₀ (rad z₀), F z = moll (rad z₀ / 4) u z := by
    intro z₀ hz₀ z hz
    have hzΩ : z ∈ Ω := hradK z₀ hz₀ (by
      rw [cpoly_eq_closedBall (by linarith [hrad0 z₀ hz₀])]
      exact ball_subset_closedBall (ball_subset_ball (by linarith [hrad0 z₀ hz₀]) hz))
    have hrz : 0 < rad z := hrad0 z hzΩ
    have hrz₀ : 0 < rad z₀ := hrad0 z₀ hz₀
    have hm : 0 < min (rad z) (rad z₀) := lt_min hrz hrz₀
    have hm1 := min_le_left (rad z) (rad z₀)
    have hm2 := min_le_right (rad z) (rad z₀)
    change moll (rad z / 4) u z = _
    have h1 : moll (rad z / 4) u z = moll (min (rad z) (rad z₀) / 4) u z :=
      moll_eq_of_small hu hrz (hradK z hzΩ) hrz (hradK z hzΩ)
        (ε := min (rad z) (rad z₀) / 4) (by positivity) (by linarith)
    rw [h1, moll_consistent hu hrz₀ (hradK z₀ hz₀) (ε := min (rad z) (rad z₀) / 4)
      (δ := rad z₀ / 4) (by positivity) (by linarith) (by linarith) (by linarith) hz]
  have hhol : DifferentiableOn ℂ F Ω := by
    intro z₀ hz₀
    have hr := hrad0 z₀ hz₀
    obtain ⟨-, hh⟩ := moll_holo hu hr (hradK z₀ hz₀) (ε := rad z₀ / 4) (by positivity) (by linarith)
    have hd : DifferentiableAt ℂ (moll (rad z₀ / 4) u) z₀ :=
      (hh z₀ (mem_ball_self (by linarith))).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact hloc z₀ hz₀ z hz
  refine ⟨F, hhol, ?_⟩
  have hloc' : LocallyIntegrableOn (fun z => u z - F z) Ω :=
    hu.1.sub (hhol.continuousOn.locallyIntegrableOn hΩ.measurableSet)
  have key : ∀ g : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
      ∫ x, g x • (u x - F x) = 0 := by
    intro g hg hgc hgΩ
    have hK'c : IsCompact (tsupport g) := hgc
    obtain ⟨δ₀, hδ₀, hthick⟩ := hK'c.exists_cthickening_subset_open hΩ hgΩ
    set K := cthickening δ₀ (tsupport g)
    have hKc : IsCompact K := hK'c.cthickening
    have hKu : Integrable (K.indicator u) :=
      (hu.1.integrableOn_compact_subset hthick hKc).integrable_indicator
        isClosed_cthickening.measurableSet
    set ρ := δ₀ / 8
    have hρ : 0 < ρ := by positivity
    have hρK : ∀ z ∈ tsupport g, cpoly z (fun _ => 4 * ρ) ⊆ Ω := by
      intro z hz
      rw [cpoly_eq_closedBall (by positivity)]
      exact ((closedBall_subset_closedBall (by simp only [ρ]; linarith)).trans
        (closedBall_subset_cthickening hz δ₀)).trans hthick
    have hgi : Integrable fun z => (g z : ℂ) :=
      (Complex.continuous_ofReal.comp hg.continuous).integrable_of_hasCompactSupport
        (hgc.comp_left Complex.ofReal_zero)
    obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hg.continuous
    -- for small `ε`, `g • F` is `g • (K u ⋆ molC ε)`
    have hFε : ∀ ε, 0 < ε → ε ≤ ρ / 2 → ∀ z,
        (g z : ℂ) * F z = (g z : ℂ) * (K.indicator u ⋆[mulL, volume] molC ε) z := by
      intro ε hε hε' z
      by_cases hz : z ∈ tsupport g
      · have hzΩ := hgΩ hz
        have h1 : F z = moll ε u z :=
          moll_eq_of_small hu (hrad0 z hzΩ) (hradK z hzΩ) hρ (hρK z hz) hε hε'
        have hsub : cpoly z (fun _ => ε) ⊆ K := by
          rw [cpoly_eq_closedBall hε.le]
          exact (closedBall_subset_closedBall (by simp only [ρ] at hε'; linarith)).trans
            (closedBall_subset_cthickening hz δ₀)
        rw [h1, moll_eq_conv u hε hsub]
      · rw [image_eq_zero_of_notMem_tsupport hz]; simp
    -- `∫ g u = ∫ K u · g`
    have hgu : ∫ x, (g x : ℂ) * u x = ∫ t, K.indicator u t * (g t : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ K
      · simp only [indicator_of_mem ht]; ring
      · have htg : t ∉ tsupport g := fun h => ht (self_subset_cthickening _ h)
        simp [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport htg]
    -- the uniform estimate
    have hest : ∀ η > 0, ‖(∫ x, (g x : ℂ) * u x) - ∫ x, (g x : ℂ) * F x‖ ≤
        η * ∫ t, ‖K.indicator u t‖ := by
      intro η hη
      obtain ⟨ε₀, hε₀, hunif⟩ := Metric.uniformContinuous_iff.1
        (hgc.uniformContinuous_of_continuous hg.continuous) η hη
      set ε := min (ρ / 2) (ε₀ / 2)
      have hε : 0 < ε := lt_min (by positivity) (by positivity)
      have hε' : ε ≤ ρ / 2 := min_le_left _ _
      have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨Cm, hCm⟩ := (hasCompactSupport_molC (n := n) hε).exists_bound_of_continuous
        (contDiff_molC ε).continuous
      have hmolint : ∀ t : Fin n → ℂ, Integrable fun z => molC ε (z - t) := fun t =>
        ((contDiff_molC (n := n) ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_molC hε)).comp_sub_right t
      -- Fubini
      have hint : Integrable (uncurry fun (z t : Fin n → ℂ) =>
          (g z : ℂ) * (K.indicator u t * molC ε (z - t))) (volume.prod volume) := by
        have hb : Integrable (fun p : (Fin n → ℂ) × (Fin n → ℂ) =>
            (Cm * ‖(g p.1 : ℂ)‖) * ‖K.indicator u p.2‖) (volume.prod volume) :=
          Integrable.mul_prod (hgi.norm.const_mul Cm) hKu.norm
        refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
        · have hm1 : AEStronglyMeasurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) => K.indicator u p.2)
              (volume.prod volume) :=
            hKu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          have hm2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => molC ε (p.1 - p.2) :=
            (contDiff_molC ε).continuous.comp (by fun_prop)
          have hm0 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => (g p.1 : ℂ) :=
            (Complex.continuous_ofReal.comp hg.continuous).comp continuous_fst
          exact hm0.aestronglyMeasurable.mul (hm1.mul hm2.aestronglyMeasurable)
        · change ‖(g p.1 : ℂ) * (K.indicator u p.2 * molC ε (p.1 - p.2))‖ ≤ _
          rw [norm_mul, norm_mul]
          have := hCm (p.1 - p.2)
          calc ‖(g p.1 : ℂ)‖ * (‖K.indicator u p.2‖ * ‖molC ε (p.1 - p.2)‖)
              ≤ ‖(g p.1 : ℂ)‖ * (‖K.indicator u p.2‖ * Cm) := by gcongr
            _ = Cm * ‖(g p.1 : ℂ)‖ * ‖K.indicator u p.2‖ := by ring
      set gε : (Fin n → ℂ) → ℂ := fun t => ∫ z, (g z : ℂ) * molC ε (z - t)
      have hgF : ∫ x, (g x : ℂ) * F x = ∫ t, K.indicator u t * gε t := by
        simp_rw [hFε ε hε hε', convolution_def]
        simp only [mulL, ContinuousLinearMap.mul_apply']
        simp_rw [← integral_const_mul]
        rw [integral_integral_swap hint]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [gε]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        ring
      -- `gε` is uniformly close to `g`
      have hclose : ∀ t, ‖gε t - (g t : ℂ)‖ ≤ η := by
        intro t
        have h1 : ∫ z, molC ε (z - t) = 1 := by
          rw [integral_sub_right_eq_self (fun z => molC ε z) t]
          simp only [molC]
          rw [integral_complex_ofReal, integral_molN hε, Complex.ofReal_one]
        have h2 : ∫ z, ((g z : ℂ) - g t) * molC ε (z - t) = gε t - (g t : ℂ) := by
          simp_rw [sub_mul]
          rw [integral_sub, integral_const_mul, h1, mul_one]
          · exact ((hmolint t).bdd_mul (c := Cg)
              (Complex.continuous_ofReal.comp hg.continuous).aestronglyMeasurable
              (Eventually.of_forall fun z => by simpa using hCg z))
          · exact (hmolint t).const_mul _
        rw [← h2]
        calc ‖∫ z, ((g z : ℂ) - g t) * molC ε (z - t)‖ ≤ ∫ z, η * molN ε (z - t) := by
              refine norm_integral_le_of_norm_le
                (((integrable_molN (n := n) hε).comp_sub_right t).const_mul η)
                (Eventually.of_forall fun z => ?_)
              rw [norm_mul]
              simp only [molC, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (molN_nonneg ε _)]
              by_cases hz : z - t ∈ cpoly 0 (fun _ => ε)
              · refine mul_le_mul_of_nonneg_right ?_ (molN_nonneg ε _)
                have hd : dist z t < ε₀ := by
                  rw [dist_eq_norm]
                  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_) hεε₀
                  simpa using hz i
                have := hunif hd
                rw [Real.dist_eq] at this
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                exact this.le
              · have h0 : molN ε (z - t) = 0 := by
                  have := molC_eq_zero_of_notMem hε hz
                  simpa [molC] using this
                rw [h0]; simp
          _ = η := by
              rw [integral_const_mul, integral_sub_right_eq_self (fun z => molN ε z) t,
                integral_molN hε, mul_one]
      -- conclude
      have hgεi : Integrable fun t => K.indicator u t * gε t := by
        refine (hKu.bdd_mul (c := η + Cg) ?_ (Eventually.of_forall fun t => ?_)).congr
          (Eventually.of_forall fun t => mul_comm _ _)
        · have hc : Continuous gε := by
            have := (hgc.comp_left Complex.ofReal_zero).continuous_convolution_left
              (L := mulL) (Complex.continuous_ofReal.comp hg.continuous)
              (g := fun w => molC ε (-w)) (((contDiff_molC (n := n) ε).continuous.comp
                continuous_neg).locallyIntegrable (μ := volume))
            refine this.congr fun t => ?_
            simp only [gε, convolution_def, mulL, ContinuousLinearMap.mul_apply']
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            simp only [neg_sub, Function.comp_apply]
          exact hc.aestronglyMeasurable
        · have := hclose t
          have hgt : ‖(g t : ℂ)‖ ≤ Cg := by simpa using hCg t
          calc ‖gε t‖ = ‖(gε t - g t) + g t‖ := by ring_nf
            _ ≤ ‖gε t - g t‖ + ‖(g t : ℂ)‖ := norm_add_le _ _
            _ ≤ η + Cg := add_le_add this hgt
      have hgi2 : Integrable fun t => K.indicator u t * (g t : ℂ) :=
        (hKu.bdd_mul (c := Cg) (Complex.continuous_ofReal.comp hg.continuous).aestronglyMeasurable
          (Eventually.of_forall fun t => by simpa using hCg t)).congr
          (Eventually.of_forall fun t => mul_comm _ _)
      rw [hgu, hgF, ← integral_sub hgi2 hgεi]
      calc ‖∫ t, (K.indicator u t * (g t : ℂ) - K.indicator u t * gε t)‖
          ≤ ∫ t, η * ‖K.indicator u t‖ := by
            refine norm_integral_le_of_norm_le (hKu.norm.const_mul η)
              (Eventually.of_forall fun t => ?_)
            rw [← mul_sub, norm_mul, norm_sub_rev, mul_comm]
            exact mul_le_mul_of_nonneg_right (hclose t) (norm_nonneg _)
        _ = η * ∫ t, ‖K.indicator u t‖ := integral_const_mul _ _
    -- `g • F` and `g • u` are integrable
    have hi1 : Integrable fun x => (g x : ℂ) * u x := by
      have hgi2 : Integrable fun t => K.indicator u t * (g t : ℂ) :=
        (hKu.bdd_mul (c := Cg) (Complex.continuous_ofReal.comp hg.continuous).aestronglyMeasurable
          (Eventually.of_forall fun t => by simpa using hCg t)).congr
          (Eventually.of_forall fun t => mul_comm _ _)
      refine hgi2.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ K
      · simp only [indicator_of_mem ht]; ring
      · have htg : t ∉ tsupport g := fun h => ht (self_subset_cthickening _ h)
        simp [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport htg]
    have hi2 : Integrable fun x => (g x : ℂ) * F x := by
      have hρ2 : 0 < ρ / 2 := by positivity
      have hc : Continuous fun x => (g x : ℂ) * (K.indicator u ⋆[mulL, volume] molC (ρ / 2)) x :=
        (Complex.continuous_ofReal.comp hg.continuous).mul
          ((hasCompactSupport_molC hρ2).contDiff_convolution_right mulL hKu.locallyIntegrable
            (contDiff_molC (ρ / 2))).continuous
      have hcs : HasCompactSupport fun x => (g x : ℂ) * (K.indicator u ⋆[mulL, volume] molC (ρ / 2)) x :=
        (hgc.comp_left Complex.ofReal_zero).mul_right
      refine (hc.integrable_of_hasCompactSupport hcs).congr (Eventually.of_forall fun x => ?_)
      exact (hFε (ρ / 2) hρ2 le_rfl x).symm
    have hsplit : ∫ x, g x • (u x - F x) = (∫ x, (g x : ℂ) * u x) - ∫ x, (g x : ℂ) * F x := by
      simp_rw [Complex.real_smul, mul_sub]
      exact integral_sub hi1 hi2
    rw [hsplit]
    set A := (∫ x, (g x : ℂ) * u x) - ∫ x, (g x : ℂ) * F x
    set c := ∫ t, ‖K.indicator u t‖
    have hc0 : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
    by_contra hA
    have hpos : 0 < ‖A‖ := norm_pos_iff.2 hA
    have := hest (‖A‖ / (c + 1)) (by positivity)
    have h1 : ‖A‖ / (c + 1) * c < ‖A‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc' key
  filter_upwards [hae] with z hz hzΩ
  exact sub_eq_zero.1 (hz hzΩ)

end SCV

end StableAdams.EtaleHomotopyType
