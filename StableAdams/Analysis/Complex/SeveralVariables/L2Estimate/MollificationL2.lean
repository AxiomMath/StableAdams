module

public import StableAdams.Analysis.Complex.SeveralVariables.WeylLemma.MollificationHolomorphic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Mollifications converge in `L²`

With the product mollifier `molN ε`, `moll ε h z = ∫ h(t) molN ε (z - t) dt`.

* `moll_uniform`: for continuous compactly supported `g`, `moll ε g → g` uniformly as `ε → 0`.
* `tendsto_moll_Cc`: for such `g`, `‖moll ε g - g‖₂ → 0`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

lemma integral_molC_sub (ε : ℝ) (hε : 0 < ε) (z : Fin n → ℂ) :
    ∫ t, molC ε (z - t) = 1 := by
  rw [integral_sub_left_eq_self (fun t => molC ε t) volume z]
  simp only [molC]
  rw [integral_complex_ofReal, integral_molN hε, Complex.ofReal_one]

lemma integrable_molC_sub {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) :
    Integrable fun t => molC ε (z - t) :=
  ((contDiff_molC (n := n) ε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_molC hε)).comp_sub_left z

/-- **Uniform approximation of continuous compactly supported functions.** -/
lemma moll_uniform {g : (Fin n → ℂ) → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ z, ‖moll ε g z - g z‖ ≤ η := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hg) η hη
  obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hg
  refine ⟨δ, hδ, fun ε hε hεδ z => ?_⟩
  have h1 : moll ε g z - g z = ∫ t, (g t - g z) * molC ε (z - t) := by
    simp_rw [sub_mul]
    rw [integral_sub, integral_const_mul, integral_molC_sub ε hε z, mul_one]
    · rfl
    · exact (integrable_molC_sub hε z).bdd_mul (c := Cg) hg.aestronglyMeasurable
        (Eventually.of_forall hCg)
    · exact (integrable_molC_sub hε z).const_mul _
  rw [h1]
  calc ‖∫ t, (g t - g z) * molC ε (z - t)‖ ≤ ∫ t, η * molN ε (z - t) := by
        refine norm_integral_le_of_norm_le
          (((integrable_molN (n := n) hε).comp_sub_left z).const_mul η)
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul]
        simp only [molC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (molN_nonneg ε _)]
        by_cases ht : z - t ∈ cpoly 0 (fun _ => ε)
        · refine mul_le_mul_of_nonneg_right ?_ (molN_nonneg ε _)
          have hd : dist t z < δ := by
            rw [dist_comm, dist_eq_norm]
            refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_) hεδ
            simpa using ht i
          have := hunif hd
          rw [dist_eq_norm] at this
          exact this.le
        · have h0 : molN ε (z - t) = 0 := by
            have := molC_eq_zero_of_notMem hε ht
            simpa [molC] using this
          rw [h0]; simp
    _ = η := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun t => molN ε t) volume z,
          integral_molN hε, mul_one]

lemma moll_eq_zero_of_far {g : (Fin n → ℂ) → ℂ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {z : Fin n → ℂ} (hz : z ∉ cthickening 1 (tsupport g)) : moll ε g z = 0 := by
  have : ∀ t, g t * molC ε (z - t) = 0 := by
    intro t
    by_cases ht : t ∈ tsupport g
    · have hzt : ¬ (z - t ∈ cpoly 0 (fun _ => ε)) := by
        intro hmem
        apply hz
        refine mem_cthickening_of_dist_le z t 1 _ ht ?_
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        have := hmem i
        simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at this
        rw [Pi.sub_apply]
        exact this.trans hε1
      rw [molC_eq_zero_of_notMem hε hzt, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  simp only [moll, this, integral_zero]

/-- **Mollifications of continuous compactly supported functions converge in `L²`.** -/
theorem tendsto_moll_Cc {g : (Fin n → ℂ) → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun ε => eLpNorm (fun z => moll ε g z - g z) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  set K₁ := cthickening 1 (tsupport g)
  have hK₁ : IsCompact K₁ := (hgc : IsCompact (tsupport g)).cthickening
  have hvol : volume K₁ < ∞ := hK₁.measure_lt_top
  have hB : Tendsto (fun η : ℝ => volume K₁ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η)
      (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := volume K₁ ^ (2 : ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
      (Or.inr (by
        refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol.ne))
    simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.1 (hB.eventually (gt_mem_nhds he))
  set η := δ / 2
  have hη : 0 < η := by positivity
  have hηe : volume K₁ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η < e :=
    hδe (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; simp only [η]; linarith)
  obtain ⟨ε₀, hε₀, hunif⟩ := moll_uniform hg hgc hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ one_pos)] with ε hε
  have hsupp : (fun z => moll ε g z - g z).support ⊆ K₁ := by
    intro z hz
    by_contra hzK
    apply hz
    have hzg : z ∉ tsupport g := fun h => hzK (self_subset_cthickening _ h)
    simp only [moll_eq_zero_of_far hε.1 ((hε.2.trans_le (min_le_right _ _)).le) hzK,
      image_eq_zero_of_notMem_tsupport hzg, sub_zero]
  have hm : AEStronglyMeasurable (fun z => moll ε g z - g z) volume := by
    have := (hasCompactSupport_molC (n := n) hε.1).continuous_convolution_right (L := Artin.mulL)
      (hg.locallyIntegrable (μ := volume)) (contDiff_molC ε).continuous
    exact ((this.congr fun z => by
      simp only [convolution_def, Artin.mulL, ContinuousLinearMap.mul_apply', moll]).sub
        hg).aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  refine (eLpNorm_le_of_ae_bound hm.restrict (Eventually.of_forall fun z =>
    hunif ε hε.1 (hε.2.trans_le (min_le_left _ _)) z)).trans ?_
  rw [Measure.restrict_apply_univ]
  exact hηe.le

section young

variable {h : (Fin n → ℂ) → ℂ}

lemma integrable_moll_integrand (hh : LocallyIntegrable h) {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) :
    Integrable fun t => h t * molC ε (z - t) :=
  (hasCompactSupport_molC (n := n) hε).convolutionExists_right (L := Artin.mulL) hh
    (contDiff_molC ε).continuous z

lemma continuous_moll (hh : LocallyIntegrable h) {ε : ℝ} (hε : 0 < ε) : Continuous (moll ε h) := by
  have := (hasCompactSupport_molC (n := n) hε).continuous_convolution_right (L := Artin.mulL) hh
    (contDiff_molC ε).continuous
  refine this.congr fun z => ?_
  simp only [convolution_def, Artin.mulL, ContinuousLinearMap.mul_apply', moll]

/-- Jensen's inequality for the mollifier. -/
lemma norm_moll_sq_le (hh : MemLp h 2 volume) {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) :
    ‖moll ε h z‖ ^ 2 ≤ ∫ t, ‖h t‖ ^ 2 * molN ε (z - t) := by
  set ρ : (Fin n → ℂ) → ℝ := fun t => molN ε (z - t)
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => molN_nonneg ε _
  have hρi : Integrable ρ := (integrable_molN (n := n) hε).comp_sub_left z
  have hρ1 : ∫ t, ρ t = 1 := by
    simp only [ρ]; rw [integral_sub_left_eq_self (fun t => molN ε t) volume z, integral_molN hε]
  obtain ⟨Cρ, hCρ⟩ := (hasCompactSupport_molN (n := n) hε).exists_bound_of_continuous
    (contDiff_molN ε).continuous
  have hsq : Integrable fun t => ‖h t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hI2 : Integrable fun t => ‖h t‖ ^ 2 * ρ t :=
    (hsq.bdd_mul (c := Cρ) ((contDiff_molN ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hCρ _)).congr (Eventually.of_forall fun t => mul_comm _ _)
  have hI1 : Integrable fun t => ‖h t‖ * ρ t := by
    refine (hI2.add hρi).mono' (hh.aestronglyMeasurable.norm.mul hρi.1)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (hρ0 t)]
    have hx : ‖h t‖ ≤ ‖h t‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖h t‖ - 1)]
    have := mul_le_mul_of_nonneg_right hx (hρ0 t)
    simp only [Pi.add_apply]
    linarith
  set A := ∫ t, ‖h t‖ * ρ t
  have hmA : ‖moll ε h z‖ ≤ A := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun t => norm_nonneg _) hI1 (Eventually.of_forall fun t => ?_))
    simp only [norm_mul, molC, Complex.norm_real, Real.norm_of_nonneg (molN_nonneg ε _), ρ, le_refl]
  have hJ : 0 ≤ ∫ t, (‖h t‖ - A) ^ 2 * ρ t :=
    integral_nonneg fun t => mul_nonneg (sq_nonneg _) (hρ0 t)
  have hexp : ∫ t, (‖h t‖ - A) ^ 2 * ρ t =
      (∫ t, ‖h t‖ ^ 2 * ρ t) - 2 * A * A + A ^ 2 * ∫ t, ρ t := by
    have e : (fun t => (‖h t‖ - A) ^ 2 * ρ t) = fun t =>
        (‖h t‖ ^ 2 * ρ t - (2 * A) * (‖h t‖ * ρ t)) + A ^ 2 * ρ t := by
      funext t; ring
    rw [e, integral_add (f := fun t => ‖h t‖ ^ 2 * ρ t - (2 * A) * (‖h t‖ * ρ t))
      (g := fun t => A ^ 2 * ρ t) (hI2.sub' (hI1.const_mul _)) (hρi.const_mul _),
      integral_sub (f := fun t => ‖h t‖ ^ 2 * ρ t) (g := fun t => (2 * A) * (‖h t‖ * ρ t))
        hI2 (hI1.const_mul _), integral_const_mul, integral_const_mul]
  rw [hexp, hρ1] at hJ
  have hA0 : 0 ≤ A := integral_nonneg fun t => mul_nonneg (norm_nonneg _) (hρ0 t)
  nlinarith [norm_nonneg (moll ε h z)]

/-- **Young's inequality for the mollifier.** -/
theorem memLp_moll_and_le (hh : MemLp h 2 volume) {ε : ℝ} (hε : 0 < ε) :
    MemLp (moll ε h) 2 volume ∧ ∫ z, ‖moll ε h z‖ ^ 2 ≤ ∫ t, ‖h t‖ ^ 2 := by
  have hloc : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  have hsq : Integrable fun t => ‖h t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  set G : (Fin n → ℂ) × (Fin n → ℂ) → ℝ := fun p => ‖h p.2‖ ^ 2 * molN ε (p.1 - p.2)
  have hGm : AEStronglyMeasurable G (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) => ‖h p.2‖ ^ 2)
        (volume.prod volume) :=
      (hsq.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => molN ε (p.1 - p.2) :=
      (contDiff_molN ε).continuous.comp (by fun_prop)
    exact h1.mul h2.aestronglyMeasurable
  have hGi : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff' hGm]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · show Integrable (fun x => ‖h t‖ ^ 2 * molN ε (x - t)) volume
      exact ((integrable_molN (n := n) hε).comp_sub_right t).const_mul _
    · refine hsq.congr (Eventually.of_forall fun t => ?_)
      simp only [G, norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (molN_nonneg ε _)]
      rw [integral_const_mul, integral_sub_right_eq_self (fun z => molN ε z) t, integral_molN hε,
        mul_one]
  have hint1 : Integrable fun z => ∫ t, G (z, t) := hGi.integral_prod_left
  have hsw : ∫ z, ∫ t, G (z, t) = ∫ t, ‖h t‖ ^ 2 := by
    rw [integral_integral_swap (f := fun z t => G (z, t)) hGi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [G]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => molN ε z) t, integral_molN hε,
      mul_one]
  have hcont := continuous_moll hloc hε
  have hb : ∀ z, ‖moll ε h z‖ ^ 2 ≤ ∫ t, G (z, t) := fun z => norm_moll_sq_le hh hε z
  have hsqm : Integrable fun z => ‖moll ε h z‖ ^ 2 :=
    hint1.mono' ((hcont.norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hsqm, ?_⟩
  rw [← hsw]
  exact integral_mono hsqm hint1 hb

lemma eLpNorm_moll_le (hh : MemLp h 2 volume) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (moll ε h) 2 volume ≤ eLpNorm h 2 volume := by
  obtain ⟨hm, hle⟩ := memLp_moll_and_le hh hε
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have e2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h1 : ∫ z, ‖moll ε h z‖ ^ (2 : ℝ≥0∞).toReal = ∫ z, ‖moll ε h z‖ ^ 2 := by
    congr 1; funext z; rw [e2, Real.rpow_two]
  have h2 : ∫ z, ‖h z‖ ^ (2 : ℝ≥0∞).toReal = ∫ z, ‖h z‖ ^ 2 := by
    congr 1; funext z; rw [e2, Real.rpow_two]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    hle (by norm_num))

lemma moll_sub (hh : LocallyIntegrable h) {g : (Fin n → ℂ) → ℂ} (hg : LocallyIntegrable g)
    {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) :
    moll ε (fun t => h t - g t) z = moll ε h z - moll ε g z := by
  simp only [moll]
  rw [← integral_sub (integrable_moll_integrand hh hε z) (integrable_moll_integrand hg hε z)]
  congr 1; funext t; ring

set_option maxHeartbeats 1000000 in
/-- **Mollifications converge in `L²`.** -/
theorem tendsto_moll_L2 (hh : MemLp h 2 volume) :
    Tendsto (fun ε => eLpNorm (fun z => moll ε h z - h z) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have he3 : e / 3 ≠ 0 := by
    simpa using (ENNReal.div_pos he.ne' (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)).ne'
  obtain ⟨g, hgc, hgd, hgcont, hgm⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) he3
  have hloc : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  have hgloc : LocallyIntegrable g := hgcont.locallyIntegrable
  have hdiff : MemLp (fun t => h t - g t) 2 volume := hh.sub hgm
  have hev := (ENNReal.tendsto_nhds_zero.1 (tendsto_moll_Cc hgcont hgc)) (e / 3)
    (by simpa using he3)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hεpos
  have hεpos' : 0 < ε := hεpos
  have hsplit : (fun z => moll ε h z - h z) =
      (fun z => moll ε (fun t => h t - g t) z) + (fun z => moll ε g z - g z) +
        (fun z => g z - h z) := by
    funext z
    simp only [Pi.add_apply]
    rw [moll_sub hloc hgloc hεpos' z]
    ring
  rw [hsplit]
  calc eLpNorm ((fun z => moll ε (fun t => h t - g t) z) + (fun z => moll ε g z - g z) +
        (fun z => g z - h z)) 2 volume
      ≤ eLpNorm (fun z => moll ε (fun t => h t - g t) z) 2 volume +
          eLpNorm (fun z => moll ε g z - g z) 2 volume + eLpNorm (fun z => g z - h z) 2 volume :=
        (eLpNorm_add_le (p := 2) (by norm_num)).trans
          (by gcongr; exact eLpNorm_add_le (p := 2) (by norm_num))
    _ ≤ e / 3 + e / 3 + e / 3 := by
        refine add_le_add (add_le_add ?_ hε) ?_
        · exact (eLpNorm_moll_le hdiff hεpos').trans hgd
        · have : (fun z => g z - h z) = -(h - g) := by funext z; simp
          rw [this, eLpNorm_neg]; exact hgd
    _ = e := ENNReal.add_thirds e

end young

end L2

end StableAdams.EtaleHomotopyType
