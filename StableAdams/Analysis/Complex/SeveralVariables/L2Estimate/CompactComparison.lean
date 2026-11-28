module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Comparing weighted and unweighted `L²` on compact subsets

For a compact `L ⊆ Ω` and a weight `w` continuous on `Ω`, the density `e^{-w}` is bounded above and
below by positive constants on `L`. Hence (`wmeas_restrict_le`, `volume_restrict_le`)
`(wmeas Ω w)|_L ≤ C • vol` and `vol|_L ≤ C' • wmeas Ω w`. As a consequence, for functions supported
in `L`:

* `eLpNorm_wmeas_le`: `‖F‖_{L²(e^{-w})} ≤ C ‖F‖_{L²}`;
* `memLp_volume_of_wmeas`: weighted `L²` implies unweighted `L²`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal

namespace StableAdams.EtaleHomotopyType

namespace L2

variable {n : ℕ}

lemma exists_wdens_bounds {Ω : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z ∈ L, c ≤ Real.exp (-w z) ∧ Real.exp (-w z) ≤ C := by
  rcases L.eq_empty_or_nonempty with h | h
  · exact ⟨1, 1, one_pos, by simp [h]⟩
  have hc : ContinuousOn (fun z => Real.exp (-w z)) L :=
    (Real.continuous_exp.comp_continuousOn (hw.mono hLΩ).neg)
  obtain ⟨zmin, hzmin, hmin⟩ := hL.exists_isMinOn h hc
  obtain ⟨zmax, hzmax, hmax⟩ := hL.exists_isMaxOn h hc
  exact ⟨_, _, Real.exp_pos _, fun z hz => ⟨hmin hz, hmax hz⟩⟩

lemma wmeas_restrict_le {Ω : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → ℝ} {L : Set (Fin n → ℂ)}
    (hLm : MeasurableSet L) {C : ℝ} (hC : ∀ z ∈ L, Real.exp (-w z) ≤ C) :
    (wmeas Ω w).restrict L ≤ ENNReal.ofReal C • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, wmeas, withDensity_apply _ (hs.inter hLm),
    Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ z in s ∩ L, ENNReal.ofReal (Real.exp (-w z)) ∂(volume.restrict Ω)
      ≤ ∫⁻ _ in s ∩ L, ENNReal.ofReal C ∂(volume.restrict Ω) :=
        setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (hC z hz.2)
    _ = ENNReal.ofReal C * (volume.restrict Ω) (s ∩ L) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal C * volume s := by
        refine mul_le_mul_of_nonneg_left ?_ (zero_le)
        calc (volume.restrict Ω) (s ∩ L) ≤ volume (s ∩ L) := Measure.restrict_le_self _
          _ ≤ volume s := measure_mono inter_subset_left

lemma volume_restrict_le {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) {L : Set (Fin n → ℂ)} (hLm : MeasurableSet L) (hLΩ : L ⊆ Ω) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ z ∈ L, c ≤ Real.exp (-w z)) :
    volume.restrict L ≤ ENNReal.ofReal c⁻¹ • wmeas Ω w := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul, wmeas,
    withDensity_apply _ hs]
  have h1 : volume (s ∩ L) = ENNReal.ofReal c⁻¹ * ∫⁻ _ in s ∩ L, ENNReal.ofReal c := by
    rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le),
      inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one, one_mul]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  calc ∫⁻ _ in s ∩ L, ENNReal.ofReal c
      ≤ ∫⁻ z in s ∩ L, ENNReal.ofReal (Real.exp (-w z)) :=
        setLIntegral_mono' (hs.inter hLm) fun z hz => ENNReal.ofReal_le_ofReal (hc z hz.2)
    _ = ∫⁻ z in s ∩ L, ENNReal.ofReal (Real.exp (-w z)) ∂(volume.restrict Ω) := by
        rw [Measure.restrict_restrict (hs.inter hLm), inter_eq_left.2
          (inter_subset_right.trans hLΩ)]
    _ ≤ ∫⁻ z in s, ENNReal.ofReal (Real.exp (-w z)) ∂(volume.restrict Ω) :=
        lintegral_mono_set inter_subset_left

/-- **Weighted `L²` norms are controlled by unweighted ones on compact sets.** -/
lemma eLpNorm_wmeas_le {Ω : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {E : Type*} [NormedAddCommGroup E] (F : (Fin n → ℂ) → E),
      (∀ z ∉ L, F z = 0) → eLpNorm F 2 (wmeas Ω w) ≤ C * eLpNorm F 2 volume := by
  obtain ⟨C, c, -, hb⟩ := exists_wdens_bounds hw hL hLΩ
  refine ⟨ENNReal.ofReal C ^ (2 : ℝ≥0∞).toReal⁻¹, ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top, fun F hF => ?_⟩
  have hsupp : F.support ⊆ L := fun z hz => by_contra fun h => hz (hF z h)
  have hres : eLpNorm F 2 ((wmeas Ω w).restrict L) = eLpNorm F 2 (wmeas Ω w) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hL.isClosed.measurableSet.nullMeasurableSet,
      indicator_eq_self.2 hsupp]
  rw [← hres]
  refine (eLpNorm_mono_measure F (wmeas_restrict_le hL.isClosed.measurableSet
    fun z hz => (hb z hz).2)).trans ?_
  refine (eLpNorm_smul_measure_le _ F 2 volume).trans ?_
  rw [smul_eq_mul]
  norm_num

/-- **Weighted `L²` implies unweighted `L²` on compact sets.** -/
lemma memLp_volume_of_wmeas {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    {E : Type*} [NormedAddCommGroup E] {F : (Fin n → ℂ) → E} (hF : MemLp F 2 (wmeas Ω w))
    (hFL : ∀ z ∉ L, F z = 0) : MemLp F 2 volume := by
  obtain ⟨C, c, hc0, hb⟩ := exists_wdens_bounds hw hL hLΩ
  have hsupp : F.support ⊆ L := fun z hz => by_contra fun h => hz (hFL z h)
  have hle := volume_restrict_le hΩ hw hL.isClosed.measurableSet hLΩ hc0 fun z hz => (hb z hz).1
  have h1 : MemLp F 2 (volume.restrict L) :=
    (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  rw [← indicator_eq_self.2 hsupp]
  exact (memLp_indicator_iff_restrict hL.isClosed.measurableSet.nullMeasurableSet).2 h1

end L2

end StableAdams.EtaleHomotopyType
