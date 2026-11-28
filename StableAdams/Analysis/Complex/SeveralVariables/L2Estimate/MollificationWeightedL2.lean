module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.CompactComparison
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationL2
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationCompactSupport

@[expose] public section

/-!
# Limits in weighted `L²`

`tendsto_moll_wmeas`: mollifications of compactly supported `L²` functions converge in
`L²(Ω, e^{-w})`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV

variable {n : ℕ}

/-- **Mollifications converge in weighted `L²`.** -/
theorem tendsto_moll_wmeas {Ω : Set (Fin n → ℂ)} {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω)
    {L : Set (Fin n → ℂ)} (hL : IsCompact L) {δ : ℝ} (hδ : 0 < δ) (hδΩ : cthickening δ L ⊆ Ω)
    {F : (Fin n → ℂ) → ℂ} (hF : MemLp F 2 volume) (hFL : ∀ z ∉ L, F z = 0) :
    Tendsto (fun ε => eLpNorm (fun z => moll ε F z - F z) 2 (wmeas Ω w)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := eLpNorm_wmeas_le hw hL.cthickening hδΩ
  have h0 := ENNReal.Tendsto.const_mul (a := C) (tendsto_moll_L2 hF) (Or.inr hC)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  refine hCb _ fun z hz => ?_
  have h1 : moll ε F z = 0 := moll_eq_zero_of_not_cthickening hFL hε.1
    fun h => hz ((cthickening_mono hε.2.le L) h)
  have h2 : F z = 0 := hFL z fun h => hz (self_subset_cthickening _ h)
  simp [h1, h2]

end L2

end StableAdams.EtaleHomotopyType
