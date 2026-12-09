module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Smooth cutoffs and localization of weights

* `exists_cutoff`: for a compact `K` inside an open `Ω ⊆ ℂⁿ`, there is a smooth `χ : ℂⁿ → [0,1]`,
  compactly supported in `Ω`, equal to `1` on a neighbourhood of `K`.
* `exists_global_weight`: a real function smooth on `Ω` agrees, on a neighbourhood of `K`, with a
  function smooth on all of `ℂⁿ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff Manifold

namespace StableAdams.EtaleHomotopyType

namespace L2

variable {n : ℕ}

/-- **Smooth cutoffs.** -/
theorem exists_cutoff {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set t := cthickening δ K
  have htc : IsCompact t := hK.cthickening
  have hint : K ⊆ interior t := by
    refine (self_subset_thickening hδ K).trans ?_
    exact interior_maximal (thickening_subset_cthickening δ K) isOpen_thickening
  obtain ⟨f, h1, h0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Fin n → ℂ)) (n := (⊤ : ℕ∞)) hK.isClosed hint
  have hsupp : tsupport f ⊆ t :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) htc.isClosed
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, htc.of_isClosed_subset (isClosed_tsupport _)
    hsupp, hsupp.trans hthick, h1, hf⟩

/-- Smooth on `Ω` times smooth compactly supported in `Ω` is smooth (real version). -/
lemma contDiff_mul_of_tsupport_real {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    {F G : (Fin n → ℂ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (hG : ContDiff ℝ ∞ G)
    (hs : tsupport G ⊆ Ω) : ContDiff ℝ ∞ fun z => G z * F z := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · exact hG.contDiffAt.mul (hF.contDiffAt (hΩ.mem_nhds hx))
  · have hx' : x ∉ tsupport G := fun h => hx (hs h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
    simp [hy]

/-- **Globalizing a weight near a compact set.** -/
theorem exists_global_weight {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ φ' : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ φ' ∧ ∃ V : Set (Fin n → ℂ), IsOpen V ∧ K ⊆ V ∧
      ∀ z ∈ V, φ' z = φ z := by
  obtain ⟨χ, hχ, -, hχΩ, hχ1, -⟩ := exists_cutoff hΩ hK hKΩ
  obtain ⟨V, hVo, hKV, hV⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨fun z => χ z * φ z, contDiff_mul_of_tsupport_real hΩ hφ hχ hχΩ, V, hVo, hKV,
    fun z hz => ?_⟩
  simp [show χ z = 1 from hV hz]

end L2

end StableAdams.EtaleHomotopyType
