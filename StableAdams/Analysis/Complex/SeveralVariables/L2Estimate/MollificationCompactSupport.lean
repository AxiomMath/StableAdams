module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.WeightedMeasure
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjoint

@[expose] public section

/-!
# The mollification step of the density argument

For forms supported in a compact `L ⊆ Ω`:

* `moll_eq_zero_of_not_cthickening`: `moll ε b` vanishes off the `ε`-thickening of `L`.
* `isTestOn_moll`: for `ε` small, `moll ε b` is a test function in `Ω`.
* `dbar_comb_moll_of_weak`: if `∂̄_j b_k - ∂̄_k b_j = c` weakly, then
  `∂̄_j (moll ε b_k) - ∂̄_k (moll ε b_j) = moll ε c`.
* `tendsto_moll_wmeas`: `moll ε F → F` in `L²(Ω, e^{-w})` for compactly supported `F ∈ L²`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal ComplexConjugate Convolution

namespace StableAdams.EtaleHomotopyType

namespace L2

open SCV
open Artin (mulL)

variable {n : ℕ}

lemma integrable_locInt_mul {f g : (Fin n → ℂ) → ℂ} (hf : LocallyIntegrable f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable fun t => f t * g t := by
  have hs : IsCompact (tsupport g) := hgc
  have h1 : IntegrableOn (fun t => f t * g t) (tsupport g) :=
    (hf.integrableOn_isCompact hs).mul_continuousOn hg.continuousOn hs
  refine (integrableOn_iff_integrable_of_support_subset fun t ht => ?_).1 h1
  exact subset_tsupport g fun h0 => ht (by simp [h0])

lemma moll_eq_zero_of_not_cthickening {F : (Fin n → ℂ) → ℂ} {L : Set (Fin n → ℂ)}
    (hFL : ∀ z ∉ L, F z = 0) {ε : ℝ} (hε : 0 < ε) {z : Fin n → ℂ}
    (hz : z ∉ cthickening ε L) : moll ε F z = 0 := by
  have : ∀ t, F t * molC ε (z - t) = 0 := by
    intro t
    by_cases ht : t ∈ L
    · have hzt : ¬ (z - t ∈ cpoly 0 (fun _ => ε)) := by
        intro hmem
        apply hz
        refine mem_cthickening_of_dist_le z t ε _ ht ?_
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
        have := hmem i
        simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at this
        rw [Pi.sub_apply]; exact this
      rw [molC_eq_zero_of_notMem hε hzt, mul_zero]
    · rw [hFL t ht, zero_mul]
  simp only [moll, this, integral_zero]

lemma contDiff_moll {F : (Fin n → ℂ) → ℂ} (hF : LocallyIntegrable F) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (moll ε F) := by
  have := (hasCompactSupport_molC (n := n) hε).contDiff_convolution_right (L := mulL) hF
    (contDiff_molC ε)
  have e : moll ε F = (F ⋆[mulL, volume] molC ε) := funext fun z => moll_eq_conv' F ε z
  rw [e]; exact this

/-- **Mollified compactly supported functions are test functions.** -/
lemma isTestOn_moll {Ω : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} (hF : LocallyIntegrable F)
    {L : Set (Fin n → ℂ)} (hL : IsCompact L) (hFL : ∀ z ∉ L, F z = 0) {δ : ℝ}
    (hδΩ : cthickening δ L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    IsTestOn Ω (moll ε F) := by
  have hsub : tsupport (moll ε F) ⊆ cthickening ε L :=
    closure_minimal (fun z hz => by_contra fun h => hz (moll_eq_zero_of_not_cthickening hFL hε h))
      isClosed_cthickening
  exact ⟨⟨contDiff_moll hF hε, hL.cthickening.of_isClosed_subset (isClosed_tsupport _) hsub⟩,
    hsub.trans ((cthickening_mono hεδ L).trans hδΩ)⟩

/-- **The antisymmetric `∂̄` commutes with mollification.** -/
theorem dbar_comb_moll_of_weak {j k : Fin n} {bj bk c : (Fin n → ℂ) → ℂ}
    (hj : LocallyIntegrable bj) (hk : LocallyIntegrable bk)
    (hweak : ∀ u, IsTest u → ∫ z, (bk z * SCV.dbarJ j u z - bj z * SCV.dbarJ k u z) =
      -∫ z, c z * u z) {ε : ℝ} (hε : 0 < ε) (z : Fin n → ℂ) :
    SCV.dbarJ j (moll ε bk) z - SCV.dbarJ k (moll ε bj) z = moll ε c z := by
  have hek : moll ε bk = (bk ⋆[mulL, volume] molC ε) := funext fun z => moll_eq_conv' bk ε z
  have hej : moll ε bj = (bj ⋆[mulL, volume] molC ε) := funext fun z => moll_eq_conv' bj ε z
  rw [hek, hej, dbarJ_conv hk hε j z, dbarJ_conv hj hε k z]
  have hu := isTest_reflect (n := n) hε z
  have h := hweak _ hu
  have hd : ∀ i : Fin n, Continuous fun t => SCV.dbarJ i (fun s => molC ε (z - s)) t := fun i =>
    (contDiff_dbarJ' hu.1 i).continuous
  have hds : ∀ i : Fin n, HasCompactSupport fun t => SCV.dbarJ i (fun s => molC ε (z - s)) t :=
    fun i => (Nice.dbarJ hu i).2
  have hi1 := integrable_locInt_mul hk (hd j) (hds j)
  have hi2 := integrable_locInt_mul hj (hd k) (hds k)
  rw [integral_sub hi1 hi2] at h
  have e1 : ∫ t, bk t * SCV.dbarJ j (molC ε) (z - t) =
      -∫ t, bk t * SCV.dbarJ j (fun s => molC ε (z - s)) t := by
    rw [← integral_neg]; congr 1; funext t; rw [dbarJ_reflect]; ring
  have e2 : ∫ t, bj t * SCV.dbarJ k (molC ε) (z - t) =
      -∫ t, bj t * SCV.dbarJ k (fun s => molC ε (z - s)) t := by
    rw [← integral_neg]; congr 1; funext t; rw [dbarJ_reflect]; ring
  rw [e1, e2]
  have : moll ε c z = ∫ t, c t * (fun s => molC ε (z - s)) t := rfl
  rw [this]
  linear_combination -h

end L2

end StableAdams.EtaleHomotopyType
