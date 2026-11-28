module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CutoffWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.LevelWeight
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus
import StableAdams.Analysis.InnerProductSpace.WeakLimit
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeakSolution

@[expose] public section

/-!
# Hörmander's existence theorem on a finite covering of a domain with an exhaustion

`hormander_X`: let `q : X → Ω` be a finite covering of an open `Ω ⊆ ℂⁿ`, let `s` be a smooth
strictly plurisubharmonic exhaustion of `Ω` (compact sublevel sets, `s_{jk̄} ≥ ε > 0`), and let
`φ₀` be smooth with `φ₀_{jk̄} ≥ e^{-γ}`. For every test function `h` on `X` there is
`u ∈ L²(X, e^{-φ₀∘q})` with
  `‖u‖²_{φ₀} ≤ 2 ∑ⱼ ∫ |∂̄ⱼ h|² e^{γ - φ₀}` and `∂̄u = ∂̄h` weakly.

The proof solves at each level `k` with weights `φ₀ + χ_k(s)` and `ψ_k` (`exists_level`), which
agree with `(φ₀, 0)` on `{s ≤ k}`, restricts the solutions to `{s∘q ≤ k}`, and takes a weak
limit (`exists_weak_limit`). This is Hörmander, *An introduction to complex analysis in several
variables*, proof of Theorem 4.2.2.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hfin in
/-- Weighted norms only see the weight where the function is nonzero. -/
lemma eLpNorm_wmeasX_congr {w₁ w₂ : (Fin n → ℂ) → ℝ} (hw₁ : ContinuousOn w₁ Ω)
    (hw₂ : ContinuousOn w₂ Ω) {F : X → ℂ} (hF : AEStronglyMeasurable F (muX hΩ hq hsurj hne))
    (h : ∀ y, F y ≠ 0 → w₁ (q y) = w₂ (q y)) :
    eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₁) = eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₂) := by
  suffices hsq : eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₁) ^ 2 =
      eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₂) ^ 2 by
    calc eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₁)
        = (eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₁) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) :=
          (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
      _ = (eLpNorm F 2 (wmeasX hΩ hq hsurj hne w₂) ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) := by rw [hsq]
      _ = _ := ENNReal.pow_rpow_inv_natCast two_ne_zero _
  rw [eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw₁ hF, eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw₂ hF]
  congr 1; funext z; congr 1; funext x
  by_cases hx : F x = 0
  · simp [hx]
  · rw [h x hx]

variable {s : (Fin n → ℂ) → ℝ} (hs : ContDiffOn ℝ ∞ s Ω)

include hΩ hs hq in
lemma exists_level_bound {F : X → ℂ} (hF : HasCompactSupport F) :
    ∃ k₀ : ℕ, ∀ y ∈ tsupport F, s (q y) ≤ k₀ := by
  obtain ⟨M, hM⟩ := (IsCompact.image (show IsCompact (tsupport F) from hF)
    (continuous_s_comp hΩ hs hq)).bddAbove
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge M
  exact ⟨k₀, fun y hy => (hM ⟨y, hy, rfl⟩).trans hk₀⟩

variable {φ₀ γ ε : (Fin n → ℂ) → ℝ}

set_option maxHeartbeats 6400000 in
include hΩ hq hfin hsurj hne hs in
/-- **Hörmander's `L²` existence theorem on a finite covering**, for `∂̄u = ∂̄h`. -/
theorem hormander_X (hsK : ∀ t : ℝ, IsCompact {z | z ∈ Ω ∧ s z ≤ t})
    (hε : ContinuousOn ε Ω) (hεpos : ∀ z ∈ Ω, 0 < ε z)
    (hlev : ∀ z ∈ Ω, ∀ t : Fin n → ℂ,
      ε z * ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ l, hessC s j l z * t j * conj (t l)).re)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ Ω) (hγ : ContinuousOn γ Ω)
    (hpos₀ : ∀ z ∈ Ω, ∀ t : Fin n → ℂ,
      Real.exp (-γ z) * ∑ j, ‖t j‖ ^ 2 ≤ (∑ j, ∑ l, hessC φ₀ j l z * t j * conj (t l)).re)
    {h : X → ℂ} (hh : NiceX hq h) :
    ∃ u : X → ℂ, MemLp u 2 (wmeasX hΩ hq hsurj hne φ₀) ∧
      (eLpNorm u 2 (wmeasX hΩ hq hsurj hne φ₀)).toReal ^ 2 ≤
        2 * ∑ j, (eLpNorm (dbarX hq j h) 2
          (wmeasX hΩ hq hsurj hne fun z => φ₀ z - γ z)).toReal ^ 2 ∧
      ∀ j G, NiceX hq G →
        ∫ z, pushF q (fun y => u y * dbarX hq j G y) z =
          -∫ z, pushF q (fun y => dbarX hq j h y * G y) z := by
  classical
  -- level weights
  choose c hc0 hcpos using fun k : ℕ =>
    exists_level hΩ hs hsK hε hεpos hlev hφ₀ hγ hpos₀ (φ₀ := φ₀) k
  set φk : ℕ → (Fin n → ℂ) → ℝ := fun k w => φ₀ w + chiC (c k) k (s w)
  have hφk : ∀ k, ContDiffOn ℝ ∞ (φk k) Ω := fun k =>
    hφ₀.add ((contDiff_chiC (c k) k).comp_contDiffOn hs)
  have hψk : ∀ k, ContDiffOn ℝ ∞ (psiK s k) Ω := fun k => contDiffOn_psiK hΩ hs k
  -- level solutions
  have hsol : ∀ k : ℕ, ∃ u : X → ℂ,
      MemLp u 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z) ∧
      (eLpNorm u 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z)).toReal ^ 2 ≤
        2 * ∑ j, (eLpNorm (dbarX hq j h) 2
          (wmeasX hΩ hq hsurj hne fun z => φk k z - psiK s k z - γ z)).toReal ^ 2 ∧
      ∀ j G, NiceX hq G →
        ∫ z, pushF q (fun y => u y * dbarX hq j G y) z =
          -∫ z, pushF q (fun y => dbarX hq j h y * G y) z := fun k =>
    exists_weak_dbar_X hΩ hq hfin hsurj hne (hφk k) (hψk k) hγ (hcpos k)
      (η := etaK s q k) (fun m => niceX_etaK hΩ hs hq hfin hsK k m)
      (fun m y => norm_etaK_le k m y) (fun m y => norm_one_sub_etaK_le k m y)
      (fun m y => sum_dzX_etaK_le hΩ hs hq k m y) (fun m y => sum_dbarX_etaK_le hΩ hs hq k m y)
      (fun y => etaK_eventually_one hΩ hs hq k y) hh
  choose u hum hub huw using hsol
  -- agreement of weights on sublevel sets
  have hagree : ∀ k : ℕ, ∀ y : X, s (q y) ≤ k →
      φk k (q y) = φ₀ (q y) ∧ psiK s k (q y) = 0 := fun k y hy =>
    ⟨by simp [φk, chiC_of_le hy], psiK_of_le (by linarith)⟩
  have hcs := continuous_s_comp hΩ hs hq
  set S : ℕ → Set X := fun k => {y | s (q y) ≤ k}
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (isClosed_le hcs continuous_const).measurableSet
  set ut : ℕ → X → ℂ := fun k => (S k).indicator (u k)
  have hw0 := hφ₀.continuousOn
  have hwk : ∀ k, ContinuousOn (fun z => φk k z - 2 * psiK s k z) Ω := fun k =>
    (hφk k).continuousOn.sub (continuousOn_const.mul (hψk k).continuousOn)
  have hwk' : ∀ k, ContinuousOn (fun z => φk k z - psiK s k z - γ z) Ω := fun k =>
    ((hφk k).continuousOn.sub (hψk k).continuousOn).sub hγ
  have hw0' : ContinuousOn (fun z => φ₀ z - γ z) Ω := hw0.sub hγ
  -- the uniform bound
  obtain ⟨k₀, hk₀⟩ := exists_level_bound hΩ hq hs hh.2
  set B : ℝ := Real.sqrt (2 * ∑ j, (eLpNorm (dbarX hq j h) 2
    (wmeasX hΩ hq hsurj hne fun z => φ₀ z - γ z)).toReal ^ 2)
  have hutm : ∀ k, AEStronglyMeasurable (ut k) (muX hΩ hq hsurj hne) := fun k =>
    ((hum k).aestronglyMeasurable.mono_ac (muX_ac_wmeasX hΩ hq hsurj hne (hwk k))).indicator (hSm k)
  have hut_eq : ∀ k, eLpNorm (ut k) 2 (wmeasX hΩ hq hsurj hne φ₀) =
      eLpNorm (ut k) 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z) := fun k =>
    eLpNorm_wmeasX_congr hΩ hq hfin hsurj hne hw0 (hwk k) (hutm k) fun y hy => by
      have hyS : y ∈ S k := by
        by_contra hn; exact hy (indicator_of_notMem hn _)
      obtain ⟨h1, h2⟩ := hagree k y hyS
      simp only [h1, h2, mul_zero, sub_zero]
  have hut_le : ∀ k, eLpNorm (ut k) 2 (wmeasX hΩ hq hsurj hne φ₀) ≤
      eLpNorm (u k) 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z) := fun k => by
    rw [hut_eq k]; exact eLpNorm_indicator_le _ (hSm k).nullMeasurableSet
  have hutL : ∀ k, MemLp (ut k) 2 (wmeasX hΩ hq hsurj hne φ₀) := fun k =>
    lt_of_le_of_lt (hut_le k) (hum k)
  set v : ℕ → Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₀) := fun k => (hutL k).toLp (ut k)
  have hdh_eq : ∀ k, k₀ ≤ k → ∀ j, eLpNorm (dbarX hq j h) 2
      (wmeasX hΩ hq hsurj hne fun z => φk k z - psiK s k z - γ z) =
      eLpNorm (dbarX hq j h) 2 (wmeasX hΩ hq hsurj hne fun z => φ₀ z - γ z) := fun k hk j =>
    eLpNorm_wmeasX_congr hΩ hq hfin hsurj hne (hwk' k) hw0'
      ((NiceX.dbarX hΩ hq hh j).1.continuous hΩ hq).aestronglyMeasurable fun y hy => by
        have hyt : y ∈ tsupport h :=
          tsupport_dbarX_subset hΩ hq h j (subset_tsupport _ hy)
        have hyk : s (q y) ≤ k := (hk₀ y hyt).trans (by exact_mod_cast hk)
        obtain ⟨h1, h2⟩ := hagree k y hyk
        simp only [h1, h2, sub_zero]
  have hv : ∀ᶠ k in atTop, ‖v k‖ ≤ B := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [Lp.norm_toLp]
    have h1 : (eLpNorm (ut k) 2 (wmeasX hΩ hq hsurj hne φ₀)).toReal ≤
        (eLpNorm (u k) 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z)).toReal :=
      ENNReal.toReal_mono (hum k).ne (hut_le k)
    have h2 := hub k
    simp only [hdh_eq k hk] at h2
    calc (eLpNorm (ut k) 2 (wmeasX hΩ hq hsurj hne φ₀)).toReal
        ≤ (eLpNorm (u k) 2 (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z)).toReal := h1
      _ = Real.sqrt ((eLpNorm (u k) 2
          (wmeasX hΩ hq hsurj hne fun z => φk k z - 2 * psiK s k z)).toReal ^ 2) :=
          (Real.sqrt_sq ENNReal.toReal_nonneg).symm
      _ ≤ B := Real.sqrt_le_sqrt h2
  -- the functionals
  set ι := Fin n × {G : X → ℂ // NiceX hq G}
  set F : ι → Lp ℂ 2 (wmeasX hΩ hq hsurj hne φ₀) := fun i =>
    (memLp_wmeasX_niceX hΩ hq hfin hsurj hne (NiceX.dbarWX hΩ hq hφ₀ i.2.2 i.1) hw0).toLp _
  set cc : ι → ℂ := fun i => conj (-∫ z, pushF q (fun y => dbarX hq i.1 h y * i.2.1 y) z)
  have hFv : ∀ (i : ι) (w : X → ℂ) (hw : MemLp w 2 (wmeasX hΩ hq hsurj hne φ₀)),
      ⟪F i, hw.toLp w⟫_ℂ = ∫ z, pushF q (fun y => dbarX hq i.1 i.2.1 y * w y) z := by
    intro i w hw
    rw [inner_dbarWX hΩ hq hfin hsurj hne hφ₀ i.2.2]
    exact integral_pushF_congr_wmeasX hΩ hq hfin hsurj hne hw0 hw.coeFn_toLp
  have hc : ∀ i, ∀ᶠ k in atTop, ⟪v k, F i⟫_ℂ = cc i := by
    rintro ⟨j, G, hG⟩
    obtain ⟨kG, hkG⟩ := exists_level_bound hΩ hq hs hG.2
    filter_upwards [eventually_ge_atTop kG] with k hk
    rw [← inner_conj_symm, hFv]
    congr 1
    rw [← huw k j G hG]
    congr 1; funext z; congr 1; funext y
    by_cases hy : y ∈ tsupport G
    · have hyS : y ∈ S k := (hkG y hy).trans (by exact_mod_cast hk)
      simp only [ut, indicator_of_mem hyS]
      ring
    · have h0 : dbarX hq j G y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hy (tsupport_dbarX_subset hΩ hq G j h')
      simp [h0]
  obtain ⟨v₀, hv₀, hv₀F⟩ := exists_weak_limit v hv F cc hc
  refine ⟨(v₀ : X → ℂ), Lp.memLp v₀, ?_, fun j G hG => ?_⟩
  · have h1 : ‖v₀‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₀ 2
    rw [Real.sq_sqrt (by positivity), Lp.norm_def] at h1
    exact h1
  · have h1 := hv₀F (j, ⟨G, hG⟩)
    rw [← inner_conj_symm] at h1
    have h2 := congrArg conj h1
    simp only [Complex.conj_conj, cc] at h2
    have h3 : ⟪F (j, ⟨G, hG⟩), v₀⟫_ℂ = ∫ z, pushF q (fun y => dbarX hq j G y * v₀ y) z := by
      have := hFv (j, ⟨G, hG⟩) (v₀ : X → ℂ) (Lp.memLp v₀)
      rwa [Lp.toLp_coeFn] at this
    rw [h3] at h2
    rw [← h2]
    congr 1; funext z; congr 1; funext y; ring

end RDom

end StableAdams.EtaleHomotopyType
