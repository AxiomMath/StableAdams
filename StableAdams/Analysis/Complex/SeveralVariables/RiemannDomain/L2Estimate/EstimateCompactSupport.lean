module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.PartitionOfUnity
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TopologicalSupport
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.L2NormSq
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.FormalAdjointMeasurability
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationL2
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationWeightedL2
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationCompactSupport
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.TwistedFormalAdjoint
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimateNorm
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.CompactSupportMemLp
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.SheetLift
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ChartPieceWeakEquation
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.FiberSumCalculus

@[expose] public section

/-!
# The a priori estimate on `X` for compactly supported weak forms

**`estimate_compact_X`**: let `b` be `L²(μX)` forms on `X`, vanishing off a compact `L`, with weak
divergence `w` and weak antisymmetric `∂̄` given by `cc`, all in `L²(μX)` and vanishing off `L`.
Under the positivity hypothesis with `c = e^{-γ}`,

  `∑ⱼ ‖bⱼ‖²_{φ-ψ+γ} ≤ 2 ‖V‖²_{φ-2ψ} + ½ ∑_{j,k} ‖cc_{jk}‖²_φ`,  `V = -e^{-ψ}(w - ∑ⱼ ∂ⱼ(φ-ψ) bⱼ)`.

The proof transports `b` to charts with a partition of unity subordinate to sheets, mollifies there,
lifts back, applies the test-form estimate (`twisted_estimate_X_norm`), and lets
`ε → 0`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Metric
open scoped ContDiff ENNReal ComplexConjugate

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

/-- The weak value of `ϑ₁₂` on `X`. -/
def VX (q : X → Ω) (φ ψ : (Fin n → ℂ) → ℝ) (w : X → ℂ) (b : Fin n → X → ℂ) (y : X) : ℂ :=
  -((Real.exp (-ψ (q y)) : ℂ) * (w y - ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * b j y))

namespace SheetCut

variable {hq} (S : SheetCut hq)

/-- The compact chart support of `S`. -/
def K : Set (Fin n → ℂ) := tsupport (phC S.ρ)

lemma isCompact_K : IsCompact S.K := S.compact.comp_left Complex.ofReal_zero

lemma K_subset_W : S.K ⊆ S.W := S.tsupport_phC_sub

lemma W_subset_Ω : S.W ⊆ Ω :=
  haveI : Nonempty (q ⁻¹' {q S.x}) := ⟨⟨S.x, rfl⟩⟩
  S.sub.trans (secDom_subset hq (q S.x))

end SheetCut

include hΩ in
lemma tsupport_chi_subset {m : ℕ} (S : Fin m → SheetCut hq) (i : Fin m) :
    tsupport (chi S i) ⊆ sec hq (S i).x '' (S i).K := by
  have ha : aCut S i = (S i).lift := by funext y; simp [aCut]
  refine (tsupport_mul_subset_left (f := aCut S i)).trans ?_
  rw [ha]
  exact (S i).tsupport_lift_subset hΩ

lemma eLpNorm_ne_top_of_tendsto_sub {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {l : Filter ℝ} [l.NeBot] {F : ℝ → α → E} {G : α → E}
    (hF : ∀ᶠ t in l, AEStronglyMeasurable (F t) μ ∧ eLpNorm (F t) 2 μ ≠ ⊤)
    (hG : AEStronglyMeasurable G μ)
    (h : Tendsto (fun t => eLpNorm (fun z => F t z - G z) 2 μ) l (𝓝 0)) :
    eLpNorm G 2 μ ≠ ⊤ := by
  obtain ⟨t, ⟨hFm, hFf⟩, ht⟩ := (hF.and (h.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  have e : G = F t - fun z => F t z - G z := by funext z; simp
  rw [e]
  exact (lt_of_le_of_lt (eLpNorm_sub_le (by norm_num))
    (ENNReal.add_lt_top.2 ⟨hFf.lt_top, ht⟩)).ne

include hΩ hfin in
lemma eLpNorm_niceX_ne_top {F : X → ℂ} (hF : NiceX hq F) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) : eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ≠ ⊤ := by
  have h := ofReal_integral_pushF_sq hΩ hq hfin hsurj hne hF hw
  intro htop
  rw [htop] at h
  simp at h

include hΩ in
lemma dzX_of_eventually_one {F : X → ℂ} {y : X} (h : ∀ᶠ y' in 𝓝 y, F y' = 1) (k : Fin n) :
    dzX hq k F y = 0 := by
  have h1 : lift hq F y =ᶠ[𝓝 (q y : Fin n → ℂ)] fun _ => 1 := (tendsto_sec hΩ hq y).eventually h
  change dzJ k (lift hq F y) (q y : Fin n → ℂ) = 0
  rw [dzJ_congr k h1]; simp [dzJ]

include hΩ in
lemma dbarX_of_eventually_one {F : X → ℂ} {y : X} (h : ∀ᶠ y' in 𝓝 y, F y' = 1) (k : Fin n) :
    dbarX hq k F y = 0 := by
  have h1 : lift hq F y =ᶠ[𝓝 (q y : Fin n → ℂ)] fun _ => 1 := (tendsto_sec hΩ hq y).eventually h
  change SCV.dbarJ k (lift hq F y) (q y : Fin n → ℂ) = 0
  rw [dbarJ_congr k h1, SCV.dbarJ, Artin.dbar]; simp

set_option maxHeartbeats 12800000 in
include hΩ hq hfin hsurj hne in
/-- **The a priori estimate on `X` for compactly supported weak forms.** -/
theorem estimate_compact_X {φ ψ γ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hγ : ContinuousOn γ Ω)
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * conj (t k)).re)
    {L : Set X} (hL : IsCompact L)
    {b : Fin n → X → ℂ} (hb : ∀ j, MemLp (b j) 2 (muX hΩ hq hsurj hne))
    (hbL : ∀ j, ∀ y ∉ L, b j y = 0)
    {w : X → ℂ} (hw : MemLp w 2 (muX hΩ hq hsurj hne)) (hwL : ∀ y ∉ L, w y = 0)
    (hD : ∀ u, NiceX hq u → ∑ j, ∫ z, pushF q (fun y => b j y * dzX hq j u y) z =
      -∫ z, pushF q (fun y => w y * u y) z)
    {cc : Fin n → Fin n → X → ℂ} (hcc : ∀ j k, MemLp (cc j k) 2 (muX hΩ hq hsurj hne))
    (hccL : ∀ j k, ∀ y ∉ L, cc j k y = 0)
    (hC : ∀ j k u, NiceX hq u →
      ∫ z, pushF q (fun y => b k y * dbarX hq j u y - b j y * dbarX hq k u y) z =
        -∫ z, pushF q (fun y => cc j k y * u y) z) :
    ∑ j, eLpNorm (b j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 ≤
      2 * eLpNorm (VX q φ ψ w b) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ^ 2 +
        (1 / 2) * ∑ j, ∑ k, eLpNorm (cc j k) 2 (wmeasX hΩ hq hsurj hne φ) ^ 2 := by
  classical
  obtain ⟨m, S, hS⟩ := exists_sheet_cover hΩ hq hL
  set χ : Fin m → X → ℂ := fun i => chi S i
  have hχN : ∀ i, NiceX hq (χ i) := fun i => niceX_chi hΩ S i
  have hχK : ∀ i, tsupport (χ i) ⊆ sec hq (S i).x '' (S i).K := fun i =>
    tsupport_chi_subset hΩ hq S i
  have hsum1 : ∀ y ∈ L, ∀ᶠ y' in 𝓝 y, ∑ i, χ i y' = 1 := fun y hy => by
    obtain ⟨i, hi⟩ := hS y hy
    exact sum_chi_eventually_one S hi
  -- the chart pieces
  set β : Fin m → Fin n → (Fin n → ℂ) → ℂ := fun i j => pushF q fun y => χ i y * b j y
  set wp : Fin m → (Fin n → ℂ) → ℂ := fun i =>
    pushF q fun y => χ i y * w y + ∑ k, b k y * dzX hq k (χ i) y
  set cp : Fin m → Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j k =>
    pushF q fun y => χ i y * cc j k y + (b k y * dbarX hq j (χ i) y - b j y * dbarX hq k (χ i) y)
  -- supports of the pieces
  have hsuppβ : ∀ i j y, χ i y * b j y ≠ 0 → y ∈ sec hq (S i).x '' (S i).K := fun i j y h =>
    chi_support hq (hχK i) h
  have hsuppw : ∀ i y, (χ i y * w y + ∑ k, b k y * dzX hq k (χ i) y) ≠ 0 →
      y ∈ sec hq (S i).x '' (S i).K := fun i y h => by
    by_contra hy
    apply h
    have hyt : y ∉ tsupport (χ i) := fun h' => hy (hχK i h')
    have h2 : ∀ k, dzX hq k (χ i) y = 0 := fun k =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dzJ k) (fun z => by simp [dzJ]) hyt
    simp [image_eq_zero_of_notMem_tsupport hyt, h2]
  have hsuppc : ∀ i j k y, (χ i y * cc j k y +
      (b k y * dbarX hq j (χ i) y - b j y * dbarX hq k (χ i) y)) ≠ 0 →
      y ∈ sec hq (S i).x '' (S i).K := fun i j k y h => by
    by_contra hy
    apply h
    have hyt : y ∉ tsupport (χ i) := fun h' => hy (hχK i h')
    have h2 : ∀ l, dbarX hq l (χ i) y = 0 := fun l =>
      opX_eq_zero_of_notMem hΩ hq (isLocalOp_dbarJ l)
        (fun z => dbarJ_of_eventually_zero l (Eventually.of_forall fun _ => rfl)) hyt
    simp [image_eq_zero_of_notMem_tsupport hyt, h2]
  have hβK : ∀ i j, ∀ z ∉ (S i).K, β i j z = 0 := fun i j z hz =>
    pushF_vanish_of_support hq (S i).sub (S i).K_subset_W (hsuppβ i j) hz
  have hwK : ∀ i, ∀ z ∉ (S i).K, wp i z = 0 := fun i z hz =>
    pushF_vanish_of_support hq (S i).sub (S i).K_subset_W (hsuppw i) hz
  have hcK : ∀ i j k, ∀ z ∉ (S i).K, cp i j k z = 0 := fun i j k z hz =>
    pushF_vanish_of_support hq (S i).sub (S i).K_subset_W (hsuppc i j k) hz
  -- the pieces are in `L²`
  have hβL : ∀ i j, MemLp (β i j) 2 volume := fun i j =>
    memLp_piece hΩ hq hfin hsurj hne (S i).sub (S i).isCompact_K (S i).K_subset_W
      (memLp_mul_niceX hΩ hq hsurj hne (hb j) (hχN i)) (hsuppβ i j)
  have hwL' : ∀ i, MemLp (wp i) 2 volume := fun i => by
    refine memLp_piece hΩ hq hfin hsurj hne (S i).sub (S i).isCompact_K (S i).K_subset_W ?_
      (hsuppw i)
    refine (memLp_mul_niceX hΩ hq hsurj hne hw (hχN i)).add
      (memLp_finsetSum _ fun k _ => ?_)
    exact (memLp_mul_niceX hΩ hq hsurj hne (hb k) ((hχN i).dzX hΩ hq k)).ae_eq
      (Eventually.of_forall fun y => mul_comm _ _)
  have hcL' : ∀ i j k, MemLp (cp i j k) 2 volume := fun i j k => by
    refine memLp_piece hΩ hq hfin hsurj hne (S i).sub (S i).isCompact_K (S i).K_subset_W ?_
      (hsuppc i j k)
    refine (memLp_mul_niceX hΩ hq hsurj hne (hcc j k) (hχN i)).add (MemLp.sub ?_ ?_)
    · exact (memLp_mul_niceX hΩ hq hsurj hne (hb k) ((hχN i).dbarX hΩ hq j)).ae_eq
        (Eventually.of_forall fun y => mul_comm _ _)
    · exact (memLp_mul_niceX hΩ hq hsurj hne (hb j) ((hχN i).dbarX hΩ hq k)).ae_eq
        (Eventually.of_forall fun y => mul_comm _ _)
  -- the weak equations of the pieces
  have hDp : ∀ i, ∀ v, IsTest v → ∑ j, ∫ z, β i j z * dzJ j v z = -∫ z, wp i z * v z :=
    fun i v hv => weak_div_piece hΩ hq hfin (S i).isOpen (S i).sub (S i).isCompact_K
      (S i).K_subset_W (hχN i) (hχK i) hsurj hne hb hw hD v hv
  have hCp : ∀ i j k, ∀ v, IsTest v →
      ∫ z, (β i k z * SCV.dbarJ j v z - β i j z * SCV.dbarJ k v z) = -∫ z, cp i j k z * v z :=
    fun i j k v hv => weak_dbar_piece hΩ hq hfin (S i).isOpen (S i).sub (S i).isCompact_K
      (S i).K_subset_W (hχN i) (hχK i) hsurj hne hb hcc hC j k v hv
  -- thickenings
  have hδex : ∀ i, ∃ δ > 0, cthickening δ (S i).K ⊆ (S i).W := fun i =>
    (S i).isCompact_K.exists_cthickening_subset_open (S i).isOpen (S i).K_subset_W
  choose δ hδ hδW using hδex
  have hδΩ : ∀ i, cthickening (δ i) (S i).K ⊆ Ω := fun i => (hδW i).trans (S i).W_subset_Ω
  have hKΩ : ∀ i, (S i).K ⊆ Ω := fun i => (S i).K_subset_W.trans (S i).W_subset_Ω
  have hloc : ∀ i j, LocallyIntegrable (β i j) := fun i j =>
    (hβL i j).locallyIntegrable (by norm_num)
  have hlocw : ∀ i, LocallyIntegrable (wp i) := fun i => (hwL' i).locallyIntegrable (by norm_num)
  have hlocc : ∀ i j k, LocallyIntegrable (cp i j k) := fun i j k =>
    (hcL' i j k).locallyIntegrable (by norm_num)
  have hgood : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ i, ε ≤ δ i := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε ≤ δ i := eventually_all.2 fun i =>
      Filter.mem_of_superset (Ioc_mem_nhdsGT (hδ i)) fun ε hε => hε.2
    exact h1.and h2
  have hmollT : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) → ∀ i (F : (Fin n → ℂ) → ℂ),
      LocallyIntegrable F → (∀ z ∉ (S i).K, F z = 0) → IsTestOn (S i).W (moll ε F) :=
    fun ε hε hεδ i F hF hFK => isTestOn_moll hF (S i).isCompact_K hFK (hδW i) hε (hεδ i)
  -- approximants
  set fε : ℝ → Fin n → X → ℂ := fun ε j y => ∑ i, lb hq (S i).x (S i).W (moll ε (β i j)) y
  have hlbN : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) → ∀ i (F : (Fin n → ℂ) → ℂ),
      LocallyIntegrable F → (∀ z ∉ (S i).K, F z = 0) →
      NiceX hq (lb hq (S i).x (S i).W (moll ε F)) := fun ε hε hεδ i F hF hFK =>
    niceX_lb hΩ hq (S i).isOpen (S i).sub (hmollT ε hε hεδ i F hF hFK).2
      (hmollT ε hε hεδ i F hF hFK).1
  have hfN : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) → ∀ j, NiceX hq (fε ε j) := fun ε hε hεδ j =>
    NiceX.sum hq _ fun i => hlbN ε hε hεδ i _ (hloc i j) (hβK i j)
  have lb_congrW : ∀ i (G G' : (Fin n → ℂ) → ℂ), (∀ z ∈ (S i).W, G z = G' z) → ∀ y,
      lb hq (S i).x (S i).W G y = lb hq (S i).x (S i).W G' y := fun i G G' h y => by
    by_cases hy : y ∈ sheet hq (S i).x (S i).W
    · rw [lb_of_mem hq hy, lb_of_mem hq hy, h _ (q_of_mem_sheet hq (S i).sub hy).1]
    · rw [lb_of_notMem hq hy, lb_of_notMem hq hy]
  -- `ϑ₁₂` of the approximants
  have hθ : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) →
      theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) (fε ε) =
        fun y => ∑ i, lb hq (S i).x (S i).W
          (Vmoll φ ψ (moll ε (wp i)) fun j => moll ε (β i j)) y := by
    intro ε hε hεδ
    funext y
    rw [theta12X_sum hΩ hq (hφ.sub hψ) Finset.univ
      (F := fun i j => lb hq (S i).x (S i).W (moll ε (β i j)))
      (fun i _ j => (hlbN ε hε hεδ i _ (hloc i j) (hβK i j)).1) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [theta12X_lb hΩ hq (S i).isOpen (S i).sub _ _
      (fun j => (hmollT ε hε hεδ i _ (hloc i j) (hβK i j)).2) y]
    refine lb_congrW i _ _ (fun z hz => ?_) y
    have hzΩ := hΩ.mem_nhds ((S i).W_subset_Ω hz)
    rw [theta12_formula ((hφ.differentiableOn (by simp)).differentiableAt hzΩ)
      ((hψ.differentiableOn (by simp)).differentiableAt hzΩ)
      (fun j => (hmollT ε hε hεδ i _ (hloc i j) (hβK i j)).1.1.differentiable (by simp) z),
      sum_dzJ_moll_of_weak (hloc i) (hDp i) hε z]
    rfl
  -- `∂̄` of the approximants
  have hdb : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) → ∀ j k,
      (fun y => dbarX hq j (fε ε k) y - dbarX hq k (fε ε j) y) =
        fun y => ∑ i, lb hq (S i).x (S i).W (moll ε (cp i j k)) y := by
    intro ε hε hεδ j k
    funext y
    have hs : ∀ l, SmoothX hq (lb hq (S l).x (S l).W (moll ε (β l k))) ∧
        SmoothX hq (lb hq (S l).x (S l).W (moll ε (β l j))) := fun l =>
      ⟨(hlbN ε hε hεδ l _ (hloc l k) (hβK l k)).1, (hlbN ε hε hεδ l _ (hloc l j) (hβK l j)).1⟩
    rw [dbarX_sum hq Finset.univ (fun l _ => (hs l).1) j y,
      dbarX_sum hq Finset.univ (fun l _ => (hs l).2) k y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dbarX_lb hΩ hq (S i).isOpen (S i).sub (hmollT ε hε hεδ i _ (hloc i k) (hβK i k)).2 j y,
      dbarX_lb hΩ hq (S i).isOpen (S i).sub (hmollT ε hε hεδ i _ (hloc i j) (hβK i j)).2 k y,
      ← lb_sub]
    congr 1
    funext z
    exact dbar_comb_moll_of_weak (hloc i j) (hloc i k) (hCp i j k) hε z
  -- the targets
  have hχs : ∀ i, ∀ y ∉ sheet hq (S i).x (S i).W, χ i y = 0 := fun i y hy =>
    chi_vanish_sheet hq (S i).sub (S i).K_subset_W (hχK i) hy
  have hlbβ : ∀ i j y, lb hq (S i).x (S i).W (β i j) y = χ i y * b j y := fun i j y =>
    lb_pushF hq hfin (S i).sub (fun y hy => by simp [hχs i y hy]) y
  have hlbw : ∀ i y, lb hq (S i).x (S i).W (wp i) y =
      χ i y * w y + ∑ k, b k y * dzX hq k (χ i) y := fun i y =>
    lb_pushF hq hfin (S i).sub (fun y hy => by_contra fun h =>
      hy (image_mono (S i).K_subset_W (hsuppw i y h))) y
  have hlbc : ∀ i j k y, lb hq (S i).x (S i).W (cp i j k) y = χ i y * cc j k y +
      (b k y * dbarX hq j (χ i) y - b j y * dbarX hq k (χ i) y) := fun i j k y =>
    lb_pushF hq hfin (S i).sub (fun y hy => by_contra fun h =>
      hy (image_mono (S i).K_subset_W (hsuppc i j k y h))) y
  have hχsm : ∀ i ∈ Finset.univ, SmoothX hq (χ i) := fun i _ => (hχN i).1
  have hbT : ∀ j, b j = fun y => ∑ i, lb hq (S i).x (S i).W (β i j) y := fun j => by
    funext y
    simp only [hlbβ, ← Finset.sum_mul]
    by_cases hy : y ∈ L
    · rw [(hsum1 y hy).self_of_nhds, one_mul]
    · rw [hbL j y hy, mul_zero]
  have hVT : VX q φ ψ w b = fun y => ∑ i, lb hq (S i).x (S i).W
      (Vmoll φ ψ (wp i) (β i)) y := by
    funext y
    have e : ∀ i, lb hq (S i).x (S i).W (Vmoll φ ψ (wp i) (β i)) y =
        -((Real.exp (-ψ (q y)) : ℂ) * ((χ i y * w y + ∑ k, b k y * dzX hq k (χ i) y) -
          ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * (χ i y * b j y))) := fun i => by
      have : Vmoll φ ψ (wp i) (β i) = fun z => -((Real.exp (-ψ z) : ℂ) * (wp i z -
          ∑ j, dzJ j (phC fun z => φ z - ψ z) z * β i j z)) := rfl
      rw [this, lb_neg, lb_mul_left hq (fun z => (Real.exp (-ψ z) : ℂ)), lb_sub, lb_sum,
        hlbw]
      congr 3
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lb_mul_left hq (fun z => dzJ j (phC fun z => φ z - ψ z) z), hlbβ]
    simp_rw [e]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i, χ i y * w y = (∑ i, χ i y) * w y := (Finset.sum_mul _ _ _).symm
    have h2 : ∑ i, ∑ k, b k y * dzX hq k (χ i) y = ∑ k, b k y * dzX hq k
        (fun y' => ∑ i, χ i y') y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, dzX_sum hq Finset.univ hχsm k y]
    have h3 : ∑ i, ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * (χ i y * b j y) =
        ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * ((∑ i, χ i y) * b j y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, h3]
    by_cases hy : y ∈ L
    · have h4 := (hsum1 y hy).self_of_nhds
      have h5 : ∀ k, dzX hq k (fun y' => ∑ i, χ i y') y = 0 := fun k =>
        dzX_of_eventually_one hΩ hq (hsum1 y hy) k
      simp only [h4, h5, one_mul, mul_zero, Finset.sum_const_zero, add_zero, VX]
    · simp [VX, hwL y hy, hbL _ y hy]
  have hcT : ∀ j k, cc j k = fun y => ∑ i, lb hq (S i).x (S i).W (cp i j k) y := by
    intro j k
    funext y
    simp only [hlbc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [← dbarX_sum hq Finset.univ hχsm j y, ← dbarX_sum hq Finset.univ hχsm k y]
    by_cases hy : y ∈ L
    · rw [(hsum1 y hy).self_of_nhds, dbarX_of_eventually_one hΩ hq (hsum1 y hy) j,
        dbarX_of_eventually_one hΩ hq (hsum1 y hy) k]
      ring
    · rw [hccL j k y hy, hbL k y hy, hbL j y hy]
      ring
  -- weights
  have hw₁ : ContinuousOn (fun z => φ z - ψ z + γ z) Ω :=
    (hφ.continuousOn.sub hψ.continuousOn).add hγ
  have hw₂ : ContinuousOn (fun z => φ z - 2 * ψ z) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have hw₃ : ContinuousOn φ Ω := hφ.continuousOn
  -- vanishing of mollified pieces
  have hmollvan : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) → ∀ i (F : (Fin n → ℂ) → ℂ),
      (∀ z ∉ (S i).K, F z = 0) → ∀ z ∉ cthickening (δ i) (S i).K, moll ε F z = 0 :=
    fun ε hε hεδ i F hF z hz => moll_eq_zero_of_not_cthickening hF hε fun h =>
      hz (cthickening_mono (hεδ i) _ h)
  have hKsub : ∀ i, (S i).K ⊆ cthickening (δ i) (S i).K := fun i =>
    self_subset_cthickening _
  have htsW : ∀ i (F : (Fin n → ℂ) → ℂ), (∀ z ∉ cthickening (δ i) (S i).K, F z = 0) →
      tsupport F ⊆ (S i).W := fun i F hF =>
    (tsupport_subset_of_vanish isClosed_cthickening hF).trans (hδW i)
  -- convergence of the `b` terms
  have hLim1 : ∀ j, Tendsto (fun ε => eLpNorm (fε ε j) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z)) (𝓝[>] 0)
      (𝓝 (eLpNorm (b j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z))) := by
    intro j
    have hdiff : Tendsto (fun ε => eLpNorm (fun y => fε ε j y - b j y) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z)) (𝓝[>] 0) (𝓝 0) := by
      rw [hbT j]
      refine tendsto_lb_sum hΩ hq hfin hsurj hne S hw₁ (A := fun i ε => moll ε (β i j))
        (B := fun i => β i j) (fun i => ?_) (fun i => (hβL i j).aestronglyMeasurable) (fun i =>
          tendsto_moll_wmeas hw₁ (S i).isCompact_K (hδ i) (hδΩ i) (hβL i j) (hβK i j))
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      refine ⟨(continuous_moll (hloc i j) hε).aestronglyMeasurable, htsW i _ fun z hz => ?_⟩
      rw [hmollvan ε hε hεδ i _ (hβK i j) z hz, hβK i j z fun h => hz (hKsub i h), sub_zero]
    have hFm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fε ε j)
        (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ∧
        eLpNorm (fε ε j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ≠ ⊤ := by
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      exact ⟨((hfN ε hε hεδ j).1.continuous hΩ hq).aestronglyMeasurable,
        eLpNorm_niceX_ne_top hΩ hq hfin hsurj hne (hfN ε hε hεδ j) hw₁⟩
    have hGm := aestronglyMeasurable_wmeasX hΩ hq hsurj hne (w := fun z => φ z - ψ z + γ z)
      (hb j).aestronglyMeasurable
    exact tendsto_eLpNorm_of_tendsto_sub' (hFm.mono fun ε h => h.1) hGm
      (eLpNorm_ne_top_of_tendsto_sub hFm hGm hdiff) hdiff
  -- measurability of chart values of `V`
  have hwm0 : wmeas Ω (fun _ => (0 : ℝ)) = volume.restrict Ω := by
    have e : (fun z : Fin n → ℂ => ENNReal.ofReal (Real.exp (-(fun _ => (0 : ℝ)) z))) = 1 := by
      funext z; simp
    rw [wmeas, e, withDensity_one]
  have hVm : ∀ i (w0 : (Fin n → ℂ) → ℂ) (b0 : Fin n → (Fin n → ℂ) → ℂ),
      AEStronglyMeasurable w0 volume → (∀ j, AEStronglyMeasurable (b0 j) volume) →
      AEStronglyMeasurable ((S i).W.indicator (Vmoll φ ψ w0 b0)) volume := by
    intro i w0 b0 hw0 hb0
    rw [aestronglyMeasurable_indicator_iff (S i).isOpen.measurableSet]
    have h := aesm_Vmoll hΩ hφ hψ hw0 hb0 (fun _ => 0)
    rw [hwm0] at h
    exact h.mono_measure (Measure.restrict_mono (S i).W_subset_Ω le_rfl)
  have hVvan : ∀ (w0 : (Fin n → ℂ) → ℂ) (b0 : Fin n → (Fin n → ℂ) → ℂ) z, w0 z = 0 →
      (∀ j, b0 j z = 0) → Vmoll φ ψ w0 b0 z = 0 := fun w0 b0 z h1 h2 => by
    simp [Vmoll, h1, h2]
  -- the `ϑ` term
  have hθN : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) →
      NiceX hq (theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) (fε ε)) := by
    intro ε hε hεδ
    refine NiceX.neg hq (NiceX.mul_left hq ?_ (NiceX.sum hq _ fun j => ?_))
    · exact smoothX_pullback hΩ hq (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn (hφ.sub (contDiffOn_const.mul hψ))))
    · exact NiceX.dzX hΩ hq (NiceX.mul_left hq (smoothX_wt hΩ hq (hφ.sub hψ))
        (hfN ε hε hεδ j)) j
  have hVXm : AEStronglyMeasurable (VX q φ ψ w b) (wmeasX hΩ hq hsurj hne
      fun z => φ z - 2 * ψ z) := by
    refine aestronglyMeasurable_wmeasX hΩ hq hsurj hne ?_
    have he : Continuous fun y : X => (Real.exp (-ψ (q y)) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_comp_q hψ.continuousOn hq.continuous).neg)
    have hs : AEStronglyMeasurable (fun y => ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * b j y)
        (muX hΩ hq hsurj hne) := by
      have : (fun y => ∑ j, dzJ j (phC fun z => φ z - ψ z) (q y) * b j y) =
          ∑ j, fun y => dzJ j (phC fun z => φ z - ψ z) (q y) * b j y := by funext y; simp
      rw [this]
      exact Finset.aestronglyMeasurable_sum _ fun j _ =>
        (((smoothX_dzJ_phC hΩ hq (hφ.sub hψ) j).continuous hΩ hq).aestronglyMeasurable).mul
          (hb j).aestronglyMeasurable
    exact (he.aestronglyMeasurable.mul (hw.aestronglyMeasurable.sub hs)).neg
  have hLim2 : Tendsto (fun ε => eLpNorm (theta12X hq (fun w => φ w - 2 * ψ w)
      (fun w => φ w - ψ w) (fε ε)) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z))
      (𝓝[>] 0) (𝓝 (eLpNorm (VX q φ ψ w b) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z))) := by
    set A : Fin m → ℝ → (Fin n → ℂ) → ℂ := fun i ε =>
      (S i).W.indicator (Vmoll φ ψ (moll ε (wp i)) fun j => moll ε (β i j))
    set B : Fin m → (Fin n → ℂ) → ℂ := fun i => (S i).W.indicator (Vmoll φ ψ (wp i) (β i))
    have hdiff0 := tendsto_lb_sum hΩ hq hfin hsurj hne S hw₂ (A := A) (B := B)
      (fun i => by
        filter_upwards [hgood] with ε ⟨hε, hεδ⟩
        refine ⟨hVm i _ _ (continuous_moll (hlocw i) hε).aestronglyMeasurable
          (fun j => (continuous_moll (hloc i j) hε).aestronglyMeasurable), htsW i _ fun z hz => ?_⟩
        simp only [A, B]
        by_cases hzW : z ∈ (S i).W
        · rw [indicator_of_mem hzW, indicator_of_mem hzW,
            hVvan _ _ z (hmollvan ε hε hεδ i _ (hwK i) z hz)
              (fun j => hmollvan ε hε hεδ i _ (hβK i j) z hz),
            hVvan _ _ z (hwK i z fun h => hz (hKsub i h))
              (fun j => hβK i j z fun h => hz (hKsub i h)), sub_zero]
        · rw [indicator_of_notMem hzW, indicator_of_notMem hzW, sub_zero])
      (fun i => hVm i _ _ (hwL' i).aestronglyMeasurable fun j => (hβL i j).aestronglyMeasurable)
      (fun i => by
        refine (tendsto_Vmoll hΩ hφ hψ (S i).isCompact_K (hKΩ i) (hβL i) (hβK i) (hwL' i)
          (hwK i) (hδ i) (hδΩ i)).congr' ?_
        filter_upwards [hgood] with ε ⟨hε, hεδ⟩
        congr 1
        funext z
        simp only [A, B]
        by_cases hzW : z ∈ (S i).W
        · rw [indicator_of_mem hzW, indicator_of_mem hzW]
        · have hz : z ∉ cthickening (δ i) (S i).K := fun h => hzW (hδW i h)
          rw [indicator_of_notMem hzW, indicator_of_notMem hzW, sub_zero,
            hVvan _ _ z (hmollvan ε hε hεδ i _ (hwK i) z hz)
              (fun j => hmollvan ε hε hεδ i _ (hβK i j) z hz),
            hVvan _ _ z (hwK i z fun h => hz (hKsub i h))
              (fun j => hβK i j z fun h => hz (hKsub i h)), sub_zero])
    have hdiff : Tendsto (fun ε => eLpNorm (fun y => theta12X hq (fun w => φ w - 2 * ψ w)
        (fun w => φ w - ψ w) (fε ε) y - VX q φ ψ w b y) 2
        (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z)) (𝓝[>] 0) (𝓝 0) := by
      refine hdiff0.congr' ?_
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      congr 1
      funext y
      rw [hθ ε hε hεδ, hVT]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => lb_congrW i _ _ (fun z hz => by
          simp only [A, indicator_of_mem hz]) y
      · exact Finset.sum_congr rfl fun i _ => lb_congrW i _ _ (fun z hz => by
          simp only [B, indicator_of_mem hz]) y
    have hFm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (theta12X hq (fun w => φ w - 2 * ψ w)
        (fun w => φ w - ψ w) (fε ε)) (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ∧
        eLpNorm (theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) (fε ε)) 2
          (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ≠ ⊤ := by
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      exact ⟨((hθN ε hε hεδ).1.continuous hΩ hq).aestronglyMeasurable,
        eLpNorm_niceX_ne_top hΩ hq hfin hsurj hne (hθN ε hε hεδ) hw₂⟩
    exact tendsto_eLpNorm_of_tendsto_sub' (hFm.mono fun ε h => h.1) hVXm
      (eLpNorm_ne_top_of_tendsto_sub hFm hVXm hdiff) hdiff
  -- the `∂̄` terms
  have hLim3 : ∀ j k, Tendsto (fun ε => eLpNorm (fun y => dbarX hq j (fε ε k) y -
      dbarX hq k (fε ε j) y) 2 (wmeasX hΩ hq hsurj hne φ)) (𝓝[>] 0)
      (𝓝 (eLpNorm (cc j k) 2 (wmeasX hΩ hq hsurj hne φ))) := by
    intro j k
    have hdiff0 := tendsto_lb_sum hΩ hq hfin hsurj hne S hw₃
      (A := fun i ε => moll ε (cp i j k)) (B := fun i => cp i j k)
      (fun i => by
        filter_upwards [hgood] with ε ⟨hε, hεδ⟩
        refine ⟨(continuous_moll (hlocc i j k) hε).aestronglyMeasurable,
          htsW i _ fun z hz => ?_⟩
        rw [hmollvan ε hε hεδ i _ (hcK i j k) z hz,
          hcK i j k z fun h => hz (hKsub i h), sub_zero])
      (fun i => (hcL' i j k).aestronglyMeasurable)
      (fun i => tendsto_moll_wmeas hw₃ (S i).isCompact_K (hδ i) (hδΩ i) (hcL' i j k)
        (hcK i j k))
    have hdiff : Tendsto (fun ε => eLpNorm (fun y => (dbarX hq j (fε ε k) y -
        dbarX hq k (fε ε j) y) - cc j k y) 2 (wmeasX hΩ hq hsurj hne φ)) (𝓝[>] 0) (𝓝 0) := by
      refine hdiff0.congr' ?_
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      congr 1
      funext y
      have h1 := congrFun (hdb ε hε hεδ j k) y
      beta_reduce at h1
      rw [h1, hcT j k]
    have hFN : ∀ ε, 0 < ε → (∀ i, ε ≤ δ i) →
        NiceX hq fun y => dbarX hq j (fε ε k) y - dbarX hq k (fε ε j) y :=
      fun ε hε hεδ => ((hfN ε hε hεδ k).dbarX hΩ hq j).sub hq ((hfN ε hε hεδ j).dbarX hΩ hq k)
    have hFm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun y => dbarX hq j (fε ε k) y -
        dbarX hq k (fε ε j) y) (wmeasX hΩ hq hsurj hne φ) ∧
        eLpNorm (fun y => dbarX hq j (fε ε k) y - dbarX hq k (fε ε j) y) 2
          (wmeasX hΩ hq hsurj hne φ) ≠ ⊤ := by
      filter_upwards [hgood] with ε ⟨hε, hεδ⟩
      exact ⟨((hFN ε hε hεδ).1.continuous hΩ hq).aestronglyMeasurable,
        eLpNorm_niceX_ne_top hΩ hq hfin hsurj hne (hFN ε hε hεδ) hw₃⟩
    have hGm := aestronglyMeasurable_wmeasX hΩ hq hsurj hne (w := φ) (hcc j k).aestronglyMeasurable
    exact tendsto_eLpNorm_of_tendsto_sub' (hFm.mono fun ε h => h.1) hGm
      (eLpNorm_ne_top_of_tendsto_sub hFm hGm hdiff) hdiff
  -- passing to the limit
  have hsq := (ENNReal.continuous_pow 2).tendsto
  have hL' : Tendsto (fun ε => ∑ j, eLpNorm (fε ε j) 2
      (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2) (𝓝[>] 0)
      (𝓝 (∑ j, eLpNorm (b j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2)) :=
    tendsto_finsetSum _ fun j _ => (hsq _).comp (hLim1 j)
  have hC' : Tendsto (fun ε => ∑ j, ∑ k, eLpNorm (fun y => dbarX hq j (fε ε k) y -
      dbarX hq k (fε ε j) y) 2 (wmeasX hΩ hq hsurj hne φ) ^ 2) (𝓝[>] 0)
      (𝓝 (∑ j, ∑ k, eLpNorm (cc j k) 2 (wmeasX hΩ hq hsurj hne φ) ^ 2)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => (hsq _).comp (hLim3 j k)
  have hR' := (ENNReal.Tendsto.const_mul ((hsq _).comp hLim2)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).add
    (ENNReal.Tendsto.const_mul hC' (Or.inr (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)))
  refine le_of_tendsto_of_tendsto hL' hR' ?_
  filter_upwards [hgood] with ε ⟨hε, hεδ⟩
  exact twisted_estimate_X_norm hΩ hq hfin hsurj hne hφ hψ hγ hpos (hfN ε hε hεδ)

end RDom

end StableAdams.EtaleHomotopyType
