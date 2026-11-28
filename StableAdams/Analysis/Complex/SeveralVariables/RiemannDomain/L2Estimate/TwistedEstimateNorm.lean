module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.PartitionOfUnity
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.TwistedEstimate
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.WeightedMeasure
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.CompactComparison
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.SheetLift
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.ChartPieceWeakEquation

@[expose] public section

/-!
# Density on `X`: helpers

* `ofReal_integral_pushF_sq`: for compactly supported smooth `F`,
  `ofReal (∫ p_*(|F|² e^{-w∘q})) = ‖F‖²_{L²(X, e^{-w})}`.
* `eLpNorm_lb`: the sheet isometry for lifts.
* `memLp_mul_niceX`: multiplication by compactly supported smooth functions preserves `L²(μX)`.
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff ENNReal

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)
  [MeasurableSpace X] [BorelSpace X] (hsurj : Surjective q) (hne : Ω.Nonempty)

include hΩ hfin in
lemma ofReal_integral_pushF_sq {F : X → ℂ} (hF : NiceX hq F) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) :
    ENNReal.ofReal (∫ z, pushF q (fun x => ‖F x‖ ^ 2 * Real.exp (-w (q x))) z) =
      eLpNorm F 2 (wmeasX hΩ hq hsurj hne w) ^ 2 := by
  have hi := integrable_normsq hΩ hq hfin hF hw
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z =>
    pushF_nonneg hfin (fun x => by positivity) z),
    eLpNorm_sq_wmeasX hΩ hq hfin hsurj hne hw (hF.1.continuous hΩ hq).aestronglyMeasurable]
  exact lintegral_congr fun z => ofReal_pushF hfin (fun x => by positivity) z

include hΩ hfin in
lemma eLpNorm_lb {x : X} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {G : (Fin n → ℂ) → ℂ} (hG : AEStronglyMeasurable G volume) (hGW : tsupport G ⊆ W)
    {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w Ω) :
    eLpNorm (lb hq x W G) 2 (wmeasX hΩ hq hsurj hne w) = eLpNorm G 2 (wmeas Ω w) := by
  rw [eLpNorm_wmeasX_sheet hΩ hq hfin hsurj hne hw hWs
    (aestronglyMeasurable_lb hΩ hq hfin hsurj hne hW hWs hG) fun y hy => lb_of_notMem hq hy]
  congr 1
  funext z
  exact pushF_lb hq hfin hWs hGW z

include hΩ in
lemma memLp_mul_niceX {F χ : X → ℂ} (hF : MemLp F 2 (muX hΩ hq hsurj hne)) (hχ : NiceX hq χ) :
    MemLp (fun y => χ y * F y) 2 (muX hΩ hq hsurj hne) := by
  obtain ⟨C, hC⟩ := hχ.2.exists_bound_of_continuous (hχ.1.continuous hΩ hq)
  refine hF.of_le_mul (c := C) ((hχ.1.continuous hΩ hq).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

lemma wmeasX_zero : wmeasX hΩ hq hsurj hne (fun _ => 0) = muX hΩ hq hsurj hne := by
  have e : densX q (fun _ : Fin n → ℂ => (0 : ℝ)) = 1 := by
    funext y; simp [densX]
  rw [wmeasX, e, withDensity_one]

include hfin in
/-- **Chart pieces are in `L²(volume)`.** -/
lemma memLp_piece {x : X} {W K : Set (Fin n → ℂ)}
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    (hK : IsCompact K) (hKW : K ⊆ W) {F : X → ℂ} (hF : MemLp F 2 (muX hΩ hq hsurj hne))
    (hFs : ∀ y, F y ≠ 0 → y ∈ sec hq x '' K) : MemLp (pushF q F) 2 volume := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have hKΩ : K ⊆ Ω := hKW.trans (hWs.trans (secDom_subset hq (q x)))
  have hsheet : ∀ y ∉ sheet hq x W, F y = 0 := fun y hy => by_contra fun h =>
    hy (image_mono hKW (hFs y h))
  have hm : MemLp (pushF q F) 2 (wmeas Ω fun _ => 0) := by
    rw [memLp_iff, ← eLpNorm_wmeasX_sheet hΩ hq hfin hsurj hne continuousOn_const hWs
      hF.aestronglyMeasurable hsheet, wmeasX_zero]
    exact hF
  exact memLp_volume_of_wmeas hΩ continuousOn_const hK hKΩ hm fun z hz =>
    pushF_vanish_of_support hq hWs hKW hFs hz

set_option maxHeartbeats 1600000 in
include hΩ hfin in
/-- **The twisted estimate on `X`, in norm form**, with `c = e^{-γ}`. -/
theorem twisted_estimate_X_norm {φ ψ γ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (hγ : ContinuousOn γ Ω)
    (hpos : ∀ z ∈ Ω, ∀ t : Fin n → ℂ, (2 * ∑ j, ‖dzJ j (phC ψ) z‖ ^ 2 +
      Real.exp (-γ z) * Real.exp (ψ z)) * ∑ j, ‖t j‖ ^ 2 ≤
        (∑ j, ∑ k, hessC φ j k z * t j * (starRingEnd ℂ) (t k)).re)
    {f : Fin n → X → ℂ} (hf : ∀ j, NiceX hq (f j)) :
    ∑ j, eLpNorm (f j) 2 (wmeasX hΩ hq hsurj hne fun z => φ z - ψ z + γ z) ^ 2 ≤
      2 * eLpNorm (theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f) 2
          (wmeasX hΩ hq hsurj hne fun z => φ z - 2 * ψ z) ^ 2 +
        (1 / 2) * ∑ j, ∑ k, eLpNorm (fun y => dbarX hq j (f k) y - dbarX hq k (f j) y) 2
          (wmeasX hΩ hq hsurj hne φ) ^ 2 := by
  have T := twisted_estimate_X hΩ hq hfin hsurj hφ hψ (c := fun z => Real.exp (-γ z))
    (fun z => (Real.exp_pos _).le) hpos hf
  have hw1 : ContinuousOn (fun z => φ z - ψ z + γ z) Ω :=
    (hφ.continuousOn.sub hψ.continuousOn).add hγ
  have hw2 : ContinuousOn (fun z => φ z - 2 * ψ z) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have hθN : NiceX hq (theta12X hq (fun w => φ w - 2 * ψ w) (fun w => φ w - ψ w) f) := by
    refine NiceX.neg hq (NiceX.mul_left hq ?_ (NiceX.sum hq _ fun j => ?_))
    · exact smoothX_pullback hΩ hq (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (Real.contDiff_exp.comp_contDiffOn (hφ.sub (contDiffOn_const.mul hψ))))
    · exact NiceX.dzX hΩ hq (NiceX.mul_left hq (smoothX_wt hΩ hq (hφ.sub hψ)) (hf j)) j
  have hDN : ∀ j k, NiceX hq fun y => dbarX hq j (f k) y - dbarX hq k (f j) y := fun j k =>
    ((hf k).dbarX hΩ hq j).sub hq ((hf j).dbarX hΩ hq k)
  -- the left side
  have hLe : ∫ z, pushF q (fun x => Real.exp (-γ (q x)) * (∑ j, ‖f j x‖ ^ 2) *
      Real.exp (-(φ (q x) - ψ (q x)))) z =
      ∑ j, ∫ z, pushF q (fun x => ‖f j x‖ ^ 2 * Real.exp (-(φ (q x) - ψ (q x) + γ (q x)))) z := by
    rw [← integral_finsetSum _ fun j _ => integrable_normsq hΩ hq hfin (hf j) hw1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [← pushF_sum hfin]
    congr 1; funext x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Real.exp (-γ (q x)) * Real.exp (-(φ (q x) - ψ (q x))) =
        Real.exp (-(φ (q x) - ψ (q x) + γ (q x))) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination ‖f j x‖ ^ 2 * this
  rw [hLe] at T
  have T' := ENNReal.ofReal_le_ofReal T
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun z =>
      pushF_nonneg hfin (fun x => by positivity) z] at T'
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun z =>
      pushF_nonneg hfin (fun x => by positivity) z))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        integral_nonneg fun z => pushF_nonneg hfin (fun x => by positivity) z)),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      integral_nonneg fun z => pushF_nonneg hfin (fun x => by positivity) z] at T'
  have hinner : ∀ j, ENNReal.ofReal (∑ k, ∫ z, pushF q (fun x =>
      ‖dbarX hq j (f k) x - dbarX hq k (f j) x‖ ^ 2 * Real.exp (-φ (q x))) z) =
      ∑ k, ENNReal.ofReal (∫ z, pushF q (fun x =>
        ‖dbarX hq j (f k) x - dbarX hq k (f j) x‖ ^ 2 * Real.exp (-φ (q x))) z) := fun j =>
    ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun z =>
      pushF_nonneg hfin (fun x => by positivity) z
  simp only [hinner] at T'
  simp only [ofReal_integral_pushF_sq hΩ hq hfin hsurj hne (hf _) hw1,
    ofReal_integral_pushF_sq hΩ hq hfin hsurj hne hθN hw2,
    ofReal_integral_pushF_sq hΩ hq hfin hsurj hne (hDN _ _) hφ.continuousOn] at T'
  convert T' using 3
  · norm_num
  · rw [ENNReal.ofReal_div_of_pos two_pos]; simp

include hΩ hfin in
/-- **Convergence of sums of lifted pieces.** -/
lemma tendsto_lb_sum {m : ℕ} (S : Fin m → SheetCut hq) {w : (Fin n → ℂ) → ℝ}
    (hw : ContinuousOn w Ω) {l : Filter ℝ} {A : Fin m → ℝ → (Fin n → ℂ) → ℂ}
    {B : Fin m → (Fin n → ℂ) → ℂ}
    (hA : ∀ i, ∀ᶠ ε in l, AEStronglyMeasurable (A i ε) volume ∧
      tsupport (fun z => A i ε z - B i z) ⊆ (S i).W)
    (hB : ∀ i, AEStronglyMeasurable (B i) volume)
    (hconv : ∀ i, Tendsto (fun ε => eLpNorm (fun z => A i ε z - B i z) 2 (wmeas Ω w)) l (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (fun y => ∑ i, lb hq (S i).x (S i).W (A i ε) y -
      ∑ i, lb hq (S i).x (S i).W (B i) y) 2 (wmeasX hΩ hq hsurj hne w)) l (𝓝 0) := by
  have hsum : Tendsto (fun ε => ∑ i, eLpNorm (fun z => A i ε z - B i z) 2 (wmeas Ω w)) l
      (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hconv i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  have hall : ∀ᶠ ε in l, ∀ i, AEStronglyMeasurable (A i ε) volume ∧
      tsupport (fun z => A i ε z - B i z) ⊆ (S i).W := eventually_all.2 hA
  filter_upwards [hall] with ε hε
  have e : (fun y => ∑ i, lb hq (S i).x (S i).W (A i ε) y - ∑ i, lb hq (S i).x (S i).W (B i) y) =
      ∑ i, lb hq (S i).x (S i).W (fun z => A i ε z - B i z) := by
    funext y
    rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (lb_sub hq _ _ y).symm
  rw [e]
  refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact eLpNorm_lb hΩ hq hfin hsurj hne (S i).isOpen (S i).sub ((hε i).1.sub (hB i)) (hε i).2 hw

end RDom

end StableAdams.EtaleHomotopyType
