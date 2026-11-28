module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.Pompeiu.DbarEquationDisc

@[expose] public section

/-!
# Vanishing of `H¹(D, 𝒪)` for finite open covers of a disc

* `toBall R : ℂ → D_R` and `fromBall R : D_R → ℂ`: mutually inverse smooth maps (`w ↦ R w / √(1+|w|²)`).
* `exists_disc_partition`: a smooth partition of unity on the disc `D_R` subordinate to any finite open
  cover of `D_R` (supports closed in `D_R`), transported from `ℂ`.
* **`cech_disc`** (Forster 13.4): every holomorphic Čech 1-cocycle `(f i j)` on a finite open cover of
  `D_R` is a coboundary `f i j = g j - g i` with `g i` holomorphic on `U i`. Proof: the partition of
  unity gives smooth `g i = Σ_k ψ_k f_{k i}`, then the Dolbeault lemma corrects them.
-/

noncomputable section

open Complex Set Filter Topology Metric
open scoped ContDiff Manifold

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- `ℂ → D_R`, `w ↦ R w / √(1 + |w|²)`. -/
def toBall (R : ℝ) (w : ℂ) : ℂ := ((R / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w

/-- `D_R → ℂ`, `z ↦ z / √(R² - |z|²)`. -/
def fromBall (R : ℝ) (z : ℂ) : ℂ := ((1 / Real.sqrt (R ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * z

section maps

variable {R : ℝ} (hR : 0 < R)

lemma norm_toBall (w : ℂ) : ‖toBall R w‖ = |R| * ‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2) := by
  rw [toBall, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.2 (by positivity))]
  ring

include hR in
lemma toBall_mem (w : ℂ) : toBall R w ∈ ball (0 : ℂ) R := by
  rw [mem_ball, dist_zero_right, norm_toBall, abs_of_pos hR]
  have hs : ‖w‖ < Real.sqrt (1 + ‖w‖ ^ 2) := by
    have h1 : Real.sqrt (‖w‖ ^ 2) < Real.sqrt (1 + ‖w‖ ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h1
  rw [div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
  nlinarith

include hR in
lemma toBall_fromBall {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : toBall R (fromBall R z) = z := by
  rw [mem_ball, dist_zero_right] at hz
  have hpos : 0 < R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ht : 0 < Real.sqrt (R ^ 2 - ‖z‖ ^ 2) := Real.sqrt_pos.2 hpos
  have htsq : Real.sqrt (R ^ 2 - ‖z‖ ^ 2) ^ 2 = R ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
  have hn : ‖fromBall R z‖ ^ 2 = ‖z‖ ^ 2 / (R ^ 2 - ‖z‖ ^ 2) := by
    rw [fromBall, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, htsq]
    ring
  have h1 : 1 + ‖fromBall R z‖ ^ 2 = (R / Real.sqrt (R ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
    rw [hn, div_pow, htsq]; field_simp; ring
  rw [toBall, h1, Real.sqrt_sq (div_pos hR ht).le, fromBall, ← mul_assoc, ← Complex.ofReal_mul]
  rw [show R / (R / Real.sqrt (R ^ 2 - ‖z‖ ^ 2)) * (1 / Real.sqrt (R ^ 2 - ‖z‖ ^ 2)) = 1 by
    field_simp]
  simp

lemma contDiff_toBall : ContDiff ℝ ∞ (toBall R) := by
  have hs : ContDiff ℝ ∞ fun w : ℂ => Real.sqrt (1 + ‖w‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity
  have hq : ContDiff ℝ ∞ fun w : ℂ => R / Real.sqrt (1 + ‖w‖ ^ 2) :=
    contDiff_const.div hs fun w => (Real.sqrt_pos.2 (by positivity)).ne'
  exact (ofRealCLM.contDiff.comp hq).mul contDiff_id

lemma contDiffOn_fromBall : ContDiffOn ℝ ∞ (fromBall R) (ball 0 R) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ => Real.sqrt (R ^ 2 - ‖z‖ ^ 2)) (ball 0 R) := by
    refine (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.sqrt fun z hz => ?_
    rw [mem_ball, dist_zero_right] at hz
    have := norm_nonneg z
    nlinarith
  have hq : ContDiffOn ℝ ∞ (fun z : ℂ => 1 / Real.sqrt (R ^ 2 - ‖z‖ ^ 2)) (ball 0 R) := by
    refine contDiffOn_const.div hs fun z hz => (Real.sqrt_pos.2 ?_).ne'
    rw [mem_ball, dist_zero_right] at hz
    have := norm_nonneg z
    nlinarith
  exact (ofRealCLM.contDiff.comp_contDiffOn hq).mul contDiffOn_id

end maps

section cech

variable {ι : Type} [Fintype ι] {R : ℝ} (hR : 0 < R) (U : ι → Set ℂ) (hUo : ∀ i, IsOpen (U i))
  (hcov : ⋃ i, U i = ball (0 : ℂ) R)

include hR hUo hcov in
/-- **A smooth partition of unity on the disc subordinate to a finite open cover.** -/
theorem exists_disc_partition : ∃ ψ : ι → ℂ → ℝ, (∀ k, ContDiffOn ℝ ∞ (ψ k) (ball 0 R)) ∧
    (∀ z ∈ ball (0 : ℂ) R, ∑ k, ψ k z = 1) ∧
    ∀ k, ∀ z ∈ ball (0 : ℂ) R, z ∉ U k → ψ k =ᶠ[𝓝 z] 0 := by
  let V : ι → Set ℂ := fun k => toBall R ⁻¹' U k
  have hVo : ∀ k, IsOpen (V k) := fun k => (hUo k).preimage contDiff_toBall.continuous
  have hVc : (univ : Set ℂ) ⊆ ⋃ k, V k := fun w _ => by
    have := toBall_mem hR w
    rw [← hcov] at this
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ)) isClosed_univ V hVo hVc
  have hρs : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k => contMDiff_iff_contDiff.1 (ρ k).contMDiff
  have hfc : ∀ z ∈ ball (0 : ℂ) R, ContinuousAt (fromBall R) z := fun z hz =>
    (contDiffOn_fromBall.continuousOn).continuousAt (isOpen_ball.mem_nhds hz)
  refine ⟨fun k z => ρ k (fromBall R z), fun k => (hρs k).comp_contDiffOn contDiffOn_fromBall,
    fun z _ => ?_, fun k z hz hzU => ?_⟩
  · have := ρ.sum_eq_one (mem_univ (fromBall R z))
    rwa [finsum_eq_sum_of_fintype] at this
  · have hnot : fromBall R z ∉ tsupport (ρ k) := fun hm => by
      have := hρ k hm
      change toBall R (fromBall R z) ∈ U k at this
      rw [toBall_fromBall hR hz] at this
      exact hzU this
    have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
    exact (hfc z hz).eventually hev

include hR hUo hcov in
/-- **`H¹(D_R, 𝒪) = 0` for finite open covers** (Forster 13.4): every holomorphic Čech 1-cocycle is a
holomorphic coboundary. -/
theorem cech_disc (f : ι → ι → ℂ → ℂ) (hf : ∀ i j, DifferentiableOn ℂ (f i j) (U i ∩ U j))
    (hcoc : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, f i k z = f i j z + f j k z) :
    ∃ G : ι → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (G i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, f i j z = G j z - G i z := by
  classical
  obtain ⟨ψ, hψs, hψ1, hψ0⟩ := exists_disc_partition hR U hUo hcov
  have hUb : ∀ i, U i ⊆ ball (0 : ℂ) R := fun i => hcov ▸ subset_iUnion U i
  -- the smooth solutions
  let term : ι → ι → ℂ → ℂ := fun k i z => if z ∈ U k then (ψ k z : ℂ) * f k i z else 0
  let g : ι → ℂ → ℂ := fun i z => ∑ k, term k i z
  have hterm : ∀ k i, ContDiffOn ℝ ∞ (term k i) (U i) := fun k i z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hzk : z ∈ U k
    · have hopen : U k ∩ U i ∈ 𝓝 z := ((hUo k).inter (hUo i)).mem_nhds ⟨hzk, hz⟩
      have hψz : ContDiffAt ℝ ∞ (fun w => (ψ k w : ℂ)) z :=
        ofRealCLM.contDiff.contDiffAt.comp z ((hψs k).contDiffAt (isOpen_ball.mem_nhds (hUb i hz)))
      have hfz : ContDiffAt ℝ ∞ (f k i) z :=
        (contDiffOn_of_differentiableOn ((hUo k).inter (hUo i)) (hf k i)).contDiffAt hopen
      refine (hψz.mul hfz).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with w hw
      simp only [term, ite_eq_left hw.1]
    · have hev := hψ0 k z (hUb i hz) hzk
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with w hw
      simp only [term]
      split_ifs <;> simp [hw]
  have hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i) := fun i =>
    ContDiffOn.sum fun k _ => hterm k i
  have hgdiff : ∀ i j, ∀ z ∈ U i ∩ U j, g j z - g i z = f i j z := fun i j z hz => by
    simp only [g, ← Finset.sum_sub_distrib]
    have : ∀ k, term k j z - term k i z = (ψ k z : ℂ) * f i j z := fun k => by
      simp only [term]
      split_ifs with hk
      · rw [hcoc k i j z ⟨⟨hk, hz.1⟩, hz.2⟩]; ring
      · have h0 : ψ k z = 0 := (hψ0 k z (hUb i hz.1) hk).self_of_nhds
        simp [h0]
    simp only [this, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, hψ1 z (hUb i hz.1), Complex.ofReal_one, one_mul]
  -- the glued `∂̄`-form
  have hdbar_eq : ∀ i j, ∀ z ∈ U i ∩ U j, dbar (g i) z = dbar (g j) z := fun i j z hz => by
    have hop : U i ∩ U j ∈ 𝓝 z := ((hUo i).inter (hUo j)).mem_nhds hz
    have hdi : DifferentiableAt ℝ (g i) z :=
      ((hg i).contDiffAt ((hUo i).mem_nhds hz.1)).differentiableAt (by simp)
    have hdj : DifferentiableAt ℝ (g j) z :=
      ((hg j).contDiffAt ((hUo j).mem_nhds hz.2)).differentiableAt (by simp)
    have hev : g j - g i =ᶠ[𝓝 z] f i j := by
      filter_upwards [hop] with w hw
      exact hgdiff i j w hw
    have hfz : DifferentiableAt ℂ (f i j) z :=
      (hf i j z hz).differentiableAt hop
    have h0 := dbar_eq_zero_of_differentiableAt hfz
    rw [← dbar_eq_of_eventuallyEq hev, dbar_sub hdj hdi] at h0
    linear_combination -h0
  have hidx : ∀ z ∈ ball (0 : ℂ) R, ∃ i, z ∈ U i := fun z hz => by
    rw [← hcov] at hz; exact mem_iUnion.1 hz
  let idx : ℂ → ι := fun z => if h : z ∈ ball (0 : ℂ) R then (hidx z h).choose else
    (hidx 0 (by simpa using hR)).choose
  have hidx_mem : ∀ z ∈ ball (0 : ℂ) R, z ∈ U (idx z) := fun z hz => by
    simp only [idx, hz, dite_true]; exact (hidx z hz).choose_spec
  let ωf : ℂ → ℂ := fun z => dbar (g (idx z)) z
  have hωf_eq : ∀ i, ∀ z ∈ U i, ωf z = dbar (g i) z := fun i z hz =>
    hdbar_eq _ _ z ⟨hidx_mem z (hUb i hz), hz⟩
  have hdg : ∀ i, ContDiffOn ℝ ∞ (fun z => dbar (g i) z) (U i) := fun i =>
    dbarCLM.contDiff.comp_contDiffOn ((hg i).fderiv_of_isOpen (hUo i) (by simp))
  have hωf : ContDiffOn ℝ ∞ ωf (ball 0 R) := fun z hz => by
    have hzi := hidx_mem z hz
    refine (((hdg (idx z)).contDiffAt ((hUo _).mem_nhds hzi)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hUo (idx z)).mem_nhds hzi] with w hw
    exact hωf_eq _ w hw
  obtain ⟨h, hhs, hhd⟩ := exists_dbar_eq_on_ball hR hωf
  refine ⟨fun i z => g i z - h z, fun i z hz => ?_, fun i j z hz => ?_⟩
  · have hzb := hUb i hz
    have hdi : DifferentiableAt ℝ (g i) z :=
      ((hg i).contDiffAt ((hUo i).mem_nhds hz)).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ h z :=
      (hhs.contDiffAt (isOpen_ball.mem_nhds hzb)).differentiableAt (by simp)
    refine (differentiableAt_of_dbar_eq_zero (hdi.sub hdh) ?_).differentiableWithinAt
    change dbar (g i - h) z = 0
    rw [dbar_sub hdi hdh, hhd z hzb, hωf_eq i z hz, sub_self]
  · rw [← hgdiff i j z hz]
    ring

end cech

end Artin

end StableAdams.EtaleHomotopyType
