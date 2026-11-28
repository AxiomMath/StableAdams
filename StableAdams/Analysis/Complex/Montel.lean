module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import StableAdams.Analysis.Complex.BergmanSpace.AreaMeanValue
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Montel's theorem

* **`montel`**: let `K` be compact, `δ > 0`, and let `fₙ` be holomorphic on `L = cthickening (2δ) K`
  with `|fₙ| ≤ M` on `L`. Then some subsequence of `fₙ` converges uniformly on `K`.
  The Cauchy estimates give `|fₙ'| ≤ M/δ` on `cthickening δ K`, so the family is equicontinuous on
  `K`; then Arzelà–Ascoli applies.
-/

noncomputable section

open Complex Set Filter Topology Metric
open scoped BoundedContinuousFunction

namespace StableAdams.EtaleHomotopyType

namespace Artin

section montel

variable {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) {f : ℕ → ℂ → ℂ}
  (hf : ∀ n, DifferentiableOn ℂ (f n) (cthickening (2 * δ) K)) {M : ℝ}
  (hM : ∀ n, ∀ w ∈ cthickening (2 * δ) K, ‖f n w‖ ≤ M)

include hδ in
lemma closedBall_sub_two (w : ℂ) (hw : w ∈ cthickening δ K) :
    closedBall w δ ⊆ cthickening (2 * δ) K := by
  refine (closedBall_subset_cthickening hw δ).trans ?_
  have := cthickening_cthickening_subset hδ.le hδ.le K
  rwa [show δ + δ = 2 * δ by ring] at this

include hδ hf hM in
lemma norm_deriv_le_montel (n : ℕ) (w : ℂ) (hw : w ∈ cthickening δ K) :
    ‖deriv (f n) w‖ ≤ M / δ := by
  have hsub := closedBall_sub_two hδ w hw
  have hd : DiffContOnCl ℂ (f n) (ball w δ) :=
    ⟨((hf n).mono hsub).mono ball_subset_closedBall,
      ((hf n).continuousOn.mono hsub).mono (closure_ball_subset_closedBall)⟩
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd fun z hz =>
    hM n z (hsub (sphere_subset_closedBall hz))

include hδ hf hM in
lemma lipschitz_montel (n : ℕ) {w w' : ℂ} (hw : w ∈ K) (hw' : w' ∈ ball w δ) :
    ‖f n w' - f n w‖ ≤ M / δ * ‖w' - w‖ := by
  have hball : ball w δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hw δ)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => ?_)
    (fun x hx => norm_deriv_le_montel hδ hf hM n x (hball hx)) (convex_ball w δ)
    (mem_ball_self hδ) hw'
  have hnb : cthickening (2 * δ) K ∈ 𝓝 x := by
    refine Filter.mem_of_superset (ball_mem_nhds x hδ) ?_
    intro y hy
    refine closedBall_sub_two hδ x (hball hx) ?_
    exact (mem_ball.1 hy).le
  exact ((hf n) x (mem_of_mem_nhds hnb)).differentiableAt hnb

include hK hδ hf hM in
/-- **Montel's theorem** (uniformly bounded families): a subsequence converges uniformly on `K`. -/
theorem montel : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → ℂ,
    TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  classical
  by_cases hKe : K = ∅
  · exact ⟨id, strictMono_id, 0, by simp [hKe, TendstoUniformlyOn]⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hKe
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKL : K ⊆ cthickening (2 * δ) K := self_subset_cthickening K
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 x₀ (hKL hx₀))
  let F : ℕ → (K →ᵇ ℂ) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f n x, (hf n).continuousOn.comp_continuous continuous_subtype_val fun x => hKL x.2⟩
  have hFapp : ∀ n (x : K), F n x = f n x := fun _ _ => rfl
  let A : Set (K →ᵇ ℂ) := range F
  have hin : ∀ (g : K →ᵇ ℂ) (x : K), g ∈ A → g x ∈ closedBall (0 : ℂ) M := by
    rintro _ x ⟨n, rfl⟩
    rw [mem_closedBall, dist_zero_right, hFapp]
    exact hM n x (hKL x.2)
  have H : Equicontinuous ((↑) : A → K → ℂ) := fun x => by
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    set c : ℝ := M / δ + 1
    have hc : 0 < c := by positivity
    refine ⟨min δ (ε / c), lt_min hδ (div_pos hε hc), fun y hy a => ?_⟩
    obtain ⟨n, hn⟩ := a.2
    have hyb : (y : ℂ) ∈ ball (x : ℂ) δ := by
      rw [mem_ball]; exact lt_of_lt_of_le hy (min_le_left _ _)
    have hlip := lipschitz_montel hδ hf hM n x.2 hyb
    change dist ((a : K →ᵇ ℂ) x) ((a : K →ᵇ ℂ) y) < ε
    rw [← hn, hFapp, hFapp, dist_eq_norm, norm_sub_rev]
    have hdist : ‖(y : ℂ) - x‖ < ε / c := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
    calc ‖f n y - f n x‖ ≤ M / δ * ‖(y : ℂ) - x‖ := hlip
      _ ≤ c * ‖(y : ℂ) - x‖ := by gcongr; linarith
      _ < c * (ε / c) := by gcongr
      _ = ε := by field_simp
  have hc := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
    (isCompact_closedBall _ _) A hin H
  obtain ⟨a, -, φ, hφ, htend⟩ := hc.tendsto_subseq (x := F) fun n => subset_closure ⟨n, rfl⟩
  have htu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 htend
  refine ⟨φ, hφ, fun w => if h : w ∈ K then a ⟨w, h⟩ else 0, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hg : ((fun w => if h : w ∈ K then a ⟨w, h⟩ else 0) ∘ ((↑) : K → ℂ)) = ⇑a := by
    funext x
    simp [x.2]
  rw [hg]
  exact htu

end montel

open MeasureTheory in
open scoped Real in
/-- **Montel's theorem for `L²`-bounded families**: holomorphic `fₙ` on an open `U` with
`∫_U |fₙ|² ≤ M` have a subsequence converging uniformly on any compact `K ⊆ U`. -/
theorem montel_L2 {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hint : ∀ n, IntegrableOn (fun w => ‖f n w‖ ^ 2) U)
    {M : ℝ} (hM : ∀ n, ∫ w in U, ‖f n w‖ ^ 2 ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  set δ := δ₀ / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have h3 : cthickening (3 * δ) K ⊆ U := by rw [hδdef, show 3 * (δ₀ / 3) = δ₀ by ring]; exact hsub
  have hcb : ∀ w ∈ cthickening (2 * δ) K, closedBall w δ ⊆ U := fun w hw => by
    refine ((closedBall_subset_cthickening hw δ).trans ?_).trans h3
    have := cthickening_cthickening_subset hδ.le (by positivity : (0 : ℝ) ≤ 2 * δ) K
    rwa [show δ + 2 * δ = 3 * δ by ring] at this
  have h2U : cthickening (2 * δ) K ⊆ U := fun w hw => hcb w hw (mem_closedBall_self hδ.le)
  set M' : ℝ := Real.sqrt (M / (π * δ ^ 2))
  refine montel hK hδ (fun n => (hf n).mono h2U) (M := M') fun n w hw => ?_
  have hb := bergman_sq hδ ((hf n).mono (hcb w hw))
  have hle : ∫ v in ball w δ, ‖f n v‖ ^ 2 ≤ M :=
    (setIntegral_mono_set (hint n) (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall (ball_subset_closedBall.trans (hcb w hw)))).trans (hM n)
  have hpos : 0 < π * δ ^ 2 := by positivity
  have hsq : ‖f n w‖ ^ 2 ≤ M / (π * δ ^ 2) := by
    rw [le_div_iff₀ hpos]; nlinarith
  calc ‖f n w‖ = Real.sqrt (‖f n w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ M' := Real.sqrt_le_sqrt hsq

end Artin

end StableAdams.EtaleHomotopyType
