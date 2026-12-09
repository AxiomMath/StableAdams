module

public import StableAdams.Analysis.Complex.Polynomial.SimpleRootLocalHomeomorph
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homotopy.Lifting
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous root branches converging to a prescribed root

Let `φ : ℝ → ℂ[X]` be a continuous family of separable monic polynomials of degree `m > 0` whose coefficients
converge (as `s → ∞`) to those of a monic `φ∞` of degree `m`, and let `t₀` be a root of `φ∞` (possibly
multiple). Then (`exists_root_path`) there is a continuous `t : ℝ → ℂ` with `φ_s(t(s)) = 0` and `t(s) → t₀`.

* the root space over `ℝ` is a covering (`isCoveringMap_rootFst`: closed — the roots are bounded on compacts —,
  a local homeomorphism at simple roots `RootLocal.isLocalHomeomorph_rootFst`, finite fibres), so every root of
  `φ_0` continues to a global branch (lifting from the simply connected `ℝ`), and the `m` branches exhaust the
  roots;
* every continuous root branch converges to a root of `φ∞` (`tendsto_of_branch`: it stays eventually within any
  `ε` of the finite root set of `φ∞`, and by connectedness within one of the separated balls);
* some branch converges to `t₀` (the root of `φ_s` nearest to `t₀` tends to `t₀`).
-/

open Polynomial Topology Filter Set

namespace StableAdams.AlgebraicPermutativeCategories

namespace RootPath

/-- Cauchy's root bound for monic polynomials. -/
theorem norm_le_of_root {p : ℂ[X]} (hp : p.Monic) {t : ℂ} (ht : p.eval t = 0) :
    ‖t‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hlt := IsRoot.norm_lt_cauchyBound hp.ne_zero ht
  have hc : (cauchyBound p : ℝ) ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one, add_comm]
    refine add_le_add_right ?_ 1
    have : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
        ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => by positivity) hi
    refine (NNReal.coe_le_coe.2 this).trans (le_of_eq ?_)
    rw [NNReal.coe_sum]
    simp_rw [coe_nnnorm]
  exact (show (‖t‖ : ℝ) < cauchyBound p from by exact_mod_cast hlt).le.trans hc

variable {m : ℕ} {φ : ℝ → ℂ[X]} {φi : ℂ[X]}

/-- The root space over `ℝ`. -/
abbrev E (φ : ℝ → ℂ[X]) : Set (ℝ × ℂ) := RootLocal.RootSet φ (fun _ => (1 : ℂ))

lemma isClosed_E (hdeg : ∀ s, (φ s).natDegree = m) (hcoef : ∀ i, Continuous fun s => (φ s).coeff i) :
    IsClosed (E φ) := by
  have : E φ = {q | (φ q.1).eval q.2 = 0} := by
    ext q; simp [RootLocal.RootSet]
  rw [this]
  exact isClosed_eq (RootLocal.continuous_eval hdeg hcoef) continuous_const

/-- **The root space over `ℝ` is a covering.** -/
theorem isCoveringMap_rootFst (hmon : ∀ s, (φ s).Monic) (hdeg : ∀ s, (φ s).natDegree = m)
    (hcoef : ∀ i, Continuous fun s => (φ s).coeff i) (hsep : ∀ s, (φ s).Separable) :
    IsCoveringMap fun q : E φ => q.1.1 := by
  have hcont : Continuous fun q : E φ => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hproper : IsProperMap fun q : E φ => q.1.1 := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun s => 1 + ∑ i ∈ Finset.range m, ‖(φ s).coeff i‖)
      (Continuous.continuousOn (by fun_prop))
    let K' : Set (ℝ × ℂ) := (K ×ˢ Metric.closedBall 0 B) ∩ E φ
    have hK' : IsCompact K' := (hK.prod (isCompact_closedBall _ _)).inter_right (isClosed_E hdeg hcoef)
    have : (fun q : E φ => q.1.1) ⁻¹' K = Subtype.val ⁻¹' K' := by
      ext ⟨⟨s, t⟩, hq⟩
      simp only [mem_preimage, K', mem_inter_iff, mem_prod, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun hs => ⟨⟨hs, ?_⟩, hq⟩, fun h => h.1.1⟩
      have h1 := norm_le_of_root (hmon s) hq.1
      rw [hdeg] at h1
      exact h1.trans ((le_abs_self _).trans (by simpa using hB s hs))
    rw [this]
    exact (isClosed_E hdeg hcoef).isClosedEmbedding_subtypeVal.isCompact_preimage hK'
  refine isCoveringMap_iff_isCoveringMapOn_univ.2 (hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun s _ => ?_) ?_)
  · refine Set.Finite.of_finite_image (f := fun q : E φ => q.1.2) ?_ ?_
    · refine ((φ s).roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨⟨⟨s', t⟩, hq⟩, hs, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hs
      subst hs
      exact Multiset.mem_toFinset.2 ((mem_roots (hmon _).ne_zero).2 hq.1)
    · rintro ⟨⟨s₁, t₁⟩, h₁⟩ hs₁ ⟨⟨s₂, t₂⟩, h₂⟩ hs₂ he
      simp only [mem_preimage, mem_singleton_iff] at hs₁ hs₂
      simp only at he
      subst hs₁ hs₂ he
      rfl
  · have := RootLocal.isLocalHomeomorph_rootFst (h := fun _ => (1 : ℂ)) hmon hdeg hcoef continuous_const
      (fun q hq => (hsep q.1).eval₂_derivative_ne_zero (RingHom.id ℂ) hq.1)
    exact this.isLocalHomeomorphOn

lemma eval_eq_sum {p : ℂ[X]} (hp : p.natDegree = m) (t : ℂ) :
    p.eval t = ∑ i ∈ Finset.range (m + 1), p.coeff i * t ^ i :=
  eval_eq_sum_range' (by omega) t

/-- Evaluation converges along bounded arguments. -/
theorem tendsto_eval_sub (hdeg : ∀ s, (φ s).natDegree = m) (hdegi : φi.natDegree = m)
    (hlim : ∀ i, Tendsto (fun s => (φ s).coeff i) atTop (𝓝 (φi.coeff i))) {u : ℝ → ℂ} {B : ℝ}
    (hu : ∀ᶠ s in atTop, ‖u s‖ ≤ B) :
    Tendsto (fun s => (φ s).eval (u s) - φi.eval (u s)) atTop (𝓝 0) := by
  have ha : Tendsto (fun s => ∑ i ∈ Finset.range (m + 1), ‖(φ s).coeff i - φi.coeff i‖ * B ^ i) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (m + 1)) fun i _ =>
      ((tendsto_sub_nhds_zero_iff.2 (hlim i)).norm.mul_const (B ^ i))
    simpa using h
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [hu] with s hs
  rw [eval_eq_sum (hdeg s), eval_eq_sum hdegi, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs i) (norm_nonneg _)

/-- A uniform separation constant for a finite set. -/
lemma exists_sep (Z : Finset ℂ) : ∃ δ > 0, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 3 * δ ≤ ‖z - z'‖ := by
  classical
  set D := ((Z ×ˢ Z).filter (fun q => q.1 ≠ q.2)).image (fun q => ‖q.1 - q.2‖)
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 3, ?_, fun z hz z' hz' hne => ?_⟩
    · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 (D.min'_mem hD)
      have := (Finset.mem_filter.1 hq).2
      rw [← hq']
      have : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 this)
      positivity
    · have : ‖z - z'‖ ∈ D := Finset.mem_image.2 ⟨(z, z'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hne⟩, rfl⟩
      have := D.min'_le _ this
      linarith
  · refine ⟨1, one_pos, fun z hz z' hz' hne => absurd ⟨_, Finset.mem_image.2
      ⟨(z, z'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hne⟩, rfl⟩⟩ hD⟩

/-- **Every continuous root branch converges to a root of the limit polynomial.** -/
theorem tendsto_of_branch (hmon : ∀ s, (φ s).Monic) (hdeg : ∀ s, (φ s).natDegree = m) (hm : 0 < m)
    (hlim : ∀ i, Tendsto (fun s => (φ s).coeff i) atTop (𝓝 (φi.coeff i))) (hmoni : φi.Monic)
    (hdegi : φi.natDegree = m) {t : ℝ → ℂ} (ht : Continuous t) (hroot : ∀ s, (φ s).eval (t s) = 0) :
    ∃ z ∈ φi.roots.toFinset, Tendsto t atTop (𝓝 z) := by
  classical
  set Z := φi.roots.toFinset
  -- boundedness
  set B := 2 + ∑ i ∈ Finset.range m, ‖φi.coeff i‖
  have hbd : ∀ᶠ s in atTop, ‖t s‖ ≤ B := by
    have hs : Tendsto (fun s => ∑ i ∈ Finset.range m, ‖(φ s).coeff i‖) atTop
        (𝓝 (∑ i ∈ Finset.range m, ‖φi.coeff i‖)) :=
      tendsto_finsetSum _ fun i _ => (hlim i).norm
    filter_upwards [hs.eventually (gt_mem_nhds (lt_add_one (∑ i ∈ Finset.range m, ‖φi.coeff i‖)))] with s hs'
    have := norm_le_of_root (hmon s) (hroot s)
    rw [hdeg] at this
    simp only [B]; linarith
  have hev : Tendsto (fun s => φi.eval (t s)) atTop (𝓝 0) := by
    have := (tendsto_eval_sub hdeg hdegi hlim hbd).neg
    simp only [hroot, zero_sub, neg_neg, neg_zero] at this
    exact this
  have hnear : ∀ ε > 0, ∀ᶠ s in atTop, ∃ z ∈ Z, ‖t s - z‖ < ε := by
    intro ε hε
    filter_upwards [hev.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε ^ m by rw [norm_zero]; positivity))]
      with s hs
    obtain ⟨r, hr, hr'⟩ := RootLocal.exists_root_norm_pow_le hmoni (by omega) (t s)
    refine ⟨r, Multiset.mem_toFinset.2 hr, ?_⟩
    rw [hdegi] at hr'
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by omega)).1 (hr'.trans_lt hs)
  obtain ⟨δ, hδ, hsep⟩ := exists_sep Z
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hnear δ hδ)
  obtain ⟨z₀, hz₀, hz₀'⟩ := hs₁ s₁ le_rfl
  -- the branch stays near `z₀`
  have hstay : ∀ s ≥ s₁, ‖t s - z₀‖ < δ := by
    let f : ℝ → Bool := fun s => decide (‖t s - z₀‖ < δ)
    have hloc : ∀ s ≥ s₁, ∀ᶠ s' in 𝓝 s, f s' = f s := by
      intro s hs
      obtain ⟨z, hz, hz'⟩ := hs₁ s hs
      have hcz : ∀ᶠ s' in 𝓝 s, ‖t s' - z‖ < δ :=
        (ht.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hz')
      by_cases hzz : z = z₀
      · subst hzz
        filter_upwards [hcz] with s' hs'
        simp [f, hs', hz']
      · have hfar : ∀ w, ‖w - z‖ < δ → ¬ ‖w - z₀‖ < δ := fun w hw hw' => by
          have := hsep z hz z₀ hz₀ hzz
          have : ‖z - z₀‖ ≤ ‖w - z‖ + ‖w - z₀‖ := by
            calc ‖z - z₀‖ = ‖(w - z₀) - (w - z)‖ := by ring_nf
              _ ≤ ‖w - z₀‖ + ‖w - z‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          linarith
        filter_upwards [hcz] with s' hs'
        simp [f, hfar _ hs', hfar _ hz']
    have hcont : ContinuousOn f (Ici s₁) := fun s hs =>
      ((continuousAt_const (y := f s)).congr (by
        filter_upwards [hloc s hs] with s' hs'; exact hs'.symm)).continuousWithinAt
    intro s hs
    have := (isPreconnected_Ici (a := s₁)).constant (Y := Bool) hcont hs (Set.mem_Ici.2 le_rfl)
    simpa [f, hz₀'] using this
  refine ⟨z₀, hz₀, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hnear (min ε δ) (lt_min hε hδ), eventually_ge_atTop s₁] with s ⟨z, hz, hz'⟩ hs
  have h1 := hstay s hs
  have hzz : z = z₀ := by
    by_contra hne
    have := hsep z hz z₀ hz₀ hne
    have : ‖z - z₀‖ ≤ ‖t s - z‖ + ‖t s - z₀‖ := by
      calc ‖z - z₀‖ = ‖(t s - z₀) - (t s - z)‖ := by ring_nf
        _ ≤ ‖t s - z₀‖ + ‖t s - z‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith [min_le_right ε δ]
  subst hzz
  rw [dist_eq_norm]
  exact hz'.trans_le (min_le_left _ _)

/-- **A continuous root branch converging to a prescribed root of the limit polynomial.** -/
theorem exists_root_path (hmon : ∀ s, (φ s).Monic) (hdeg : ∀ s, (φ s).natDegree = m) (hm : 0 < m)
    (hcoef : ∀ i, Continuous fun s => (φ s).coeff i) (hsep : ∀ s, (φ s).Separable)
    (hlim : ∀ i, Tendsto (fun s => (φ s).coeff i) atTop (𝓝 (φi.coeff i))) (hmoni : φi.Monic)
    (hdegi : φi.natDegree = m) {t₀ : ℂ} (ht₀ : φi.eval t₀ = 0) :
    ∃ t : ℝ → ℂ, Continuous t ∧ (∀ s, (φ s).eval (t s) = 0) ∧ Tendsto t atTop (𝓝 t₀) := by
  classical
  have hcov := isCoveringMap_rootFst hmon hdeg hcoef hsep
  set Z₀ := (φ 0).roots.toFinset
  have hmem : ∀ a ∈ Z₀, ((0 : ℝ), a) ∈ E φ := fun a ha =>
    ⟨(mem_roots (hmon 0).ne_zero).1 (Multiset.mem_toFinset.1 ha), one_ne_zero⟩
  have hlift : ∀ a ∈ Z₀, ∃ F : C(ℝ, E φ), (F 0).1 = (0, a) ∧
      (fun q : E φ => q.1.1) ∘ F = ContinuousMap.id ℝ := fun a ha => by
    obtain ⟨F, hF0, hFp⟩ := (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ℝ) 0 ⟨(0, a), hmem a ha⟩
      rfl).exists
    exact ⟨F, by rw [hF0], hFp⟩
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_root (φ 0) (by
    rw [degree_eq_natDegree (hmon 0).ne_zero, hdeg]; exact_mod_cast hm.ne')
  have : Nonempty C(ℝ, E φ) := ⟨ContinuousMap.const ℝ ⟨(0, a₀), ha₀, one_ne_zero⟩⟩
  choose! F hF0 hFp using hlift
  have hbase : ∀ a ∈ Z₀, ∀ s, (F a s).1.1 = s := fun a ha s => congrFun (hFp a ha) s
  set br : ℂ → ℝ → ℂ := fun a s => (F a s).1.2
  have hbrc : ∀ a, Continuous (br a) := fun a => continuous_snd.comp (continuous_subtype_val.comp (F a).continuous)
  have hbrr : ∀ a ∈ Z₀, ∀ s, (φ s).eval (br a s) = 0 := fun a ha s => by
    have := (F a s).2.1
    rwa [hbase a ha] at this
  have hdist : ∀ a ∈ Z₀, ∀ a' ∈ Z₀, ∀ s, br a s = br a' s → a = a' := by
    intro a ha a' ha' s h
    have heq : F a s = F a' s := Subtype.ext (Prod.ext (by rw [hbase a ha, hbase a' ha']) h)
    have := hcov.eq_of_comp_eq (F a).continuous (F a').continuous (by rw [hFp a ha, hFp a' ha']) s heq
    have h0 := congrArg Subtype.val (congrFun this 0)
    rw [hF0 a ha, hF0 a' ha'] at h0
    exact (Prod.ext_iff.1 h0).2
  have hcard0 : Z₀.card = m := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep 0)), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hexh : ∀ s, ∀ r, (φ s).eval r = 0 → ∃ a ∈ Z₀, br a s = r := by
    intro s r hr
    have hinj : Set.InjOn (fun a => br a s) (Z₀ : Set ℂ) := fun a ha a' ha' h => hdist a ha a' ha' s h
    have hsub : Z₀.image (fun a => br a s) ⊆ (φ s).roots.toFinset := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((mem_roots (hmon s).ne_zero).2 (hbrr a ha s))
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hinj, hcard0, ← hdeg s]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _))
    have : r ∈ Z₀.image (fun a => br a s) := by
      rw [heq]; exact Multiset.mem_toFinset.2 ((mem_roots (hmon s).ne_zero).2 hr)
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
    exact ⟨a, ha, h⟩
  -- every branch converges
  have hconv : ∀ a ∈ Z₀, ∃ z ∈ φi.roots.toFinset, Tendsto (br a) atTop (𝓝 z) := fun a ha =>
    tendsto_of_branch hmon hdeg hm hlim hmoni hdegi (hbrc a) (hbrr a ha)
  choose! z hz hzt using hconv
  -- some branch converges to `t₀`
  have hex : ∃ a ∈ Z₀, z a = t₀ := by
    by_contra hne
    push Not at hne
    have hZ0 : Z₀.Nonempty := Finset.card_pos.1 (hcard0 ▸ hm)
    obtain ⟨a₁, ha₁, hmin⟩ := Z₀.exists_min_image (fun a => ‖z a - t₀‖) hZ0
    set η := ‖z a₁ - t₀‖
    have hη : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (hne a₁ ha₁))
    have h1 : ∀ᶠ s in atTop, ∀ a ∈ Z₀, ‖br a s - z a‖ < η / 2 := (eventually_all_finset Z₀).2 fun a ha => by
      have := Metric.tendsto_nhds.1 (hzt a ha) (η / 2) (by positivity)
      simpa [dist_eq_norm] using this
    have h2 : ∀ᶠ s in atTop, ‖(φ s).eval t₀‖ < (η / 2) ^ m := by
      have := tendsto_eval_sub hdeg hdegi hlim (u := fun _ => t₀) (B := ‖t₀‖) (Eventually.of_forall fun _ => le_rfl)
      simp only [ht₀, sub_zero] at this
      have := this.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < (η / 2) ^ m by rw [norm_zero]; positivity))
      simpa using this
    obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
    obtain ⟨r, hr, hr'⟩ := RootLocal.exists_root_norm_pow_le (hmon s) (by rw [hdeg]; exact hm) t₀
    obtain ⟨a, ha, rfl⟩ := hexh s r ((mem_roots (hmon s).ne_zero).1 hr)
    rw [hdeg] at hr'
    have hfar : η / 2 < ‖t₀ - br a s‖ := by
      have := hmin a ha
      have : ‖z a - t₀‖ ≤ ‖br a s - z a‖ + ‖t₀ - br a s‖ := by
        calc ‖z a - t₀‖ = ‖-(br a s - z a) - (t₀ - br a s)‖ := by ring_nf
          _ ≤ ‖br a s - z a‖ + ‖t₀ - br a s‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
      linarith [hs1 a ha]
    have := pow_lt_pow_left₀ hfar (by positivity) (by omega : m ≠ 0)
    linarith
  obtain ⟨a, ha, hza⟩ := hex
  exact ⟨br a, hbrc a, hbrr a ha, hza ▸ hzt a ha⟩

end RootPath

end StableAdams.AlgebraicPermutativeCategories
