module

import all Mathlib.Algebra.Polynomial.Eval.Defs
import all Mathlib.Analysis.Complex.Norm
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Defs.Filter
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.RootContinuity
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Delineability of real polynomial families

Let `P : T → ℝ[X]` have continuous coefficients, constant degree, and a constant number of
distinct complex roots. Then near every parameter the distinct real roots move continuously and
in order (`local_real_roots`), and over a preconnected parameter space they are given by
finitely many continuous, strictly ordered functions (`delineable`).
-/

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- The complexification of a real polynomial. -/
abbrev pC (p : ℝ[X]) : ℂ[X] := p.map Complex.ofRealHom

/-- Distinct complex roots. -/
def cRoots (p : ℝ[X]) : Finset ℂ := (pC p).roots.toFinset

/-- Distinct real roots. -/
def rRoots (p : ℝ[X]) : Finset ℝ := p.roots.toFinset

lemma pC_coeff (p : ℝ[X]) (k : ℕ) : (pC p).coeff k = (p.coeff k : ℂ) := coeff_map _ _

lemma pC_natDegree (p : ℝ[X]) : (pC p).natDegree = p.natDegree :=
  natDegree_map _

lemma pC_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : pC p ≠ 0 :=
  (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).2 hp

lemma isRoot_pC_ofReal (p : ℝ[X]) (x : ℝ) : (pC p).IsRoot (x : ℂ) ↔ p.IsRoot x := by
  rw [IsRoot, IsRoot, show (x : ℂ) = Complex.ofRealHom x from rfl, eval_map_apply]
  exact ⟨fun h => Complex.ofReal_injective (by simpa using h), fun h => by simp [h]⟩

lemma eval_pC_conj (p : ℝ[X]) (w : ℂ) : (pC p).eval (conj w) = conj ((pC p).eval w) := by
  rw [eval_map, eval_map]
  rw [show conj (eval₂ Complex.ofRealHom w p) = (starRingEnd ℂ) (eval₂ Complex.ofRealHom w p)
    from rfl, hom_eval₂]
  congr 1

lemma isRoot_pC_conj {p : ℝ[X]} {w : ℂ} (h : (pC p).IsRoot w) : (pC p).IsRoot (conj w) := by
  rw [IsRoot, eval_pC_conj, h.eq_zero, map_zero]

lemma mem_cRoots {p : ℝ[X]} (hp : p ≠ 0) {w : ℂ} : w ∈ cRoots p ↔ (pC p).IsRoot w := by
  rw [cRoots, Multiset.mem_toFinset, mem_roots (pC_ne_zero hp)]

lemma mem_rRoots {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} : x ∈ rRoots p ↔ p.IsRoot x := by
  rw [rRoots, Multiset.mem_toFinset, mem_roots hp]

lemma exists_pos_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε (f a), lt_min hε (hf a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- A separation radius for the distinct complex roots of a polynomial, smaller than the
imaginary part of every non-real root. -/
lemma exists_sep (Z : Finset ℂ) :
    ∃ ε₀ > 0, (∀ z ∈ Z, ∀ w ∈ Z, z ≠ w → 2 * ε₀ ≤ dist z w) ∧
      (∀ z ∈ Z, z.im ≠ 0 → ε₀ ≤ |z.im|) := by
  classical
  obtain ⟨ε₁, h₁, hs₁⟩ := exists_pos_le ((Z ×ˢ Z).filter fun q => q.1 ≠ q.2)
    (fun q => dist q.1 q.2 / 2) (fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact half_pos (dist_pos.2 hq.2))
  obtain ⟨ε₂, h₂, hs₂⟩ := exists_pos_le (Z.filter fun z => z.im ≠ 0) (fun z => |z.im|)
    (fun z hz => abs_pos.2 (Finset.mem_filter.1 hz).2)
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun z hz w hw hzw => ?_, fun z hz him => ?_⟩
  · have := hs₁ (z, w) (by simp [hz, hw, hzw])
    have := min_le_left ε₁ ε₂
    simp only at *
    linarith
  · exact (min_le_right _ _).trans (hs₂ z (Finset.mem_filter.2 ⟨hz, him⟩))

section local_roots

variable {T : Type*} [TopologicalSpace T] (P : T → ℝ[X]) {d k : ℕ}

/-- Eventual coefficient closeness from continuity of the coefficients. -/
lemma eventually_coeff_close (hcont : ∀ i, Continuous fun a => (P a).coeff i)
    (hdeg : ∀ a, (P a).natDegree = d) (a₀ : T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 a₀, ∀ i, ‖(pC (P a)).coeff i - (pC (P a₀)).coeff i‖ < δ := by
  have h : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Finset.range (d + 1),
      ‖(pC (P a)).coeff i - (pC (P a₀)).coeff i‖ < δ := by
    rw [Filter.eventually_all_finset]
    intro i _
    have hc : Continuous fun a => (pC (P a)).coeff i := by
      simp_rw [pC_coeff]; exact Complex.continuous_ofReal.comp (hcont i)
    have := (hc.tendsto a₀)
    rw [tendsto_iff_norm_sub_tendsto_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [h] with a ha i
  by_cases hi : i ≤ d
  · exact ha i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · push Not at hi
    rw [coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hdeg]; exact hi),
      coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hdeg]; exact hi), sub_zero, norm_zero]
    exact hδ

/-- **Local continuity and order of the real roots.** -/
theorem local_real_roots (hcont : ∀ i, Continuous fun a => (P a).coeff i)
    (hdeg : ∀ a, (P a).natDegree = d) (hne : ∀ a, P a ≠ 0)
    (hdist : ∀ a, (cRoots (P a)).card = k) (a₀ : T) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ a in 𝓝 a₀,
      ∃ σ : ℝ → ℝ, (∀ r ∈ rRoots (P a₀), σ r ∈ rRoots (P a) ∧ |σ r - r| < ε) ∧
        (∀ y ∈ rRoots (P a), ∃ r ∈ rRoots (P a₀), σ r = y) ∧
        StrictMonoOn σ (rRoots (P a₀)) := by
  classical
  set Z := cRoots (P a₀)
  obtain ⟨ε₀, hε₀, hsep₀, him₀⟩ := exists_sep Z
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  have hp0 : pC (P a₀) ≠ 0 := pC_ne_zero (hne a₀)
  have hsep : ∀ z ∈ (pC (P a₀)).roots, ∀ w ∈ (pC (P a₀)).roots, z ≠ w → 2 * ε ≤ dist z w := by
    intro z hz w hw hzw
    have := hsep₀ z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw
    linarith
  obtain ⟨δ, hδ, hnear⟩ := roots_near hp0 hε hsep
  filter_upwards [eventually_coeff_close P hcont hdeg a₀ hδ] with a ha
  obtain ⟨hcount, hall⟩ := hnear (pC (P a)) (by rw [pC_natDegree, pC_natDegree, hdeg, hdeg]) ha
  set W := cRoots (P a)
  have hmemZ : ∀ z, z ∈ Z ↔ (pC (P a₀)).IsRoot z := fun z => mem_cRoots (hne a₀)
  have hmemW : ∀ w, w ∈ W ↔ (pC (P a)).IsRoot w := fun w => mem_cRoots (hne a)
  -- every ball about a root of `P a₀` contains a root of `P a`
  have hex : ∀ z ∈ Z, ∃ w ∈ W, dist w z < ε := by
    intro z hz
    have hz' : z ∈ (pC (P a₀)).roots := Multiset.mem_toFinset.1 hz
    have hpos : 0 < ballCount (pC (P a)) z ε := by
      rw [hcount z hz']; exact Multiset.count_pos.2 hz'
    obtain ⟨w, hw, hwz⟩ := Multiset.countP_pos.1 hpos
    exact ⟨w, Multiset.mem_toFinset.2 hw, hwz⟩
  choose! F hFW hFd using hex
  -- balls are disjoint
  have hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ w, dist w z < ε → dist w z' < ε → z = z' := by
    intro z hz z' hz' w h1 h2
    by_contra hne'
    have := hsep₀ z hz z' hz' hne'
    have := dist_triangle_left z z' w
    linarith
  have hinj : Set.InjOn F Z := by
    intro z hz z' hz' h
    exact hdisj z hz z' hz' (F z) (hFd z hz) (h ▸ hFd z' hz')
  have hcard : W.card ≤ Z.card := by rw [hdist a, hdist a₀]
  have hsurj : ∀ w ∈ W, ∃ z ∈ Z, F z = w := by
    intro w hw
    obtain ⟨z, hz, h⟩ := Finset.surj_on_of_inj_on_of_card_le (fun z _ => F z)
      (fun z hz => hFW z hz) (fun z z' hz hz' h => hinj hz hz' h) hcard w hw
    exact ⟨z, hz, h.symm⟩
  have huniq : ∀ z ∈ Z, ∀ w ∈ W, dist w z < ε → w = F z := by
    intro z hz w hw hwz
    obtain ⟨z₁, hz₁, rfl⟩ := hsurj w hw
    rw [hdisj z hz z₁ hz₁ (F z₁) hwz (hFd z₁ hz₁)]
  -- real roots go to real roots
  have hreal : ∀ z ∈ Z, z.im = 0 → (F z).im = 0 := by
    intro z hz hzr
    have hcw : conj (F z) ∈ W := (hmemW _).2 (isRoot_pC_conj ((hmemW _).1 (hFW z hz)))
    have hzc : conj z = z := Complex.conj_eq_iff_im.2 hzr
    have hd : dist (conj (F z)) z < ε := by
      have h := Complex.dist_conj_conj (F z) z
      rw [hzc] at h
      rw [h]; exact hFd z hz
    have := huniq z hz _ hcw hd
    exact Complex.conj_eq_iff_im.1 this
  have hnreal : ∀ z ∈ Z, z.im ≠ 0 → ∀ w : ℂ, dist w z < ε → w.im ≠ 0 := by
    intro z hz hzr w hwz hw
    have h1 := him₀ z hz hzr
    have h2 : |w.im - z.im| ≤ dist w z := by
      rw [Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
    rw [hw, zero_sub, abs_neg] at h2
    linarith
  have hR₀ : ∀ r : ℝ, r ∈ rRoots (P a₀) ↔ (r : ℂ) ∈ Z := fun r => by
    rw [mem_rRoots (hne a₀), hmemZ, isRoot_pC_ofReal]
  have hRa : ∀ r : ℝ, r ∈ rRoots (P a) ↔ (r : ℂ) ∈ W := fun r => by
    rw [mem_rRoots (hne a), hmemW, isRoot_pC_ofReal]
  have hFre : ∀ r ∈ rRoots (P a₀), ((F r).re : ℂ) = F r := fun r hr =>
    Complex.ext (by simp) (by simp [hreal _ ((hR₀ r).1 hr) (Complex.ofReal_im r)])
  refine ⟨fun r => (F r).re, fun r hr => ⟨?_, ?_⟩, fun y hy => ?_, ?_⟩
  · rw [hRa, hFre r hr]; exact hFW _ ((hR₀ r).1 hr)
  · have h1 := hFd _ ((hR₀ r).1 hr)
    have h2 : |(F r).re - r| ≤ dist (F r) r := by
      rw [Complex.dist_eq]
      calc |(F r).re - r| = |(F r - r).re| := by simp
        _ ≤ ‖F r - r‖ := Complex.abs_re_le_norm _
    linarith
  · obtain ⟨z, hz, hzF⟩ := hsurj _ ((hRa y).1 hy)
    have hzr : z.im = 0 := by
      by_contra hzr
      exact hnreal z hz hzr (y : ℂ) (hzF ▸ hFd z hz) (Complex.ofReal_im y)
    have hzeq : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzr])
    refine ⟨z.re, (hR₀ _).2 (hzeq ▸ hz), ?_⟩
    simp only
    rw [hzeq, hzF, Complex.ofReal_re]
  · intro r hr r' hr' hlt
    simp only
    have hd := hsep₀ _ ((hR₀ r).1 hr) _ ((hR₀ r').1 hr') (by exact_mod_cast hlt.ne)
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.2 hlt)] at hd
    have e1 : |(F r).re - r| < ε := by
      have h1 := hFd _ ((hR₀ r).1 hr)
      have h2 : |(F r).re - r| ≤ dist (F r) r := by
        rw [Complex.dist_eq]
        calc |(F r).re - r| = |(F r - r).re| := by simp
          _ ≤ ‖F r - r‖ := Complex.abs_re_le_norm _
      linarith
    have e2 : |(F r').re - r'| < ε := by
      have h1 := hFd _ ((hR₀ r').1 hr')
      have h2 : |(F r').re - r'| ≤ dist (F r') r' := by
        rw [Complex.dist_eq]
        calc |(F r').re - r'| = |(F r' - r').re| := by simp
          _ ≤ ‖F r' - r'‖ := Complex.abs_re_le_norm _
      linarith
    rw [abs_lt] at e1 e2
    linarith

end local_roots

/-- **Delineability.** Over a preconnected parameter space, a real polynomial family with
continuous coefficients, constant degree and constantly many distinct complex roots has its real
roots given by finitely many continuous, strictly ordered functions. -/
theorem delineable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (P : T → ℝ[X]) {d k : ℕ}
    (hcont : ∀ i, Continuous fun a => (P a).coeff i) (hdeg : ∀ a, (P a).natDegree = d)
    (hne : ∀ a, P a ≠ 0) (hdist : ∀ a, (cRoots (P a)).card = k) :
    ∃ r : ℕ, ∃ ξ : Fin r → T → ℝ, (∀ j, Continuous (ξ j)) ∧ (∀ a, StrictMono fun j => ξ j a) ∧
      ∀ a y, (P a).IsRoot y ↔ ∃ j, ξ j a = y := by
  classical
  have hloc := local_real_roots P hcont hdeg hne hdist
  -- the number of real roots is locally constant
  have hlc : IsLocallyConstant fun a => (rRoots (P a)).card := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a₀
    obtain ⟨ε₀, hε₀, h⟩ := hloc a₀
    filter_upwards [h ε₀ hε₀ le_rfl] with a ⟨σ, hσ, hsurj, hmono⟩
    have himg : (rRoots (P a₀)).image σ = rRoots (P a) := by
      ext y
      simp only [Finset.mem_image]
      exact ⟨fun ⟨r, hr, h⟩ => h ▸ (hσ r hr).1, fun hy => hsurj y hy⟩
    rw [← himg, Finset.card_image_of_injOn hmono.injOn]
  by_cases hT : Nonempty T
  · obtain ⟨b⟩ := hT
    set r := (rRoots (P b)).card
    have hr : ∀ a, (rRoots (P a)).card = r := fun a => hlc.apply_eq_of_preconnectedSpace a b
    let ξ : Fin r → T → ℝ := fun j a => (rRoots (P a)).orderEmbOfFin (hr a) j
    refine ⟨r, ξ, fun j => ?_, fun a => (rRoots (P a)).orderEmbOfFin (hr a) |>.strictMono,
      fun a y => ?_⟩
    · rw [continuous_iff_continuousAt]
      intro a₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨ε₀, hε₀, h⟩ := hloc a₀
      filter_upwards [h (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)] with a ⟨σ, hσ, hsurj, hmono⟩
      -- `σ` carries the ordered real roots at `a₀` to those at `a`
      have hfun : (fun i => σ (ξ i a₀)) = (rRoots (P a)).orderEmbOfFin (hr a) := by
        apply Finset.orderEmbOfFin_unique (hr a)
        · intro i; exact (hσ _ (Finset.orderEmbOfFin_mem _ _ _)).1
        · intro i i' hii'
          exact hmono (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
            ((Finset.orderEmbOfFin _ _).strictMono hii')
      have hj : ξ j a = σ (ξ j a₀) := (congrFun hfun j).symm
      rw [hj, Real.dist_eq]
      exact lt_of_lt_of_le (hσ _ (Finset.orderEmbOfFin_mem _ _ _)).2 (min_le_left _ _)
    · rw [← mem_rRoots (hne a)]
      constructor
      · intro hy
        have : y ∈ Set.range ((rRoots (P a)).orderEmbOfFin (hr a)) := by
          rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem _ _ _
  · refine ⟨0, Fin.elim0, fun j => j.elim0, fun a => (hT ⟨a⟩).elim, fun a => (hT ⟨a⟩).elim⟩

end StableAdams.ConnectiveComplexKTheory.SingularLocal
