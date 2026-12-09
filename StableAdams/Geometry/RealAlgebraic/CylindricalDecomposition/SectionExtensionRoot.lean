module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.SectionExtension
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.DerivativeClosure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.CylinderCell
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.RootContinuity

@[expose] public section

/-!
# No extra sections at closure points

If `G` has simple root witnesses, then at every point `q` of `closure A` every real root of the
fibre of `G` over `g q` is the boundary value of one of the sections over `A`
(`exists_secExt_eq_root`). A simple real root persists, uniquely and hence really, under
perturbation, so it is tracked by some section, whose limit must then be that root.
-/

noncomputable section

open MvPolynomial Polynomial Topology Set Filter Metric ComplexConjugate

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} {g : X → (Fin n → ℝ)}
  {G : MvPolynomial (Fin (n + 1)) ℝ} {C : Set (Fin n → ℝ)}

/-- A simple real root of a real polynomial is a simple root of its complexification. -/
lemma count_roots_pC_eq_one {p : ℝ[X]} {ζ : ℝ} (hp : p ≠ 0) (hr : p.IsRoot ζ)
    (hd : ¬ (Polynomial.derivative p).IsRoot ζ) : (pC p).roots.count (ζ : ℂ) = 1 := by
  have hpC : pC p ≠ 0 := pC_ne_zero hp
  rw [Polynomial.count_roots]
  have hroot : (pC p).IsRoot (ζ : ℂ) := (isRoot_pC_ofReal p ζ).2 hr
  have hdroot : ¬ (Polynomial.derivative (pC p)).IsRoot (ζ : ℂ) := by
    rw [Polynomial.derivative_map]
    exact fun h => hd ((isRoot_pC_ofReal _ ζ).1 h)
  have h1 := (Polynomial.rootMultiplicity_pos hpC).2 hroot
  have h2 : ¬ 1 < (pC p).rootMultiplicity (ζ : ℂ) := fun h =>
    hdroot ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hpC).1 h).2
  omega

/-- Near a simple real root of a quasi-monic fibre there is a real root of nearby fibres. -/
lemma exists_real_root_near {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic Q)
    (hg : ContinuousOn g (closure A)) {q : X} (hq : q ∈ closure A) {ζ : ℝ}
    (hr : (fiber Q (g q)).IsRoot ζ) (hd : ¬ (Polynomial.derivative (fiber Q (g q))).IsRoot ζ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[closure A] q, ∃ ρ : ℝ, (fiber Q (g x)).IsRoot ρ ∧ |ρ - ζ| < ε := by
  classical
  set p₀ := fiber Q (g q)
  have hp₀ : p₀ ≠ 0 := hQ.fiber_ne_zero _
  obtain ⟨ε₀, hε₀, hsep₀, -⟩ := exists_sep (cRoots p₀)
  set ε' := min ε ε₀
  have hε' : 0 < ε' := lt_min hε hε₀
  have hsep : ∀ z ∈ (pC p₀).roots, ∀ w ∈ (pC p₀).roots, z ≠ w → 2 * ε' ≤ dist z w := by
    intro z hz w hw hzw
    have := hsep₀ z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw
    have := min_le_right ε ε₀
    linarith
  obtain ⟨δ, hδ, hnear⟩ := roots_near (pC_ne_zero hp₀) hε' hsep
  have hco : ∀ᶠ x in 𝓝[closure A] q, ∀ i, ‖(pC (fiber Q (g x))).coeff i - (pC p₀).coeff i‖ < δ := by
    have h1 : ∀ᶠ x in 𝓝[closure A] q, ∀ i ∈ Finset.range (fdeg Q + 1),
        ‖(pC (fiber Q (g x))).coeff i - (pC p₀).coeff i‖ < δ := by
      rw [eventually_all_finset]
      intro i _
      have hc : ContinuousWithinAt (fun x => (pC (fiber Q (g x))).coeff i) (closure A) q := by
        simp_rw [pC_coeff]
        exact (Complex.continuous_ofReal.comp (continuous_fiber_coeff Q i)).continuousAt.comp_continuousWithinAt
          (hg q hq)
      have := hc.tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at this
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [h1] with x hx i
    by_cases hi : i ≤ fdeg Q
    · exact hx i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · push Not at hi
      rw [coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hQ.natDegree_fiber]; exact hi),
        coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hQ.natDegree_fiber]; exact hi),
        sub_zero, norm_zero]
      exact hδ
  filter_upwards [hco] with x hx
  obtain ⟨hcount, -⟩ := hnear _ (by rw [pC_natDegree, pC_natDegree, hQ.natDegree_fiber,
    hQ.natDegree_fiber]) hx
  have hζmem : (ζ : ℂ) ∈ (pC p₀).roots :=
    (mem_roots (pC_ne_zero hp₀)).2 ((isRoot_pC_ofReal _ _).2 hr)
  have h1 : ballCount (pC (fiber Q (g x))) ζ ε' = 1 := by
    rw [hcount _ hζmem, count_roots_pC_eq_one hp₀ hr hd]
  obtain ⟨w, hw, hwz⟩ := Multiset.countP_pos.1 (by rw [← ballCount, h1]; exact one_pos)
  have hwroot : (pC (fiber Q (g x))).IsRoot w :=
    (mem_roots (pC_ne_zero (hQ.fiber_ne_zero _))).1 hw
  -- the root in the ball is real
  have hreal : conj w = w := by
    by_contra hne
    have hcw : conj w ∈ (pC (fiber Q (g x))).roots :=
      (mem_roots (pC_ne_zero (hQ.fiber_ne_zero _))).2 (isRoot_pC_conj hwroot)
    have hcd : dist (conj w) (ζ : ℂ) < ε' := by
      rw [← Complex.conj_ofReal ζ, Complex.dist_conj_conj]; exact hwz
    have h2 : 2 ≤ ballCount (pC (fiber Q (g x))) ζ ε' := by
      rw [ballCount, Multiset.countP_eq_card_filter]
      have hsub : ({w, conj w} : Finset ℂ) ⊆
          (Multiset.filter (fun w => dist w (ζ : ℂ) < ε') (pC (fiber Q (g x))).roots).toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Multiset.mem_filter]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨hw, hwz⟩
        · rw [Finset.mem_singleton.1 hz]; exact ⟨hcw, hcd⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at this
      exact this.trans (Multiset.toFinset_card_le _)
    omega
  refine ⟨w.re, ?_, ?_⟩
  · have hw' : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by
      simp [(Complex.conj_eq_iff_im).1 hreal])
    rw [← isRoot_pC_ofReal, hw']; exact hwroot
  · have : |w.re - ζ| ≤ dist w (ζ : ℂ) := by
      rw [Complex.dist_eq]
      calc |w.re - ζ| = |(w - ζ).re| := by simp
        _ ≤ ‖w - ζ‖ := Complex.abs_re_le_norm _
    exact lt_of_le_of_lt this (lt_of_lt_of_le hwz (min_le_left _ _))

/-- **No extra sections.** Every real root over a closure point is the value there of the
continuous extension of some section over `A`. -/
theorem exists_secExt_eq_root (hg : ContinuousOn g (closure A)) (hG : QuasiMonic G)
    (hSW : SimpleWit G) (hD : Delin G C) (hgA : ∀ x ∈ A, g x ∈ C) (hloc : LocPreconn A) {r : ℕ}
    (hr : ∀ x ∈ A, secNum G (g x) = r) {q : X} (hq : q ∈ closure A) {ζ : ℝ}
    (hζ : (fiber G (g q)).IsRoot ζ) : ∃ j < r, secExt A g G j q = ζ := by
  classical
  obtain ⟨Q, R, hQR, hQ, hQr, hQd⟩ := hSW _ ζ hζ
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le (Finset.range r) (fun j => |secExt A g G j q - ζ|)
    (fun j hj => abs_pos.2 (sub_ne_zero.2 (hcon j (Finset.mem_range.1 hj))))
  -- every section is eventually close to its boundary value
  have hconv : ∀ᶠ x in 𝓝[A] q, ∀ j ∈ Finset.range r,
      |secVal G (g x) j - secExt A g G j q| < δ / 2 := by
    rw [eventually_all_finset]
    intro j hj
    obtain ⟨y, hy, -⟩ := tendsto_secVal hg hG hD hgA hloc
      (fun x hx => by rw [hr x hx]; exact Finset.mem_range.1 hj) hq
    rw [show secExt A g G j q = y from extendFrom_eq hq hy]
    rw [Metric.tendsto_nhds] at hy
    filter_upwards [hy (δ / 2) (by positivity)] with x hx
    rwa [Real.dist_eq] at hx
  have hroot := exists_real_root_near hQ hg hq hQr hQd (half_pos hδ)
  have hroot' : ∀ᶠ x in 𝓝[A] q, ∃ ρ : ℝ, (fiber Q (g x)).IsRoot ρ ∧ |ρ - ζ| < δ / 2 :=
    nhdsWithin_mono q subset_closure hroot
  haveI : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  obtain ⟨x, h1, ⟨ρ, hρ, hρζ⟩, hxA⟩ := (hconv.and (hroot'.and self_mem_nhdsWithin)).exists
  have hρG : (fiber G (g x)).IsRoot ρ := by
    rw [IsRoot, hQR, fiber_mul, Polynomial.eval_mul, hρ.eq_zero, zero_mul]
  obtain ⟨j, hj, hjv⟩ := exists_secVal_of_isRoot G (g x) (hG.fiber_ne_zero _) hρG
  rw [hr x hxA] at hj
  have h2 := h1 j (Finset.mem_range.2 hj)
  have h3 := hδle j (Finset.mem_range.2 hj)
  rw [hjv] at h2
  have := abs_sub_le (secExt A g G j q) ρ ζ
  rw [abs_sub_comm (secExt A g G j q) ρ] at this

  linarith

end StableAdams.ConnectiveComplexKTheory.SingularLocal
