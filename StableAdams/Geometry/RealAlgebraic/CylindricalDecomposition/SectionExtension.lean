module

public import Mathlib.Topology.ExtendFrom
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.FiberPolynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.RootContinuity

@[expose] public section

/-!
# Sections extend to closures

Let `A ⊆ X` be locally preconnected at the points of its closure, `g` continuous on `closure A`
with `g '' A` inside a base cell `C` over which the quasi-monic `G` is delineable. Every section
`x ↦ secVal G (g x) j` has a limit within `A` at every point `q` of `closure A`, and that limit is
a real root of the fibre of `G` over `g q` (`tendsto_secVal`). Hence the section extends
continuously to `closure A` (`continuousOn_secExt`), with root values on the boundary
(`isRoot_secExt`).
-/

noncomputable section

open MvPolynomial Polynomial Topology Set Filter Metric

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {A : Set X} {g : X → (Fin n → ℝ)}
  {G : MvPolynomial (Fin (n + 1)) ℝ} {C : Set (Fin n → ℝ)}

/-- Local preconnectedness of `A` at the points of its closure. -/
def LocPreconn (A : Set X) : Prop :=
  ∀ q ∈ closure A, ∀ U ∈ 𝓝 q, ∃ W ∈ 𝓝 q, W ⊆ U ∧ IsPreconnected (W ∩ A)

lemma real_roots_sep {p : ℝ[X]} {ε₀ : ℝ}
    (hsep : ∀ z ∈ cRoots p, ∀ w ∈ cRoots p, z ≠ w → 2 * ε₀ ≤ dist z w) (hp : p ≠ 0)
    {a b : ℝ} (ha : a ∈ rRoots p) (hb : b ∈ rRoots p) (hab : a ≠ b) : 2 * ε₀ ≤ |a - b| := by
  have hza : (a : ℂ) ∈ cRoots p := (mem_cRoots hp).2 ((isRoot_pC_ofReal p a).2 ((mem_rRoots hp).1 ha))
  have hzb : (b : ℂ) ∈ cRoots p := (mem_cRoots hp).2 ((isRoot_pC_ofReal p b).2 ((mem_rRoots hp).1 hb))
  have := hsep _ hza _ hzb (by exact_mod_cast hab)
  rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this

/-- **Sections converge to roots at closure points.** -/
theorem tendsto_secVal (hg : ContinuousOn g (closure A)) (hG : QuasiMonic G) (hD : Delin G C)
    (hgA : ∀ x ∈ A, g x ∈ C) (hloc : LocPreconn A) {j : ℕ} (hj : ∀ x ∈ A, j < secNum G (g x))
    {q : X} (hq : q ∈ closure A) :
    ∃ y, Tendsto (fun x => secVal G (g x) j) (𝓝[A] q) (𝓝 y) ∧ (fiber G (g q)).IsRoot y := by
  classical
  set p₀ := fiber G (g q)
  have hp₀ : p₀ ≠ 0 := hG.fiber_ne_zero _
  obtain ⟨ε₀, hε₀, hsep₀, him₀⟩ := exists_sep (cRoots p₀)
  have hfcont : ContinuousOn (fun x => secVal G (g x) j) A :=
    (hD.cont j).comp (hg.mono subset_closure) fun x hx => hgA x hx
  -- clustering of the section near `q`
  have cluster : ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ W ∈ 𝓝 q, ∃ ζ ∈ rRoots p₀,
      ∀ x ∈ W ∩ A, |secVal G (g x) j - ζ| < ε := by
    intro ε hε hεle
    have hsep : ∀ z ∈ (pC p₀).roots, ∀ w ∈ (pC p₀).roots, z ≠ w → 2 * ε ≤ dist z w := by
      intro z hz w hw hzw
      have := hsep₀ z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw
      linarith
    obtain ⟨δ, hδ, hnear⟩ := roots_near (pC_ne_zero hp₀) hε hsep
    -- eventual coefficient closeness along `g`
    have hco : ∀ᶠ x in 𝓝[closure A] q, ∀ i, ‖(pC (fiber G (g x))).coeff i - (pC p₀).coeff i‖ < δ := by
      have h1 : ∀ᶠ x in 𝓝[closure A] q, ∀ i ∈ Finset.range (fdeg G + 1),
          ‖(pC (fiber G (g x))).coeff i - (pC p₀).coeff i‖ < δ := by
        rw [eventually_all_finset]
        intro i _
        have hc : ContinuousWithinAt (fun x => (pC (fiber G (g x))).coeff i) (closure A) q := by
          simp_rw [pC_coeff]
          exact (Complex.continuous_ofReal.comp (continuous_fiber_coeff G i)).continuousAt.comp_continuousWithinAt
            (hg q hq)
        have := hc.tendsto
        rw [tendsto_iff_norm_sub_tendsto_zero] at this
        exact this.eventually (gt_mem_nhds hδ)
      filter_upwards [h1] with x hx i
      by_cases hi : i ≤ fdeg G
      · exact hx i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      · push Not at hi
        rw [coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hG.natDegree_fiber]; exact hi),
          coeff_eq_zero_of_natDegree_lt (by rw [pC_natDegree, hG.natDegree_fiber]; exact hi),
          sub_zero, norm_zero]
        exact hδ
    obtain ⟨U₀, hU₀o, hqU₀, hU₀s⟩ := mem_nhdsWithin.1 hco
    obtain ⟨W, hW, hWU, hWc⟩ := hloc q hq U₀ (hU₀o.mem_nhds hqU₀)
    -- every value lies near a real root of `p₀`
    have hnearR : ∀ x ∈ W ∩ A, ∃ ζ ∈ rRoots p₀, |secVal G (g x) j - ζ| < ε := by
      intro x ⟨hxW, hxA⟩
      have hxgood := hU₀s ⟨hWU hxW, subset_closure hxA⟩
      obtain ⟨-, hall⟩ := hnear _ (by rw [pC_natDegree, pC_natDegree, hG.natDegree_fiber,
        hG.natDegree_fiber]) hxgood
      have hroot := secVal_isRoot G (g x) (hG.fiber_ne_zero _) (hj x hxA)
      have hmem : (secVal G (g x) j : ℂ) ∈ (pC (fiber G (g x))).roots :=
        (mem_roots (pC_ne_zero (hG.fiber_ne_zero _))).2 ((isRoot_pC_ofReal _ _).2 hroot)
      obtain ⟨z, hz, hdz⟩ := hall _ hmem
      have hzZ : z ∈ cRoots p₀ := Multiset.mem_toFinset.2 hz
      have hzr : z.im = 0 := by
        by_contra hzr
        have h1 := him₀ z hzZ hzr
        have h2 : |z.im| ≤ dist (secVal G (g x) j : ℂ) z := by
          rw [dist_comm, Complex.dist_eq]
          calc |z.im| = |(z - (secVal G (g x) j : ℂ)).im| := by simp
            _ ≤ ‖z - (secVal G (g x) j : ℂ)‖ := Complex.abs_im_le_norm _
        linarith
      refine ⟨z.re, (mem_rRoots hp₀).2 ?_, ?_⟩
      · have hz' : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzr])
        rw [← isRoot_pC_ofReal, ← hz']
        exact (mem_roots (pC_ne_zero hp₀)).1 hz
      · have : |secVal G (g x) j - z.re| ≤ dist (secVal G (g x) j : ℂ) z := by
          rw [Complex.dist_eq]
          calc |secVal G (g x) j - z.re| = |((secVal G (g x) j : ℂ) - z).re| := by simp
            _ ≤ ‖(secVal G (g x) j : ℂ) - z‖ := Complex.abs_re_le_norm _
        linarith
    -- preconnectedness puts all values in one cluster
    have hne : (W ∩ A).Nonempty := mem_closure_iff_nhds.1 hq W hW
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨ζ, hζ, hζx₀⟩ := hnearR x₀ hx₀
    refine ⟨W, hW, ζ, hζ, ?_⟩
    have himg : IsPreconnected ((fun x => secVal G (g x) j) '' (W ∩ A)) :=
      hWc.image _ (hfcont.mono inter_subset_right)
    set O := ball ζ ε
    set O' := ⋃ ζ' ∈ (rRoots p₀).erase ζ, ball ζ' ε
    have hdisj : Disjoint O O' := by
      rw [Set.disjoint_iUnion₂_right]
      intro ζ' hζ'
      rw [Set.disjoint_iff]
      rintro y ⟨hy1, hy2⟩
      have hne' := (Finset.mem_erase.1 hζ').1
      have := real_roots_sep hsep₀ hp₀ hζ (Finset.mem_erase.1 hζ').2 (Ne.symm hne')
      rw [mem_ball, Real.dist_eq] at hy1 hy2
      have := abs_sub_le ζ y ζ'
      rw [abs_sub_comm ζ y] at this
      linarith
    have hsub : (fun x => secVal G (g x) j) '' (W ∩ A) ⊆ O ∪ O' := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨ζ', hζ', hd⟩ := hnearR x hx
      by_cases h : ζ' = ζ
      · subst h; exact Or.inl (by rw [mem_ball, Real.dist_eq]; exact hd)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨h, hζ'⟩)
          (by rw [mem_ball, Real.dist_eq]; exact hd))
    have hmeet : ((fun x => secVal G (g x) j) '' (W ∩ A) ∩ O).Nonempty :=
      ⟨_, ⟨x₀, hx₀, rfl⟩, by rw [mem_ball, Real.dist_eq]; exact hζx₀⟩
    have hin := himg.subset_left_of_subset_union isOpen_ball
      (isOpen_biUnion fun _ _ => isOpen_ball) hdisj hsub hmeet
    intro x hx
    have := hin ⟨x, hx, rfl⟩
    rwa [mem_ball, Real.dist_eq] at this
  -- the cluster is independent of the radius
  obtain ⟨W₀, hW₀, ζ₀, hζ₀, h₀⟩ := cluster ε₀ hε₀ le_rfl
  refine ⟨ζ₀, ?_, (mem_rRoots hp₀).1 hζ₀⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, ζ, hζ, hWζ⟩ := cluster (min ε ε₀) (lt_min hε hε₀) (min_le_right _ _)
  have hζeq : ζ = ζ₀ := by
    by_contra hne
    obtain ⟨x, ⟨hxW, hxW₀⟩, hxA⟩ := mem_closure_iff_nhds.1 hq (W ∩ W₀) (inter_mem hW hW₀)
    have h1 := hWζ x ⟨hxW, hxA⟩
    have h2 := h₀ x ⟨hxW₀, hxA⟩
    have h3 := real_roots_sep hsep₀ hp₀ hζ hζ₀ hne
    have := abs_sub_le ζ (secVal G (g x) j) ζ₀
    rw [abs_sub_comm ζ (secVal G (g x) j)] at this
    have := min_le_right ε ε₀
    linarith
  subst hζeq
  filter_upwards [inter_mem_nhdsWithin A hW] with x ⟨hxA, hxW⟩
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (hWζ x ⟨hxW, hxA⟩) (min_le_left _ _)

/-- The continuous extension of a section to the closure. -/
def secExt (A : Set X) (g : X → (Fin n → ℝ)) (G : MvPolynomial (Fin (n + 1)) ℝ) (j : ℕ) : X → ℝ :=
  extendFrom A fun x => secVal G (g x) j

theorem continuousOn_secExt (hg : ContinuousOn g (closure A)) (hG : QuasiMonic G) (hD : Delin G C)
    (hgA : ∀ x ∈ A, g x ∈ C) (hloc : LocPreconn A) {j : ℕ} (hj : ∀ x ∈ A, j < secNum G (g x)) :
    ContinuousOn (secExt A g G j) (closure A) :=
  continuousOn_extendFrom subset_rfl fun q hq =>
    let ⟨y, hy, _⟩ := tendsto_secVal hg hG hD hgA hloc hj hq; ⟨y, hy⟩

theorem secExt_eq (hg : ContinuousOn g (closure A)) (hD : Delin G C) (hgA : ∀ x ∈ A, g x ∈ C)
    {j : ℕ} {x : X} (hx : x ∈ A) : secExt A g G j x = secVal G (g x) j :=
  extendFrom_extends ((hD.cont j).comp (hg.mono subset_closure) fun x hx => hgA x hx) x hx

theorem isRoot_secExt (hg : ContinuousOn g (closure A)) (hG : QuasiMonic G) (hD : Delin G C)
    (hgA : ∀ x ∈ A, g x ∈ C) (hloc : LocPreconn A) {j : ℕ} (hj : ∀ x ∈ A, j < secNum G (g x))
    {q : X} (hq : q ∈ closure A) : (fiber G (g q)).IsRoot (secExt A g G j q) := by
  obtain ⟨y, hy, hroot⟩ := tendsto_secVal hg hG hD hgA hloc hj hq
  rw [secExt, extendFrom_eq hq hy]
  exact hroot

end StableAdams.ConnectiveComplexKTheory.SingularLocal
