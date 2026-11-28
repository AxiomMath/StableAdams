module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Connectedness of a polydisc minus a coordinate-finite closed set

* `preconnectedSpace_of_isOpenMap`: a continuous open surjection onto a preconnected space with
  preconnected fibres has preconnected domain.
* `isPathConnected_ball_diff_countable`: a disc in `ℂ` minus a countable set is path connected.
* **`isPreconnected_opoly_diff`**: if every slice of `Z` along the `0`-th axis is finite, the open
  polydisc minus `Z` is preconnected. Project to the remaining coordinates; the fibres are discs
  minus finite sets.
-/

noncomputable section

open Set Function Filter Topology Metric

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- **Open surjections with preconnected fibres onto preconnected spaces.** -/
theorem preconnectedSpace_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] (f : X → Y) (ho : IsOpenMap f) (hs : Surjective f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  intro S hS
  have hsat : ∀ x x', f x = f x' → x ∈ S → x' ∈ S := by
    intro x x' hxx' hx
    have := (hfib (f x)).subset_isClopen hS ⟨x, rfl, hx⟩
    exact this (show f x' = f x from hxx'.symm)
  have hT : IsClopen (f '' S) := by
    refine ⟨?_, ho S hS.isOpen⟩
    have hcompl : (f '' S)ᶜ = f '' Sᶜ := by
      ext y
      obtain ⟨x, rfl⟩ := hs y
      constructor
      · intro hy
        exact ⟨x, fun hxS => hy ⟨x, hxS, rfl⟩, rfl⟩
      · rintro ⟨x', hx', hxx'⟩ ⟨x'', hx'', hxx''⟩
        exact hx' (hsat x'' x' (hxx''.trans hxx'.symm) hx'')
    rw [← isOpen_compl_iff, hcompl]
    exact ho _ hS.isClosed.isOpen_compl
  rcases isClopen_iff.1 hT with h | h
  · left
    exact Set.eq_empty_of_forall_notMem fun x hx => (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨x, hx, rfl⟩
  · right
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨x', hx', hxx'⟩ : f x ∈ f '' S := h ▸ mem_univ _
    exact hsat x' x hxx' hx'

/-- **Discs minus countable sets are path connected.** -/
theorem isPathConnected_ball_diff_countable (c : ℂ) {r : ℝ} (hr : 0 < r) {S : Set ℂ}
    (hS : S.Countable) : IsPathConnected (ball c r \ S) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hsrc : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have htgt : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hinj : Injective e := fun x y h => e.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) h
  have hpre : (e ⁻¹' S).Countable := hS.preimage hinj
  have hcont : Continuous e := continuousOn_univ.1 (hsrc ▸ e.continuousOn)
  have hpc := (hpre.isPathConnected_compl_of_one_lt_rank hrank).image hcont
  have himg : e '' (e ⁻¹' S)ᶜ = ball c r \ S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, hx⟩
      rw [← htgt]; exact e.map_source (by rw [hsrc]; trivial)
    · rintro ⟨hy, hyS⟩
      rw [← htgt] at hy
      exact ⟨e.symm y, fun h => hyS (by simpa [e.right_inv hy] using h), e.right_inv hy⟩
  rwa [himg] at hpc

/-- **A polydisc minus a closed set with finite `0`-slices is preconnected.** -/
theorem isPreconnected_opoly_diff {n : ℕ} (a : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) {Z : Set (Fin (n + 1) → ℂ)} (hZ : IsClosed Z)
    (hsl : ∀ w : Fin (n + 1) → ℂ, {t : ℂ | update w 0 t ∈ Z}.Finite) :
    IsPreconnected (opoly a r \ Z) := by
  set O := opoly a r \ Z
  set Y := opoly (Fin.tail a) (Fin.tail r)
  have hYc : IsPreconnected Y := by
    have : Y = Set.univ.pi fun i => ball (Fin.tail a i) (Fin.tail r i) := by
      ext z; simp [Y, opoly, Set.mem_pi, dist_eq_norm]
    rw [this]
    exact isPreconnected_univ_pi fun i => (convex_ball _ _).isPreconnected
  have : PreconnectedSpace Y := Subtype.preconnectedSpace hYc
  have hpoly : opoly a r = Set.univ.pi fun i => ball (a i) (r i) := by
    ext z; simp [opoly, Set.mem_pi, dist_eq_norm]
  have hO : IsOpen O := by
    refine IsOpen.sdiff ?_ hZ
    rw [hpoly]; exact isOpen_set_pi finite_univ fun i _ => isOpen_ball
  have hcons : ∀ (t : ℂ) (w : Fin n → ℂ), (Fin.cons t w : Fin (n + 1) → ℂ) ∈ opoly a r ↔
      ‖t - a 0‖ < r 0 ∧ w ∈ Y := by
    intro t w
    simp only [opoly, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Y, Fin.tail]
  let f : O → Y := fun x => ⟨Fin.tail x.1, fun i => x.2.1 i.succ⟩
  -- the projection is open
  have hfo : IsOpenMap f := by
    intro V hV
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    have hV'' : IsOpen (V' ∩ O) := hV'.inter hO
    have himg : f '' (Subtype.val ⁻¹' V') = Subtype.val ⁻¹' (Fin.tail '' (V' ∩ O)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨z, ⟨hzV, hzO⟩, hz⟩
        exact ⟨⟨z, hzO⟩, hzV, Subtype.ext hz⟩
    rw [himg]
    have htail : IsOpenMap (Fin.tail : (Fin (n + 1) → ℂ) → Fin n → ℂ) := by
      intro W hW
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z hz
      refine Filter.mem_of_superset (ball_mem_nhds _ hε) fun w' hw' => ?_
      refine ⟨Fin.cons (z 0) w', hεW ?_, Fin.tail_cons _ _⟩
      rw [mem_ball, dist_pi_lt_iff hε]
      refine Fin.cases ?_ (fun i => ?_)
      · simpa using hε
      · simpa [Fin.tail] using (dist_pi_lt_iff hε).1 hw' i
    exact (htail _ hV'').preimage continuous_subtype_val
  -- the fibres
  have hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y}) := by
    intro y
    set S : Set ℂ := {t | (Fin.cons t y.1 : Fin (n + 1) → ℂ) ∈ Z}
    have hS : S.Finite := by
      have := hsl (Fin.cons (a 0) y.1)
      simpa only [Fin.update_cons_zero] using this
    set D := ball (a 0) (r 0) \ S
    have hD : IsPathConnected D := isPathConnected_ball_diff_countable _ (hr 0) hS.countable
    have : PreconnectedSpace D := Subtype.preconnectedSpace hD.isConnected.isPreconnected
    let g : D → O := fun t => ⟨Fin.cons t.1 y.1, (hcons _ _).2
      ⟨by simpa [dist_eq_norm] using t.2.1, y.2⟩, t.2.2⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact (Continuous.finCons (continuous_subtype_val) continuous_const)
    have hrange : f ⁻¹' {y} = range g := by
      ext x
      constructor
      · intro hx
        have hx' : Fin.tail x.1 = y.1 := congrArg Subtype.val hx
        have hmem : x.1 0 ∈ D := by
          refine ⟨by simpa [dist_eq_norm] using x.2.1 0, ?_⟩
          change (Fin.cons (x.1 0) y.1 : Fin (n + 1) → ℂ) ∉ Z
          rw [← hx', Fin.cons_self_tail]; exact x.2.2
        refine ⟨⟨x.1 0, hmem⟩, Subtype.ext ?_⟩
        change (Fin.cons (x.1 0) y.1 : Fin (n + 1) → ℂ) = x.1
        rw [← hx', Fin.cons_self_tail]
      · rintro ⟨t, rfl⟩
        apply Subtype.ext
        change Fin.tail (Fin.cons t.1 y.1 : Fin (n + 1) → ℂ) = y.1
        exact Fin.tail_cons _ _
    rw [hrange]
    exact isPreconnected_range hg
  -- surjectivity
  have hfs : Surjective f := by
    intro y
    set S : Set ℂ := {t | (Fin.cons t y.1 : Fin (n + 1) → ℂ) ∈ Z}
    have hS : S.Finite := by
      have := hsl (Fin.cons (a 0) y.1)
      simpa only [Fin.update_cons_zero] using this
    obtain ⟨t, ht, htS⟩ := ((infinite_of_mem_nhds (a 0) (ball_mem_nhds _ (hr 0))).sdiff hS).nonempty
    refine ⟨⟨Fin.cons t y.1, (hcons _ _).2 ⟨by simpa [dist_eq_norm] using ht, y.2⟩, htS⟩, ?_⟩
    apply Subtype.ext
    change Fin.tail (Fin.cons t y.1 : Fin (n + 1) → ℂ) = y.1
    exact Fin.tail_cons _ _
  have := preconnectedSpace_of_isOpenMap f hfo hfs hfib
  exact isPreconnected_iff_preconnectedSpace.2 this

end SCV

end StableAdams.EtaleHomotopyType
