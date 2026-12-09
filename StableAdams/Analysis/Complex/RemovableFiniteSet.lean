module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-!
# Removable finite sets of singularities in one variable

* `exists_extend_finite`: a function holomorphic on `s ∖ S` (`s` open, `S` finite) and bounded near
  every point of `S` agrees on `s ∖ S` with a function holomorphic on `s`.
* `cauchy_off_finite`: for such a function, holomorphic near a closed disc minus a finite set `S`
  disjoint from the boundary circle, the Cauchy integral formula holds at every point of the open
  disc outside `S`.
-/

noncomputable section

open Complex Set Function Filter Topology Metric
open scoped Real

namespace StableAdams.EtaleHomotopyType

namespace SCV

/-- **Finite sets of bounded singularities are removable.** -/
theorem exists_extend_finite (S : Finset ℂ) : ∀ {s : Set ℂ}, IsOpen s → ∀ {f : ℂ → ℂ},
    DifferentiableOn ℂ f (s \ ↑S) →
    (∀ c ∈ S, ∃ V ∈ 𝓝 c, BddAbove ((norm ∘ f) '' (V \ ↑S))) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g s ∧ ∀ z ∈ s \ ↑S, g z = f z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro s _ f hd _
    exact ⟨f, by simpa using hd, fun _ _ => rfl⟩
  | insert c S' hc ih =>
    intro s hs f hd hb
    set f' := update f c (limUnder (𝓝[≠] c) f)
    have hfeq : ∀ z, z ≠ c → f' z = f z := fun z hz => update_of_ne hz _ _
    -- `f'` is holomorphic on `s ∖ S'`
    have hd' : DifferentiableOn ℂ f' (s \ ↑S') := by
      intro z hz
      by_cases hzc : z = c
      · subst hzc
        obtain ⟨V, hV, hVb⟩ := hb z (Finset.mem_insert_self _ _)
        have hS'c : (↑S' : Set ℂ)ᶜ ∈ 𝓝 z := (S'.finite_toSet.isClosed.isOpen_compl).mem_nhds
          (by simpa using hc)
        set W := s ∩ (↑S' : Set ℂ)ᶜ ∩ interior V
        have hW : W ∈ 𝓝 z := inter_mem (inter_mem (hs.mem_nhds hz.1) hS'c) (interior_mem_nhds.2 hV)
        have hdW : DifferentiableOn ℂ f (W \ {z}) := hd.mono fun w hw => by
          refine ⟨hw.1.1.1, ?_⟩
          simp only [Finset.coe_insert, mem_insert_iff, not_or]
          exact ⟨hw.2, hw.1.1.2⟩
        have hbW : BddAbove ((norm ∘ f) '' (W \ {z})) := hVb.mono (image_mono fun w hw => by
          refine ⟨interior_subset hw.1.2, ?_⟩
          simp only [Finset.coe_insert, mem_insert_iff, not_or]
          exact ⟨hw.2, hw.1.1.2⟩)
        exact ((differentiableOn_update_limUnder_of_bddAbove hW hdW hbW).differentiableAt hW
          ).differentiableWithinAt
      · have hzS : z ∈ s \ ↑(insert c S') := by
          refine ⟨hz.1, ?_⟩
          simp only [Finset.coe_insert, mem_insert_iff, not_or]
          exact ⟨hzc, hz.2⟩
        have hopen : IsOpen (s \ ↑(insert c S')) := hs.sdiff (Finset.finite_toSet _).isClosed
        have hfz : DifferentiableAt ℂ f z := (hd z hzS).differentiableAt (hopen.mem_nhds hzS)
        have hev : f' =ᶠ[𝓝 z] f := by
          filter_upwards [isOpen_ne.mem_nhds hzc] with w hw using hfeq w hw
        exact (hfz.congr_of_eventuallyEq hev).differentiableWithinAt
    -- boundedness near `S'`
    have hb' : ∀ c' ∈ S', ∃ V ∈ 𝓝 c', BddAbove ((norm ∘ f') '' (V \ ↑S')) := by
      intro c' hc'
      have hne : c' ≠ c := fun h => hc (h ▸ hc')
      obtain ⟨V, hV, hVb⟩ := hb c' (Finset.mem_insert_of_mem hc')
      refine ⟨V ∩ {c}ᶜ, inter_mem hV (isOpen_ne.mem_nhds hne), hVb.mono ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨w, ⟨hw.1.1, ?_⟩, ?_⟩
      · simp only [Finset.coe_insert, mem_insert_iff, not_or]
        exact ⟨hw.1.2, hw.2⟩
      · simp only [comp_apply, hfeq w hw.1.2]
    obtain ⟨g, hg, hgf⟩ := ih hs hd' hb'
    refine ⟨g, hg, fun z hz => ?_⟩
    have hz' : z ∈ s \ ↑S' := ⟨hz.1, fun h => hz.2 (by simp [h])⟩
    have hzc : z ≠ c := fun h => hz.2 (by simp [h])
    rw [hgf z hz', hfeq z hzc]

/-- **The Cauchy formula off a finite set of bounded singularities.** -/
theorem cauchy_off_finite (S : Finset ℂ) {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (s \ ↑S)) (hb : ∀ c ∈ S, ∃ V ∈ 𝓝 c, BddAbove ((norm ∘ f) '' (V \ ↑S)))
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hcs : closedBall c R ⊆ s) (hSph : ∀ z ∈ sphere c R, z ∉ S)
    {w : ℂ} (hw : w ∈ ball c R) (hwS : w ∉ S) :
    (2 * π * I : ℂ)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • f z) = f w := by
  obtain ⟨g, hg, hgf⟩ := exists_extend_finite S hs hd hb
  have hgc : DiffContOnCl ℂ g (ball c R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    exact hg.mono hcs
  have hint : (∮ z in C(c, R), (z - w)⁻¹ • f z) = ∮ z in C(c, R), (z - w)⁻¹ • g z := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    rw [hgf z ⟨hcs (sphere_subset_closedBall hz), hSph z hz⟩]
  rw [hint, hgc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw,
    hgf w ⟨hcs (ball_subset_closedBall hw), hwS⟩]

end SCV

end StableAdams.EtaleHomotopyType
