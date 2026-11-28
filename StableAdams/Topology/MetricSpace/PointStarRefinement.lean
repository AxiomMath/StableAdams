module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

/-!
# Locally finite point-star refinements of open covers of metric spaces

Every open cover of a (pseudo)metric space has a locally finite open refinement whose point
stars are each contained in a member of the cover. No separability, completeness or countability
is assumed.
-/

open Set

namespace StableAdams.ArithmeticFractureSquare

universe u v

section Pseudo

open Metric

variable {T : Type u} [PseudoMetricSpace T] {ι : Type v}

/-- Radii `r ≤ 1` for which the ball of radius `r` about `z` lies in some member of `V`. -/
private def goodRadii (V : ι → Set T) (z : T) : Set ℝ :=
  {r | r ≤ 1 ∧ ∃ b, ball z r ⊆ V b}

/-- A cover radius: the supremum of the good radii at `z`. -/
private noncomputable def coverRadius (V : ι → Set T) (z : T) : ℝ :=
  sSup (goodRadii V z)

private lemma goodRadii_bdd (V : ι → Set T) (z : T) : BddAbove (goodRadii V z) :=
  ⟨1, fun _ hr => hr.1⟩

private lemma exists_pos_goodRadii (V : ι → Set T) (hVo : ∀ b, IsOpen (V b))
    (hVc : ⋃ b, V b = univ) (z : T) : ∃ r ∈ goodRadii V z, 0 < r := by
  have hz : z ∈ ⋃ b, V b := hVc ▸ mem_univ z
  obtain ⟨b, hb⟩ := mem_iUnion.1 hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hVo b) z hb
  refine ⟨min ε 1, ⟨min_le_right _ _, b, (ball_subset_ball (min_le_left _ _)).trans hball⟩,
    lt_min hε one_pos⟩

private lemma coverRadius_pos (V : ι → Set T) (hVo : ∀ b, IsOpen (V b))
    (hVc : ⋃ b, V b = univ) (z : T) : 0 < coverRadius V z := by
  obtain ⟨r, hr, hr0⟩ := exists_pos_goodRadii V hVo hVc z
  exact hr0.trans_le (le_csSup (goodRadii_bdd V z) hr)

private lemma exists_ball_subset_of_lt (V : ι → Set T) (hVo : ∀ b, IsOpen (V b))
    (hVc : ⋃ b, V b = univ) (z : T) {c : ℝ} (hc : c < coverRadius V z) :
    ∃ b, ball z c ⊆ V b := by
  have hne : (goodRadii V z).Nonempty :=
    let ⟨r, hr, _⟩ := exists_pos_goodRadii V hVo hVc z; ⟨r, hr⟩
  obtain ⟨r, ⟨_, b, hb⟩, hcr⟩ := exists_lt_of_lt_csSup hne hc
  exact ⟨b, (ball_subset_ball hcr.le).trans hb⟩

private lemma coverRadius_le_add_dist (V : ι → Set T) (hVo : ∀ b, IsOpen (V b))
    (hVc : ⋃ b, V b = univ) (x z : T) :
    coverRadius V z ≤ coverRadius V x + dist x z := by
  have hne : (goodRadii V z).Nonempty :=
    let ⟨r, hr, _⟩ := exists_pos_goodRadii V hVo hVc z; ⟨r, hr⟩
  refine csSup_le hne fun r ⟨hr1, b, hb⟩ => ?_
  rw [← sub_le_iff_le_add]
  rcases le_or_gt (r - dist x z) 0 with h | h
  · exact h.trans (coverRadius_pos V hVo hVc x).le
  · refine le_csSup (goodRadii_bdd V x) ⟨?_, b, fun y hy => hb ?_⟩
    · linarith [dist_nonneg (x := x) (y := z)]
    · rw [mem_ball] at hy ⊢
      linarith [dist_triangle y x z]

/-- Every open cover of a pseudometric space admits a locally finite open cover, indexed by
the space itself, refining it and such that every point star lies in a member of the cover. -/
theorem exists_locallyFinite_pointStar_refinement' (V : ι → Set T) (hVo : ∀ b, IsOpen (V b))
    (hVc : ⋃ b, V b = univ) :
    ∃ W : T → Set T, (∀ a, IsOpen (W a)) ∧ LocallyFinite W ∧ (⋃ a, W a = univ) ∧
      ∀ z : T, ∃ b, (⋃ (a) (_ : z ∈ W a), W a) ⊆ V b := by
  set ρ := coverRadius V
  have hρ := coverRadius_pos V hVo hVc
  obtain ⟨W, hWo, hWc, hWlf, hWsub⟩ :=
    precise_refinement (fun z => ball z (ρ z / 4)) (fun _ => isOpen_ball)
      (eq_univ_of_forall fun z => mem_iUnion.2 ⟨z, mem_ball_self (by linarith [hρ z])⟩)
  refine ⟨W, hWo, hWlf, hWc, fun x => ?_⟩
  obtain ⟨b, hb⟩ :=
    exists_ball_subset_of_lt V hVo hVc x (c := 2 / 3 * ρ x) (by linarith [hρ x])
  refine ⟨b, iUnion₂_subset fun z hxz => fun y hy => hb ?_⟩
  have hx := hWsub z hxz
  have hy' := hWsub z hy
  rw [mem_ball] at hx hy' ⊢
  have := coverRadius_le_add_dist V hVo hVc x z
  linarith [dist_triangle y z x, dist_comm x z]

end Pseudo

/-- Every open cover of a metric space admits a locally finite open cover by nonempty sets such
that every point star lies in a member of the cover. -/
theorem exists_locallyFinite_pointStar_refinement {T : Type u} [MetricSpace T] {ι : Type v}
    (V : ι → Set T) (hVo : ∀ b, IsOpen (V b)) (hVc : ⋃ b, V b = Set.univ) :
    ∃ (α : Type u) (W : α → Set T), (∀ a, IsOpen (W a)) ∧ (∀ a, (W a).Nonempty) ∧
      LocallyFinite W ∧ (⋃ a, W a = Set.univ) ∧
      ∀ z : T, ∃ b, (⋃ (a) (_ : z ∈ W a), W a) ⊆ V b := by
  obtain ⟨W, hWo, hWlf, hWc, hstar⟩ := exists_locallyFinite_pointStar_refinement' V hVo hVc
  refine ⟨{a : T // (W a).Nonempty}, fun a => W a, fun a => hWo a, fun a => a.2,
    hWlf.comp_injective Subtype.val_injective, ?_, fun z => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hWc ▸ mem_univ x)
    exact mem_iUnion.2 ⟨⟨a, x, ha⟩, ha⟩
  · obtain ⟨b, hb⟩ := hstar z
    exact ⟨b, iUnion₂_subset fun a ha => subset_iUnion₂_of_subset a.1 ha subset_rfl |>.trans hb⟩

end StableAdams.ArithmeticFractureSquare
