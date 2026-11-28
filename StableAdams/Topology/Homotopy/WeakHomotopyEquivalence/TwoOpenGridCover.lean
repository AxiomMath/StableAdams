module

public import StableAdams.Topology.Homotopy.Cube.GridCover.Cells
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Grid covers subordinate to two open sets and two-open-set gluing

(`finite-cubical-grid-cover-subcomplexes`, `two-open-set-weak-equivalence-gluing`.)
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre Metric

namespace StableAdams.SimplicialSpaceRealization.Grid

/-- A top-dimensional cell above a given cell. -/
def topAbove {N r : ℕ} (hN : 0 < N) (c : Cell r N) : Cell r N := fun i =>
  if (c i : ℕ) % 2 = 1 then c i
  else if h : (c i : ℕ) < 2 * N then ⟨c i + 1, by omega⟩ else ⟨c i - 1, by omega⟩

theorem topAbove_odd {N r : ℕ} (hN : 0 < N) (c : Cell r N) (i : Fin r) :
    ((topAbove hN c i : C1 N) : ℕ) % 2 = 1 := by
  simp only [topAbove]
  split_ifs with h1 h2
  · exact h1
  · simp only; omega
  · simp only
    have := (c i).2
    omega

theorem le_topAbove {N r : ℕ} (hN : 0 < N) (c : Cell r N) : Le c (topAbove hN c) := by
  intro i
  simp only [topAbove]
  split_ifs with h1 h2
  · exact le_refl _
  · rw [piece_eq_of_even hN h1]
    rintro t rfl
    refine ⟨?_, ?_⟩
    · change lo N ⟨c i + 1, _⟩ ≤ lo N (c i)
      simp only [lo]
      rw [show ((c i : ℕ) + 1) / 2 = (c i : ℕ) / 2 by omega]
    · change lo N (c i) ≤ hi N ⟨c i + 1, _⟩
      simp only [lo, hi]; gcongr; omega
  · rw [piece_eq_of_even hN h1]
    rintro t rfl
    refine ⟨?_, ?_⟩
    · change lo N ⟨c i - 1, _⟩ ≤ lo N (c i)
      simp only [lo]; gcongr; omega
    · change lo N (c i) ≤ hi N ⟨c i - 1, _⟩
      simp only [lo, hi]
      have hc : (c i : ℕ) ≠ 0 := by
        intro h0; have := (c i).2; omega
      rw [show ((c i : ℕ) - 1 + 1) / 2 = (c i : ℕ) / 2 by omega]

theorem dist_le_of_mem_box {N r : ℕ} (hN : 0 < N) {c : Cell r N} (hc : ∀ i, (c i : ℕ) % 2 = 1)
    {x y : Cube r} (hx : x ∈ box c) (hy : y ∈ box c) : dist x y ≤ 1 / N := by
  have hNp := Npos hN
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have e := hi_sub_lo_of_odd hN (hc i)
  have := (hx i).1; have := (hx i).2; have := (hy i).1; have := (hy i).2
  change lo N (c i) ≤ x i at *
  constructor <;> linarith

/-- **A grid cover subordinate to two open sets.** -/
theorem exists_grid_cover {Y : Type*} [TopologicalSpace Y] {r : ℕ} (g : C(Cube r, Y))
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    ∃ (N : ℕ) (hN : 0 < N) (A B : Set (Cell r N)), DownClosed A ∧ DownClosed B ∧
      realSet hN A ∪ realSet hN B = univ ∧ (∀ x ∈ realSet hN A, g x ∈ U) ∧
        ∀ x ∈ realSet hN B, g x ∈ V := by
  classical
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Cube r)))
    (c := fun b : Bool => if b then g ⁻¹' U else g ⁻¹' V) isCompact_univ
    (fun b => by cases b <;> simp [hU.preimage g.continuous, hV.preimage g.continuous])
    (fun x _ => by
      have : g x ∈ U ∪ V := hUV ▸ mem_univ _
      rcases this with h | h
      · exact mem_iUnion.2 ⟨true, by simpa using h⟩
      · exact mem_iUnion.2 ⟨false, by simpa using h⟩)
  set N := ⌈1 / δ⌉₊ + 1 with hNdef
  have hN : 0 < N := by omega
  have hNp := Npos hN
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNp]
    have h1 : 1 / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
    have h2 : (N : ℝ) = ⌈1 / δ⌉₊ + 1 := by rw [hNdef]; push_cast; ring
    rw [div_le_iff₀ hδ] at h1
    rw [h2]
    nlinarith
  let isTop : Cell r N → Prop := fun c => ∀ i, (c i : ℕ) % 2 = 1
  let A : Set (Cell r N) := {d | ∃ c, isTop c ∧ box c ⊆ g ⁻¹' U ∧ Le d c}
  let B : Set (Cell r N) := {d | ∃ c, isTop c ∧ ¬ box c ⊆ g ⁻¹' U ∧ Le d c}
  have hboxball : ∀ c, isTop c → ∀ x ∈ box c, box c ⊆ ball x δ := fun c hc x hx y hy =>
    mem_ball.2 (lt_of_le_of_lt (by rw [dist_comm]; exact dist_le_of_mem_box hN hc hx hy) hNδ)
  refine ⟨N, hN, A, B, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d ⟨c, hc, hcU, hdc⟩ e hed
    exact ⟨c, hc, hcU, Le.trans hN hed hdc⟩
  · rintro d ⟨c, hc, hcU, hdc⟩ e hed
    exact ⟨c, hc, hcU, Le.trans hN hed hdc⟩
  · refine eq_univ_of_forall fun x => ?_
    set c := topAbove hN (carrier hN x)
    have hc : isTop c := topAbove_odd hN _
    have hx : Le (carrier hN x) c := le_topAbove hN _
    by_cases hcU : box c ⊆ g ⁻¹' U
    · exact Or.inl ⟨c, hc, hcU, hx⟩
    · exact Or.inr ⟨c, hc, hcU, hx⟩
  · rintro x ⟨c, hc, hcU, hdc⟩
    exact hcU ((mem_box_iff hN x c).2 hdc)
  · rintro x ⟨c, hc, hcU, hdc⟩
    have hxc : x ∈ box c := (mem_box_iff hN x c).2 hdc
    obtain ⟨b, hb⟩ := hball x (mem_univ _)
    cases b
    · simpa using hb (mem_ball_self hδ)
    · exfalso
      apply hcU
      intro y hy
      have := hb (hboxball c hc x hxc hy)
      simpa using this

end StableAdams.SimplicialSpaceRealization.Grid
