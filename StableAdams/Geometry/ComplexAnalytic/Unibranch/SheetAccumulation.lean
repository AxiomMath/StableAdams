module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Accumulation of sheet parts at the base point

Let `π : E → ℂⁿ` be a closed map. Let `W` be open, `Y := W ∖ Z` preconnected, and `O_x`, `O'`
disjoint open sets with `π⁻¹ W ⊆ O_x ∪ O'` and `O_x ∩ π⁻¹ y₀ = {x}`. Write `V := π⁻¹ W ∩ O_x`. Let
`A`, `A'` be disjoint open sets with `V ∩ π⁻¹ Y ⊆ A ∪ A'`, `A ⊆ V ∩ π⁻¹ Y` and `A` nonempty.
Suppose `π` is open at every point of `A` (`hopen`).

* `image_eq_of_clopen`: `π '' A = Y`. The image is open, closed in `Y` (closed map and the
  separation), and nonempty.
* **`exists_mem_near`**: if `Ω` is a set meeting every `M ∩ Y` (`M ∈ 𝓝 y₀`), then `A` has points
  over `Ω` in every neighbourhood of `x`.
-/

noncomputable section

open Filter Topology Set

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ} {E : Type*} [TopologicalSpace E] {π : E → Fin n → ℂ}

/-- **Clopen parts of `V` over `W ∖ Z` map onto `W ∖ Z`.** -/
theorem image_eq_of_clopen (hπ : IsClosedMap π) {W Y : Set (Fin n → ℂ)}
    (hY : IsPreconnected Y) (hYW : Y ⊆ W) {Ox O' A A' : Set E} (hO' : IsOpen O')
    (hdisj : Disjoint Ox O') (hcov : π ⁻¹' W ⊆ Ox ∪ O') (hA' : IsOpen A') (hAA' : Disjoint A A')
    (hAsub : A ⊆ Ox ∩ π ⁻¹' Y) (hcovA : Ox ∩ π ⁻¹' Y ⊆ A ∪ A') (hAne : A.Nonempty)
    (hopen : ∀ z ∈ A, ∀ N ∈ 𝓝 z, ∀ᶠ y in 𝓝 (π z), ∃ w ∈ N, π w = y) (hAo : IsOpen A) :
    π '' A = Y := by
  have hsub : π '' A ⊆ Y := by rintro _ ⟨z, hz, rfl⟩; exact (hAsub hz).2
  -- `π '' A` is open
  have hopenI : IsOpen (π '' A) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    filter_upwards [hopen z hz A (hAo.mem_nhds hz)] with y ⟨w, hw, hwy⟩
    exact ⟨w, hw, hwy⟩
  -- `closure A` misses `O'` and `A'`
  have hclO' : Disjoint (closure A) O' :=
    (Disjoint.closure_right (Disjoint.mono_left (fun z hz => (hAsub hz).1) hdisj).symm hO').symm
  have hclA' : Disjoint (closure A) A' := (Disjoint.closure_left hAA' hA')
  -- relatively closed
  have hclosed : closure (π '' A) ∩ Y ⊆ π '' A := by
    rintro y ⟨hy, hyY⟩
    have h1 : closure (π '' A) ⊆ π '' closure A := by
      have : IsClosed (π '' closure A) := hπ _ isClosed_closure
      exact closure_minimal (image_mono subset_closure) this
    obtain ⟨a, ha, rfl⟩ := h1 hy
    have haW : a ∈ π ⁻¹' W := hYW hyY
    have haOx : a ∈ Ox := by
      rcases hcov haW with h | h
      · exact h
      · exact absurd h (Set.disjoint_left.1 hclO' ha)
    rcases hcovA ⟨haOx, hyY⟩ with h | h
    · exact ⟨a, h, rfl⟩
    · exact absurd h (Set.disjoint_left.1 hclA' ha)
  -- preconnectedness
  obtain ⟨z₀, hz₀⟩ := hAne
  have hY' : Y ⊆ π '' A := by
    have hcl : IsClopen ((Subtype.val : Y → Fin n → ℂ) ⁻¹' (π '' A)) := by
      refine ⟨?_, hopenI.preimage continuous_subtype_val⟩
      rw [← closure_subset_iff_isClosed]
      intro y hy
      have hy' := closure_subtype.1 hy
      have hcl2 : (y : Fin n → ℂ) ∈ closure (π '' A) :=
        closure_mono (image_preimage_subset _ _) hy'
      exact hclosed ⟨hcl2, y.2⟩
    have : PreconnectedSpace Y := Subtype.preconnectedSpace hY
    rcases isClopen_iff.1 hcl with h | h
    · exact absurd (show (⟨π z₀, hsub ⟨z₀, hz₀, rfl⟩⟩ : Y) ∈ (∅ : Set Y) from
        h ▸ ⟨z₀, hz₀, rfl⟩) (notMem_empty _)
    · intro y hy
      have : (⟨y, hy⟩ : Y) ∈ (univ : Set Y) := trivial
      rw [← h] at this
      exact this
  exact Subset.antisymm hsub hY'

/-- **Sheet parts accumulate at `x` over any set dense near `y₀`.** -/
theorem exists_mem_near (hπ : IsClosedMap π) {W Y : Set (Fin n → ℂ)}
    {y₀ : Fin n → ℂ} {x : E} {Ox O' A : Set E} (hO' : IsOpen O')
    (hdisj : Disjoint Ox O') (hcov : π ⁻¹' W ⊆ Ox ∪ O') (hfib : Ox ∩ π ⁻¹' {y₀} ⊆ {x})
    (hy₀W : y₀ ∈ W) (hAsub : A ⊆ Ox) (himg : Y ⊆ π '' A) {Ω : Set (Fin n → ℂ)}
    (hΩ : ∀ M ∈ 𝓝 y₀, (M ∩ Y ∩ Ω).Nonempty) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ a ∈ A ∩ N, π a ∈ Ω := by
  have hclO' : Disjoint (closure A) O' :=
    (Disjoint.closure_right (Disjoint.mono_left hAsub hdisj).symm hO').symm
  set C := closure A \ interior N
  have hC : IsClosed C := isClosed_closure.sdiff isOpen_interior
  have hy₀C : y₀ ∉ π '' C := by
    rintro ⟨c, ⟨hcA, hcN⟩, hcy⟩
    have hcW : c ∈ π ⁻¹' W := by simp [mem_preimage, hcy, hy₀W]
    have hcOx : c ∈ Ox := by
      rcases hcov hcW with h | h
      · exact h
      · exact absurd h (Set.disjoint_left.1 hclO' hcA)
    have hcx : c = x := hfib ⟨hcOx, hcy⟩
    exact hcN (hcx ▸ mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨y, ⟨hyM, hyY⟩, hyΩ⟩ := hΩ _ ((hπ _ hC).isOpen_compl.mem_nhds hy₀C)
  obtain ⟨a, haA, rfl⟩ := himg hyY
  refine ⟨a, ⟨haA, ?_⟩, hyΩ⟩
  by_contra haN
  exact hyM ⟨a, ⟨subset_closure haA, fun h => haN (interior_subset h)⟩, rfl⟩

end AnalyticLocal

end StableAdams.EtaleHomotopyType
