module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.PushHomeomorph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The push map along a moving finite point set

Let `a : V → (Fin n → ℂ)` and `v₀ : V`, with reference points `a v₀`.

* `exists_sep`: finitely many distinct points of `ℂ` are `r`-separated for some `r > 0`;
* `nbhdV a v₀ r = {v | ∑ ‖aᵢ v - aᵢ v₀‖ < r / 2}`: it is open for continuous `a` (`isOpen_nbhdV`),
  it contains `v₀` for `r > 0` (`mem_nbhdV`), and the displacement `a v - a v₀` of each of its
  points is admissible (`adm_of_mem`);
* `push_ne_iff`: for `v` in `nbhdV a v₀ r` and `r`-separated reference points,
  `push (a v₀) r (a v - a v₀) z ≠ a v i` iff `z ≠ a v₀ i`.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

lemma exists_sep {n : ℕ} (c : Fin n → ℂ) (hc : Function.Injective c) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → r ≤ ‖c i - c j‖ := by
  classical
  let s : Finset ℝ := (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).image fun p => ‖c p.1 - c p.2‖
  by_cases hs : s.Nonempty
  · refine ⟨s.min' hs, ?_, fun i j hij => s.min'_le _ (Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩)⟩
    obtain ⟨x, hx, hmin⟩ : ∃ x ∈ s, s.min' hs = x := ⟨_, s.min'_mem hs, rfl⟩
    rw [hmin]
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (hc h))
  · refine ⟨1, one_pos, fun i j hij => absurd ⟨_, Finset.mem_image.2 ⟨(i, j), by simp [hij], rfl⟩⟩ hs⟩

variable {V : Type*} [TopologicalSpace V] {n : ℕ} (a : V → Fin n → ℂ) (v₀ : V) (r : ℝ)

/-- The neighbourhood on which the push trivialization applies. -/
def nbhdV : Set V := {v | ∑ i, ‖a v i - a v₀ i‖ < r / 2}

lemma isOpen_nbhdV (ha : Continuous a) : IsOpen (nbhdV a v₀ r) :=
  isOpen_lt (continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp ha).sub continuous_const).norm) continuous_const

lemma mem_nbhdV (hr : 0 < r) : v₀ ∈ nbhdV a v₀ r := by
  simp [nbhdV, hr]

lemma adm_of_mem (hr : 0 < r) {v : V} (hv : v ∈ nbhdV a v₀ r) : Adm r (a v - a v₀) :=
  ⟨hr, by simpa [Pi.sub_apply] using hv.le⟩

lemma push_ne_iff (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ ‖a v₀ i - a v₀ j‖) {v : V} (hv : v ∈ nbhdV a v₀ r) (z : ℂ) (i : Fin n) :
    push (a v₀) r (a v - a v₀) z ≠ a v i ↔ z ≠ a v₀ i := by
  have hc := push_center (a v₀) r hr hsep (a v - a v₀) i
  simp only [Pi.sub_apply, add_sub_cancel] at hc
  rw [← hc]
  exact (pushHomeo (a v₀) r (adm_of_mem a v₀ r hr hv)).injective.ne_iff

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
