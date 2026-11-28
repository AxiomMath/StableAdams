module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidImage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Collapse indexing for the graded rigid image

For a pointed map `d : A → B`, a non-basepoint `s : B` and the pointed fibre
`T_s = {a₀} ∪ d⁻¹{s}`, we compute `d_I(T_s)` and characterise the pointed `T ⊆ T_s`
with `d_I(T) = {b₀}`, including the empty-fibre and all-zero-grade cases.
-/

open Finset

namespace StableAdams.SectionedFibrationClassification

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
variable {d : A → B} {a₀ : A} {b₀ : B} {I : A → ℕ} {s : B}

/-- The pointed fibre `T_s = {a₀} ∪ d⁻¹{s}`. -/
def pointedFibre (d : A → B) (a₀ : A) (s : B) : Finset A :=
  insert a₀ (univ.filter fun a => d a = s)

lemma mem_pointedFibre {a : A} : a ∈ pointedFibre d a₀ s ↔ a = a₀ ∨ d a = s := by
  simp [pointedFibre]

lemma rigidImage_subset_pair (hd : d a₀ = b₀) {T : Finset A} (hT : T ⊆ pointedFibre d a₀ s) :
    rigidImage d b₀ I T ⊆ {b₀, s} := by
  intro b hb
  rw [mem_rigidImage] at hb
  rw [mem_insert, mem_singleton]
  rcases hb with h | ⟨hb, ⟨a, ha, rfl⟩, -⟩
  · exact Or.inl h
  · rcases mem_pointedFibre.1 (hT ha) with rfl | h
    · exact absurd hd hb
    · exact Or.inr h

/-- For pointed `T ⊆ T_s`, `d_I(T) = {b₀}` iff `T = {a₀}` or `T_s \ T` contains an index of
positive grade. -/
theorem rigidImage_eq_base_iff (hd : d a₀ = b₀) (hs : s ≠ b₀) {T : Finset A} (h0 : a₀ ∈ T)
    (hT : T ⊆ pointedFibre d a₀ s) :
    rigidImage d b₀ I T = {b₀} ↔ T = {a₀} ∨ ∃ a ∈ pointedFibre d a₀ s \ T, 0 < I a := by
  have hsmem : s ∈ rigidImage d b₀ I T ↔
      (∃ a ∈ T, d a = s) ∧ ∀ a, d a = s → a ∈ T ∨ I a = 0 := by
    rw [mem_rigidImage]; simp [hs]
  have hpair := rigidImage_subset_pair (I := I) hd hT
  have heq : rigidImage d b₀ I T = {b₀} ↔ s ∉ rigidImage d b₀ I T := by
    constructor
    · intro h hm; rw [h, mem_singleton] at hm; exact hs hm
    · intro hm
      apply le_antisymm
      · intro b hb
        rcases mem_insert.1 (hpair hb) with h | h
        · exact mem_singleton.2 h
        · rw [mem_singleton] at h; subst h; exact absurd hb hm
      · exact singleton_subset_iff.2 base_mem_rigidImage
  rw [heq, hsmem]
  have hT' : T = {a₀} ↔ ¬ ∃ a ∈ T, d a = s := by
    constructor
    · rintro rfl ⟨a, ha, has⟩
      rw [mem_singleton] at ha; subst ha; exact hs (has.symm.trans hd)
    · intro h
      ext a
      rw [mem_singleton]
      refine ⟨fun ha => ?_, fun ha => ha ▸ h0⟩
      rcases mem_pointedFibre.1 (hT ha) with h' | h'
      · exact h'
      · exact absurd ⟨a, ha, h'⟩ h
  rw [hT']
  constructor
  · intro h
    by_cases hex : ∃ a ∈ T, d a = s
    · right
      by_contra hpos
      push Not at hpos
      refine h ⟨hex, fun a ha => ?_⟩
      by_cases haT : a ∈ T
      · exact Or.inl haT
      · exact Or.inr (Nat.le_zero.1
          (hpos a (mem_sdiff.2 ⟨mem_pointedFibre.2 (Or.inr ha), haT⟩)))
    · exact Or.inl hex
  · rintro (h | ⟨a, ha, hpos⟩) ⟨hex, hall⟩
    · exact h hex
    · obtain ⟨haf, haT⟩ := mem_sdiff.1 ha
      rcases mem_pointedFibre.1 haf with rfl | has
      · exact haT h0
      · exact (hall a has).elim haT (Nat.pos_iff_ne_zero.1 hpos)

/-- If the fibre has positive total grade, `d_I(T) = {b₀}` iff some positive-grade index of
`T_s` is omitted from `T`. -/
theorem rigidImage_eq_base_iff_of_pos (hd : d a₀ = b₀) (hs : s ≠ b₀) {T : Finset A}
    (h0 : a₀ ∈ T) (hT : T ⊆ pointedFibre d a₀ s)
    (hpos : 0 < ∑ a ∈ univ.filter (fun a => d a = s), I a) :
    rigidImage d b₀ I T = {b₀} ↔ ∃ a ∈ pointedFibre d a₀ s \ T, 0 < I a := by
  rw [rigidImage_eq_base_iff hd hs h0 hT]
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · obtain ⟨a, ha, hIa⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have has : d a = s := (mem_filter.1 ha).2
    refine ⟨a, mem_sdiff.2 ⟨mem_pointedFibre.2 (Or.inr has), ?_⟩, Nat.pos_of_ne_zero hIa⟩
    rw [mem_singleton]; rintro rfl; exact hs (has.symm.trans hd)
  · exact h

/-- Collapse index set: the proper pointed subsets `T ⊊ T_s` with `d_I(T) = {b₀}`. -/
def collapseIndex (d : A → B) (a₀ : A) (b₀ : B) (I : A → ℕ) (s : B) : Set (Finset A) :=
  {T | a₀ ∈ T ∧ T ⊂ pointedFibre d a₀ s ∧ rigidImage d b₀ I T = {b₀}}

end StableAdams.SectionedFibrationClassification
