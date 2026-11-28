module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChain

@[expose] public section

/-!
# The first target vertex of a two-colouring of an ordinal

Kitchloo, proof of Theorem 5.12. For a monotone colouring `Fin (n+1) →o Fin 2` with at least one target (colour `1`), the first target
`r` cuts the ordinal: a vertex is a source exactly when it precedes `r`. The definition depends only
on the colouring, so every mixed subinterval of a split reuses the same `r`.
-/

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {n : ℕ} (colour : Fin (n + 1) →o Fin 2)

/-- The first target vertex of a colouring that has a target. -/
def mayPrismFirstTarget (h : ∃ b, colour b ≠ 0) : Fin (n + 1) :=
  (Finset.univ.filter fun j => colour j ≠ 0).min' (by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)

theorem mayPrismFirstTarget_ne_zero (h : ∃ b, colour b ≠ 0) :
    colour (mayPrismFirstTarget colour h) ≠ 0 := by
  unfold mayPrismFirstTarget
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => colour j ≠ 0) _)).2

theorem mayPrismFirstTarget_le (h : ∃ b, colour b ≠ 0) {b : Fin (n + 1)} (hb : colour b ≠ 0) :
    mayPrismFirstTarget colour h ≤ b := by
  unfold mayPrismFirstTarget
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)

/-- **The first target is the cut of the colouring.** -/
theorem mayPrismFirstTarget_cut (h : ∃ b, colour b ≠ 0) (j : Fin (n + 1)) :
    colour j = 0 ↔ j < mayPrismFirstTarget colour h := by
  constructor
  · intro hj
    by_contra hle
    have hmono := colour.monotone (not_lt.mp hle)
    have hr := mayPrismFirstTarget_ne_zero colour h
    rw [hj] at hmono
    exact hr (le_antisymm hmono (Fin.zero_le _))
  · intro hlt
    by_contra hj
    exact absurd (mayPrismFirstTarget_le colour h hj) (not_le.mpr hlt)

/-- The first target as a gap of a mixed interval from a source `a` to a target `b`. -/
def mayPrismFirstTargetGap {a b : Fin (n + 1)} (ha : colour a = 0) (hb : colour b ≠ 0) :
    StableAdams.SectionedFibrationClassification.FreeChain.Gap a b :=
  ⟨mayPrismFirstTarget colour ⟨b, hb⟩,
    (mayPrismFirstTarget_cut colour ⟨b, hb⟩ a).mp ha, mayPrismFirstTarget_le colour ⟨b, hb⟩ hb⟩

/-- Every mixed subinterval reads the same first target. -/
theorem mayPrismFirstTargetGap_val {a b : Fin (n + 1)} (ha : colour a = 0) (hb : colour b ≠ 0)
    (h : ∃ b, colour b ≠ 0) :
    (mayPrismFirstTargetGap colour ha hb).val = mayPrismFirstTarget colour h := rfl

theorem mayPrismFirstTargetGap_cut {a b : Fin (n + 1)} (ha : colour a = 0) (hb : colour b ≠ 0)
    (j : Fin (n + 1)) :
    colour j = 0 ↔ j < (mayPrismFirstTargetGap colour ha hb).val :=
  mayPrismFirstTarget_cut colour ⟨b, hb⟩ j

end StableAdams.EvenPicardSpectrum.MayRectification
