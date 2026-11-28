module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Right horns and right fibrations

The right horns are `Λ^i[r] ↪ Δ[r]` for `r ≥ 1` and `0 < i ≤ r`; right fibrations are their
right lifting class. This class is closed under identities, composition and pullback, every
right fibration is an inner fibration, and an inner fibration with quasicategory target has
quasicategory source.
-/

open CategoryTheory Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

/-- The right horn inclusions `Λ^i[r] ↪ Δ[r]`, `r ≥ 1`, `0 < i ≤ r`. -/
inductive rightHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (h0 : 0 < i) : rightHornInclusions Λ[n + 1, i].ι

/-- Right fibrations: the right lifting class of the right horns. -/
def rightFibrations : MorphismProperty SSet.{u} := rightHornInclusions.rlp

/-- Inner horns are right horns. -/
lemma innerHornInclusions_le_rightHornInclusions :
    innerHornInclusions.{u} ≤ rightHornInclusions.{u} := by
  rintro _ _ _ ⟨i, h0, -⟩
  exact rightHornInclusions.intro i h0

/-- **Right horns and their elementary lifting closure.** -/
theorem rightFibrations_closure :
    rightFibrations.{u}.IsMultiplicative ∧ rightFibrations.{u}.IsStableUnderBaseChange ∧
      rightFibrations.{u} ≤ innerFibrations.{u} ∧
      ∀ {X Y : SSet.{u}} (p : X ⟶ Y), InnerFibration p → Quasicategory Y → Quasicategory X :=
  ⟨inferInstanceAs (rightHornInclusions.rlp.IsMultiplicative),
    inferInstanceAs (rightHornInclusions.rlp.IsStableUnderBaseChange),
    MorphismProperty.antitone_rlp innerHornInclusions_le_rightHornInclusions,
    fun p _ _ => quasicategory_of_innerFibration p⟩

end StableAdams.SectionedFibrationClassification
