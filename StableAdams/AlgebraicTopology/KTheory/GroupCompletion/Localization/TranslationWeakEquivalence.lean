module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Translation
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Translations of `S⁻¹𝒰` compose additively

* **`trF_comp`**: `trF o ⋙ trF o' = trF (o + o')`, and **`trF_zero`**: `trF (0, 0)` is the identity.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- **Translations compose additively.** -/
theorem trF_comp (o o' : ℕ × ℕ) : (trF o).comp (trF o') = trF (o.1 + o'.1, o.2 + o'.2) := by
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => ?_)
  · change (((a : ℕ × ℕ).1 + o.1) + o'.1, ((a : ℕ × ℕ).2 + o.2) + o'.2) =
      ((a : ℕ × ℕ).1 + (o.1 + o'.1), (a : ℕ × ℕ).2 + (o.2 + o'.2))
    rw [Nat.add_assoc, Nat.add_assoc]
  · change sTen (sTen (f : SMor) (sId o)) (sId o') = sTen (f : SMor) (sId (o.1 + o'.1, o.2 + o'.2))
    exact (sTen_assoc _ _ _).trans (congrArg (sTen _) (sTen_sId _ _))

/-- **Translation by the unit object is the identity.** -/
theorem trF_zero : trF (0, 0) = ContArrowFunctor.id sContPermCat.toContArrowCat :=
  ContArrowFunctor.ext' (funext fun _ => rfl) (funext fun f => sTen_sId_zero (f : SMor))

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
