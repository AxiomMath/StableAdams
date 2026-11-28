module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Precomposition of function complexes is contravariantly functorial

`pre_comp'`: for `g : K'' ⟶ K'` and `f : K' ⟶ K`, the precomposition maps of function complexes
into `E` satisfy `JInv.pre E (g ≫ f) = JInv.pre E f ≫ JInv.pre E g`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat

/-! ### Currying lemmas -/

section Curry

universe w

variable {K K' X E E' : SSet.{w}}

lemma pre_comp' {K'' : SSet.{w}} (f : K' ⟶ K) (g : K'' ⟶ K') :
    JInv.pre E (g ≫ f) = JInv.pre E f ≫ JInv.pre E g := by
  ext U h
  change ((g ≫ f) ▷ _) ≫ (h : K ⊗ _ ⟶ E) = (g ▷ _) ≫ (f ▷ _) ≫ (h : K ⊗ _ ⟶ E)
  rw [MonoidalCategory.comp_whiskerRight]
  exact Category.assoc _ _ _

end Curry

end StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
