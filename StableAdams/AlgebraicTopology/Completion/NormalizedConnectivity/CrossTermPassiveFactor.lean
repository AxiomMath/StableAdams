module

public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTerm
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate maps for cross terms with a passive factor

For a simplicial `R`-module `A` (any commutative ring `R`), a simplicial set `Y` and an
endomorphism `g : Y ⟶ Y`, let `XG A Y = U A ⊗ Y`.

* `gA`, `gY`, `gAY`: the endomorphisms `(x, y) ↦ (0, y)`, `(x, y) ↦ (x, g y)` and
  `(x, y) ↦ (0, g y)` of `XG A Y`, with their degreewise composites (`cA_A`, `cA_Y`, `cA_AY`,
  `cY_A`);
* `zP`: the endomorphism `(y, z) ↦ (0, z)` of `U B ⊗ C`, for a simplicial module `B` and a
  simplicial set `C`; `zM_zM`: the zero endomorphism `zM B` is idempotent.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthAll

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
 SSet
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
 StableAdams.GammaSpaceHomotopyTheory

variable {R : Type u} [CommRing R]

/-! ### The maps -/

section Maps

variable (A : SimplicialObject (ModuleCat.{u} R)) (Y : SSet.{u}) (g : Y ⟶ Y)

/-- `U A × Y`. -/
abbrev XG : SSet.{u} := U A ⊗ Y

/-- `(x, y) ↦ (0, y)`. -/
abbrev gA : XG A Y ⟶ XG A Y := zM A ⊗ₘ 𝟙 Y

/-- `(x, y) ↦ (x, g y)`. -/
abbrev gY : XG A Y ⟶ XG A Y := 𝟙 (U A) ⊗ₘ g

/-- `(x, y) ↦ (0, g y)`. -/
abbrev gAY : XG A Y ⟶ XG A Y := zM A ⊗ₘ g

variable {A Y g}

variable (A Y g)

variable (hg : g ≫ g = g)

lemma cA_A (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((gA A Y).app n)) ∘ ⇑(ConcreteCategory.hom ((gA A Y).app n)) =
      ⇑(ConcreteCategory.hom ((gA A Y).app n)) := rfl
lemma cA_Y (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((gA A Y).app n)) ∘ ⇑(ConcreteCategory.hom ((gY A Y g).app n)) =
      ⇑(ConcreteCategory.hom ((gAY A Y g).app n)) := rfl
lemma cA_AY (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((gA A Y).app n)) ∘ ⇑(ConcreteCategory.hom ((gAY A Y g).app n)) =
      ⇑(ConcreteCategory.hom ((gAY A Y g).app n)) := rfl
lemma cY_A (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((gY A Y g).app n)) ∘ ⇑(ConcreteCategory.hom ((gA A Y).app n)) =
      ⇑(ConcreteCategory.hom ((gAY A Y g).app n)) := rfl

end Maps

/-! ### The passive factor `U B ⊗ C` -/

section Passive

variable (A B : SimplicialObject (ModuleCat.{u} R)) (C : SSet.{u})

/-- `(y, z) ↦ (0, z)` on `U B × C`. -/
abbrev zP : (U B ⊗ C) ⟶ (U B ⊗ C) := zM B ⊗ₘ 𝟙 C

lemma zM_zM : zM B ≫ zM B = zM B := by
  ext n x
  rfl

end Passive

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthAll
