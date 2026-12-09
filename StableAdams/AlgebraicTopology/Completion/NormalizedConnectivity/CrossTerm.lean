module

public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTerm
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate-zeroing maps of `U A × U B` for two simplicial modules

For simplicial `R`-modules `A`, `B` (any commutative ring `R`) let `XP A B = U A ⊗ U B`.

* `f21`, `f12`, `f22`: the endomorphisms `(x, y) ↦ (0, y)`, `(x, y) ↦ (x, 0)` and
  `(x, y) ↦ (0, 0)` of `XP A B`, with their degreewise composites (`comp21_21`, …, `comp12_22`);
* `zM_comp_Umap`: the zero endomorphism `zM` commutes with `Umap f` for every map `f` of
  simplicial modules;
* `subsingleton_alt_of_moore`: if Moore homology vanishes in a degree, so does the homology of the
  alternating face map complex.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
 SSet
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two StableAdams.GammaSpaceHomotopyTheory

variable {R : Type u} [CommRing R]

/-! ### Alternating versus Moore homology -/

section AltMoore

/-- Moore homology vanishing gives alternating homology vanishing. -/
lemma subsingleton_alt_of_moore (X : SimplicialObject (ModuleCat.{u} R)) (k : ℕ)
    (h : Subsingleton ((moore X).homology k)) :
    Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj X).homology k) := by
  have hI : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app X) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := X)).quasiIso_hom.quasiIsoAt k)
  exact ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app X) k)).2).subsingleton

/-- A module on which the identity is zero is a subsingleton. -/
lemma subsingleton_of_id_eq_zero {M : ModuleCat.{u} R} (h : 𝟙 M = 0) : Subsingleton M :=
  ⟨fun a b => by
    have ha : a = 0 := congrArg (fun φ => φ.hom a) h
    have hb : b = 0 := congrArg (fun φ => φ.hom b) h
    rw [ha, hb]⟩

end AltMoore

/-! ### The maps -/

section Maps

variable (A B : SimplicialObject (ModuleCat.{u} R))

/-- `U A × U B`. -/
abbrev XP : SSet.{u} := U A ⊗ U B

/-- `(x, y) ↦ (0, y)`. -/
abbrev f21 : XP A B ⟶ XP A B := zM A ⊗ₘ 𝟙 (U B)

/-- `(x, y) ↦ (x, 0)`. -/
abbrev f12 : XP A B ⟶ XP A B := 𝟙 (U A) ⊗ₘ zM B

/-- `(x, y) ↦ (0, 0)`. -/
abbrev f22 : XP A B ⟶ XP A B := zM A ⊗ₘ zM B

lemma comp21_21 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f21 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f21 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f21 A B).app n)) := rfl
lemma comp21_12 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f21 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f12 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f22 A B).app n)) := rfl
lemma comp21_22 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f21 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f22 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f22 A B).app n)) := rfl
lemma comp12_21 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f12 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f21 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f22 A B).app n)) := rfl
lemma comp12_12 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f12 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f12 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f12 A B).app n)) := rfl
lemma comp12_22 (n : SimplexCategoryᵒᵖ) :
    ⇑(ConcreteCategory.hom ((f12 A B).app n)) ∘ ⇑(ConcreteCategory.hom ((f22 A B).app n)) =
      ⇑(ConcreteCategory.hom ((f22 A B).app n)) := rfl

end Maps

/-! ### Naturality of the zero endomorphism -/

section Transfer

variable {A B A' B' : SimplicialObject (ModuleCat.{u} R)}

lemma zM_comp_Umap (f : A' ⟶ A) : zM A' ≫ Umap f = Umap f ≫ zM A := by
  ext n x
  exact map_zero (f.app n).hom

end Transfer

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth
