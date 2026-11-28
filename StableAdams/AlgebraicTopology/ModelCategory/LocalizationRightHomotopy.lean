module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Mathlib inputs on localization and right homotopy

Each theorem below restates a Mathlib result in the form used in this library: the nerve of a
functor, maps in the localization of a model category and right homotopy, objectwise functorial
factorizations in a functor category, and the edge relation of `SSet.π₀`.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory

namespace LocalizationRightHomotopy







/-! ### The nerve of a functor -/

theorem nerveMap_app {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (n : SimplexCategoryᵒᵖ) (x : (nerve C).obj n) :
    (show ComposableArrows D n.unop.len from (nerveMap F).app n x) =
      (show ComposableArrows C n.unop.len from x) ⋙ F :=
  rfl

/-! ### Localization and right homotopy -/

section Model

variable {C : Type*} [Category C] [ModelCategory C]

theorem localization_map_surjective {H : Type*} [Category H] (L : C ⥤ H)
    [L.IsLocalization (weakEquivalences C)] (X Y : C) [IsCofibrant X] [IsFibrant Y] :
    Function.Surjective (L.map : (X ⟶ Y) → _) :=
  map_surjective_of_isLocalization L X Y

theorem localization_map_eq_iff {H : Type*} [Category H] (L : C ⥤ H)
    [L.IsLocalization (weakEquivalences C)] (X Y : C) [IsCofibrant X] [IsFibrant Y] {f g : X ⟶ Y} :
    RightHomotopyRel f g ↔ L.map f = L.map g :=
  RightHomotopyRel.iff_map_eq L X Y

theorem rightHomotopy_good {X Y : C} {f g : X ⟶ Y} (h : RightHomotopyRel f g) :
    ∃ P : PathObject Y, P.IsGood ∧ Nonempty (P.RightHomotopy f g) :=
  h.exists_good_pathObject

theorem rightHomotopy_extension {A B X : C} {P : PathObject B} {f₀ f₁ : A ⟶ B} [IsFibrant B]
    [P.IsGood] (h : P.RightHomotopy f₀ f₁) (i : A ⟶ X) [Cofibration i] (l₀ : X ⟶ B)
    (hl : i ≫ l₀ = f₀) : ∃ (l₁ : X ⟶ B) (h' : P.RightHomotopy l₀ l₁), i ≫ h'.h = h.h :=
  h.homotopy_extension i l₀ hl



end Model





/-! ### Functorial factorizations in functor categories -/

/-- Objectwise functorial factorizations in a functor category. -/
def functorCategoryFactorization {C : Type*} [Category C] {W₁ W₂ : MorphismProperty C}
    (data : W₁.FunctorialFactorizationData W₂) (J : Type*) [Category J] :
    (W₁.functorCategory J).FunctorialFactorizationData (W₂.functorCategory J) :=
  data.functorCategory J





/-! ### Connected components -/

theorem pi0Rel_iff {X : SSet} (x₀ x₁ : X _⦋0⦌) :
    SSet.π₀Rel x₀ x₁ ↔ Nonempty (X.Edge x₀ x₁) := Iff.rfl

end LocalizationRightHomotopy

end StableAdams.GammaSpaceHomotopyTheory
