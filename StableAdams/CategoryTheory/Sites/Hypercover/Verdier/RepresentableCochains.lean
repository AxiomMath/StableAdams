module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.LocalKilling
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps out of free abelian sheaves and free representables

For a presheaf of sets `P`, an abelian sheaf `F`, an object `U` of `C` and an abelian presheaf
`G`:

* `homFreeShEquiv P F : (a(ℤ[P]) ⟶ F) ≃+ (ℤ[P] ⟶ F)` (sheafification), natural in `P`
  (`homFreeShEquiv_naturality`);
* `homFreeYonedaEquiv U G : (ℤ[y U] ⟶ G) ≃+ G(U)` (free–forgetful adjunction and Yoneda), natural in
  `U` (`homFreeYonedaEquiv_naturality`).

For a simplicial object `V` of `C`, `repK V` is the simplicial presheaf of sets `y ∘ V` it
represents.
-/

noncomputable section

universe w' v u

open CategoryTheory Limits Opposite Simplicial Abelian

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- **Maps out of a sheafification**, additively. -/
def homFreeShEquiv (P : Cᵒᵖ ⥤ Type v) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeSh J P ⟶ F) ≃+ (P ⋙ AddCommGrpCat.free ⟶ F.obj) where
  toEquiv := (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _
  map_add' φ ψ := by
    change (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ (φ + ψ) =
      (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ φ +
        (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ ψ
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      Functor.map_add, Preadditive.comp_add]

lemma homFreeShEquiv_apply (P : Cᵒᵖ ⥤ Type v) (F : Sheaf J AddCommGrpCat.{v}) (φ : freeSh J P ⟶ F) :
    homFreeShEquiv J P F φ = etaF J P ≫ φ.hom := by
  change (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ φ = _
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Naturality of `homFreeShEquiv` in the presheaf. -/
lemma homFreeShEquiv_naturality {P' P : Cᵒᵖ ⥤ Type v} (w : P' ⟶ P) (F : Sheaf J AddCommGrpCat.{v})
    (φ : freeSh J P ⟶ F) :
    homFreeShEquiv J P' F ((presheafToSheaf J AddCommGrpCat.{v}).map
      (Functor.whiskerRight w AddCommGrpCat.free) ≫ φ) =
        Functor.whiskerRight w AddCommGrpCat.free ≫ homFreeShEquiv J P F φ := by
  rw [homFreeShEquiv_apply, homFreeShEquiv_apply]
  have hn := (sheafificationAdjunction J AddCommGrpCat.{v}).unit.naturality
    (Functor.whiskerRight w AddCommGrpCat.free)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom) hn.symm).trans
    (Category.assoc _ _ _))

/-- **Maps out of a free representable**, additively: `(ℤ[y U] ⟶ G) ≃+ G(U)`. -/
def homFreeYonedaEquiv (U : C) (G : Cᵒᵖ ⥤ AddCommGrpCat.{v}) :
    (yoneda.obj U ⋙ AddCommGrpCat.free ⟶ G) ≃+ G.obj (op U) where
  toEquiv := (adjP.homEquiv _ _).trans yonedaEquiv
  map_add' _ _ := rfl

/-- The generator `[𝟙 U]` of `ℤ[y U](U)`. -/
abbrev gen (U : C) : ((yoneda.obj U ⋙ AddCommGrpCat.free).obj (op U) : Type v) :=
  FreeAddCommGroup.of (𝟙 U)

lemma homFreeYonedaEquiv_apply (U : C) (G : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (φ : yoneda.obj U ⋙ AddCommGrpCat.free ⟶ G) :
    homFreeYonedaEquiv U G φ = φ.app (op U) (gen U) := rfl

lemma gen_naturality {U' U : C} (h : U' ⟶ U) :
    (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free).app (op U') (gen U') =
      (yoneda.obj U ⋙ AddCommGrpCat.free).map h.op (gen U) := by
  change FreeAddCommGroup.map (fun g => g ≫ h) (FreeAddCommGroup.of (𝟙 U')) =
    FreeAddCommGroup.map (fun g => h ≫ g) (FreeAddCommGroup.of (𝟙 U))
  simp

/-- **Naturality of `homFreeYonedaEquiv`** in the representing object. -/
lemma homFreeYonedaEquiv_naturality {U' U : C} (h : U' ⟶ U) (G : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (φ : yoneda.obj U ⋙ AddCommGrpCat.free ⟶ G) :
    homFreeYonedaEquiv U' G (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free ≫ φ) =
      G.map h.op (homFreeYonedaEquiv U G φ) := by
  rw [homFreeYonedaEquiv_apply, homFreeYonedaEquiv_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, gen_naturality, NatTrans.naturality_apply]

variable (F : Sheaf J AddCommGrpCat.{v}) (V : SimplicialObject C)

/-- The representable simplicial presheaf `y ∘ V`. -/
abbrev repK : SimplicialObject (Cᵒᵖ ⥤ Type v) := ((SimplicialObject.whiskering _ _).obj yoneda).obj V

end SheafCech

end StableAdams.EtaleHomotopyType
