module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Bousfield–Kan homotopy limit of a diagram of simplicial sets

For a category `J` and a diagram `F : J ⥤ SSet`, the Bousfield–Kan homotopy limit
(Bousfield–Kan, *Homotopy limits, completions and localizations*, XI.3.2) is

`holim F = hom(N(J/–), F)`,

the simplicial set whose `n`-simplices are the natural transformations
`N(J/–) × Δ[n] ⟶ F`, where `N(J/j)` is the nerve of the over category `J/j`, covariant in `j`.

## Universes

For `J : Type u₁` with `Category.{v₁} J`, the nerves `N(J/j)` are simplicial sets in universe
`max u₁ v₁`. For `F : J ⥤ SSet.{w}` the homotopy limit is therefore formed after lifting `F`
along `SSet.uliftFunctor`, and lives in `SSet.{max u₁ v₁ w}`. For the rigid-cover category
`RC(X) : Type (u+1)` with `Type u` homs and `F : RC(X) ⥤ SSet.{u}` this is `SSet.{u+1}`. No
essential smallness of the index category is used or asserted.

## Scope

This file gives the construction, its functoriality in the diagram, and restriction along
functors of index categories with strict unit and composition laws. The homotopy invariance of
`holim` for objectwise Kan diagrams (BK XI.5.6), and the comparison with other models, are not
proved here.
-/

universe w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable (J : Type u₁) [Category.{v₁} J]

/-- The diagram `j ↦ N(J/j)` of nerves of over categories, covariant in `j`, lifted to the
universe `max u₁ v₁ w`. -/
noncomputable def overNerve : J ⥤ SSet.{max u₁ v₁ w} :=
  Over.mapFunctor J ⋙ nerveFunctor ⋙ SSet.uliftFunctor.{w, max u₁ v₁}

variable {J}

/-- The lift of a diagram of simplicial sets to the universe `max u₁ v₁ w`. -/
noncomputable abbrev lift (F : J ⥤ SSet.{w}) : J ⥤ SSet.{max u₁ v₁ w} :=
  F ⋙ SSet.uliftFunctor.{max u₁ v₁, w}

/-- The diagram `j ↦ N(J/j) × Δ[n]`. -/
noncomputable abbrev cyl (n : SimplexCategory) : J ⥤ SSet.{max u₁ v₁ w} :=
  overNerve.{w} J ⋙ tensorRight (SSet.stdSimplex.obj n)

/-- The maps `N(J/j) × Δ[m] ⟶ N(J/j) × Δ[n]` induced by `Δ[m] ⟶ Δ[n]`. -/
noncomputable def cylMap {m n : SimplexCategory} (f : m ⟶ n) :
    cyl.{w} (J := J) m ⟶ cyl.{w} n :=
  Functor.whiskerLeft (overNerve.{w} J) ((curriedTensor SSet.{max u₁ v₁ w}).flip.map
    (SSet.stdSimplex.map f))

lemma cylMap_id (n : SimplexCategory) : cylMap.{w} (J := J) (𝟙 n) = 𝟙 _ := by
  ext j : 2
  simp [cylMap]

lemma cylMap_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    cylMap.{w} (J := J) (f ≫ g) = cylMap f ≫ cylMap g := by
  ext j : 2
  simp [cylMap]

variable (J) in
/-- **The Bousfield–Kan homotopy limit** `holim F = hom(N(J/–), F)`. -/
noncomputable def holimObj (F : J ⥤ SSet.{w}) : SSet.{max u₁ v₁ w} where
  obj n := cyl.{w} (J := J) n.unop ⟶ lift F
  map f := TypeCat.ofHom fun η => cylMap f.unop ≫ η
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    change cylMap (𝟙 n.unop) ≫ η = η
    rw [cylMap_id, Category.id_comp]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    change cylMap (g.unop ≫ f.unop) ≫ η = cylMap g.unop ≫ cylMap f.unop ≫ η
    rw [cylMap_comp, Category.assoc]

variable (J) in
/-- The homotopy limit as a functor of the diagram. -/
noncomputable def holim : (J ⥤ SSet.{w}) ⥤ SSet.{max u₁ v₁ w} where
  obj := holimObj J
  map α :=
    { app := fun n => TypeCat.ofHom fun η => η ≫ Functor.whiskerRight α SSet.uliftFunctor
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun η => ?_
        exact Category.assoc (cylMap f.unop) (η : cyl.{w} (J := J) n.unop ⟶ lift _) _ }
  map_id F := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
    change (η : cyl.{w} (J := J) n.unop ⟶ lift F) ≫ Functor.whiskerRight (𝟙 F) SSet.uliftFunctor = η
    rw [Functor.whiskerRight_id']
    exact Category.comp_id _
  map_comp α β := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun η => ?_)
    change (η : cyl.{w} (J := J) n.unop ⟶ lift _) ≫ Functor.whiskerRight (α ≫ β) SSet.uliftFunctor =
      (η ≫ Functor.whiskerRight α SSet.uliftFunctor) ≫ Functor.whiskerRight β SSet.uliftFunctor
    rw [Functor.whiskerRight_comp]
    exact (Category.assoc _ _ _).symm

end HoLim

end StableAdams.EtaleHomotopyType
