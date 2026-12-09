module

public import Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular complexes of products of simplicial spaces

`Sing (A × B) ≅ Sing A × Sing B` in each degree (`singProdEquiv`), and for simplicial spaces the
diagonal singular set of a levelwise product is the product of the diagonal singular sets
(`diagSingProdIso`, into `StableAdams.ArithmeticFractureSquare.Bar.prodSSet`). This is the analytic
counterpart of the product splitting of action nerves.
-/

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- Continuous maps into a product are pairs of continuous maps. -/
def prodCMEquiv (X A B : Type) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] :
    C(X, A × B) ≃ C(X, A) × C(X, B) where
  toFun f := (ContinuousMap.fst.comp f, ContinuousMap.snd.comp f)
  invFun p := p.1.prodMk p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Sing (A × B) ≅ Sing A × Sing B` in each degree. -/
def singProdEquiv (A B : TopCat.{0}) (s : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of (A × B))).obj s ≃ (TopCat.toSSet.obj A).obj s × (TopCat.toSSet.obj B).obj s :=
  (TopCat.toSSetObjEquiv _ s).trans
    ((prodCMEquiv _ A B).trans
      ((TopCat.toSSetObjEquiv A s).symm.prodCongr (TopCat.toSSetObjEquiv B s).symm))

/-- The levelwise product of two simplicial spaces. -/
abbrev topProd (Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (Y.obj s × Z.obj s)
  map α := TopCat.ofHom ⟨fun p => (Y.map α p.1, Z.map α p.2), by fun_prop⟩
  map_id s := by
    ext p
    · exact ConcreteCategory.congr_hom (Y.map_id s) p.1
    · exact ConcreteCategory.congr_hom (Z.map_id s) p.2
  map_comp α β := by
    ext p
    · exact ConcreteCategory.congr_hom (Y.map_comp α β) p.1
    · exact ConcreteCategory.congr_hom (Z.map_comp α β) p.2

/-- The diagonal singular simplicial set of a simplicial space. -/
abbrev diagSing (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : SSet.{0} := bisimplicialDiag.obj (Y ⋙ TopCat.toSSet)

/-- **The diagonal singular set of a product of simplicial spaces is the product of the diagonal singular sets.** -/
def diagSingProdIso (Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diagSing (topProd Y Z) ≅ StableAdams.ArithmeticFractureSquare.Bar.prodSSet (diagSing Y) (diagSing Z) :=
  NatIso.ofComponents (fun s => (singProdEquiv (Y.obj s) (Z.obj s) s).toIso) fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The product of two maps of simplicial spaces. -/
abbrev topProdMap {Y Z Y' Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    topProd Y Z ⟶ topProd Y' Z' where
  app s := TopCat.ofHom ⟨fun p => (f.app s p.1, g.app s p.2), by fun_prop⟩
  naturality s t α := by
    ext p
    · exact ConcreteCategory.congr_hom (f.naturality α) p.1
    · exact ConcreteCategory.congr_hom (g.naturality α) p.2

/-- The map of diagonal singular sets of a map of simplicial spaces. -/
abbrev diagSingMap {Y Y' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Y') : diagSing Y ⟶ diagSing Y' :=
  bisimplicialDiag.map (Functor.whiskerRight f TopCat.toSSet)

variable (R : Type) [CommRing R]

end StableAdams.ArithmeticFractureSquare.PointNerve
