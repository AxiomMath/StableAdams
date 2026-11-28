module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularProduct
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pairing and kification squares for simplicial spaces

* `topProdLift`: the pairing of two maps of simplicial spaces into the levelwise product
  `topProd`;
* `kifyInv_sqT`: `Sing` of the realization of a map of simplicial spaces is compatible with the
  singular kification isomorphisms `singKifyIso`.
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
open StableAdams.EtaleHomotopyType.AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.ModP.Et

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal

set_option maxHeartbeats 4000000

/-! ### Generic pieces -/

/-- Pairing into the levelwise product of simplicial spaces. -/
def topProdLift {W Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : W ⟶ Y) (g : W ⟶ Z) : W ⟶ topProd Y Z where
  app s := TopCat.ofHom ⟨fun w => (f.app s w, g.app s w), (f.app s).hom.continuous.prodMk (g.app s).hom.continuous⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun w =>
    Prod.ext (ConcreteCategory.congr_hom (f.naturality α) w) (ConcreteCategory.congr_hom (g.naturality α) w)

/-- `Sing` of the realization is natural against the singular kification, for maps of simplicial spaces. -/
theorem kifyInv_sqT {Y Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Z) :
    TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map f)) ≫
        (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z))).inv =
      (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Y))).inv ≫
        TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.kmap f)) := by
  have hk : (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Y))).hom ≫
        TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map f)) =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.kmap f)) ≫
        (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z))).hom :=
    (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
      (ConcreteCategory.hom_ext _ _ fun _ => rfl)).trans (TopCat.toSSet.map_comp _ _))
  rw [Iso.eq_inv_comp, ← Category.assoc, hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
