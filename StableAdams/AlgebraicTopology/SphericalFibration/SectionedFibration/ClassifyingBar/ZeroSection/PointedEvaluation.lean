module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Reduced
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.ConnectedCover

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

private theorem evaluation_map_point {F G : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}}
    (α : F ⋙ PtSSet.toSSet ⟶ G ⋙ PtSSet.toSSet) (hG : StableAdams.GammaSpaceHomotopyTheory.IsReduced G)
    (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) :
    (α.app Y).app K ((F.obj Y).obj K).point = ((G.obj Y).obj K).point := by
  let Z := StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0
  let d : Z ⟶ Y := StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero Y
  let z : (F.obj Z).obj K := ((F.obj Z).obj K).point
  have hzero : (α.app Z).app K z = ((G.obj Z).obj K).point :=
    (hG K).elim _ _
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality d) K) z
  change (α.app Y).app K (((F.map d).app K).toFun z) =
    ((G.map d).app K).toFun ((α.app Z).app K z) at e
  change (α.app Y).app K (((F.map d).app K).toFun ((F.obj Z).obj K).point) =
    ((G.map d).app K).toFun ((α.app Z).app K z) at e
  rw [((F.map d).app K).map_point, hzero, ((G.map d).app K).map_point] at e
  exact e

private def liftEvaluation {F G : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}}
    (α : F ⋙ PtSSet.toSSet ⟶ G ⋙ PtSSet.toSSet) (hG : StableAdams.GammaSpaceHomotopyTheory.IsReduced G) : F ⟶ G where
  app Y := liftHom (α.app Y) (evaluation_map_point α hG Y)
  naturality Y T d := by
    apply ext_of_toSSet
    simp only [CategoryTheory.Functor.map_comp, toSSet_map_liftHom]
    exact α.naturality d

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (h : IsSectioned X A)

end StableAdams.SectionedFibrationClassification.CBar
