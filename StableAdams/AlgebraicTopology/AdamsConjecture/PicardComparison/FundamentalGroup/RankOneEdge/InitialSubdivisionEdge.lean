module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def initialVertexElement {K : SSet.{1}} (e : K _⦋1⦌) : simplexCategoryOf K :=
  ULiftHom.objUp (K.elementsMk (op ⦋0⦌) (K.δ 1 e))

def initialVertexArrow {K : SSet.{1}} (e : K _⦋1⦌) :
    edgeElement e ⟶ initialVertexElement e :=
  ⟨⟨(SimplexCategory.δ 1).op, rfl⟩⟩

theorem firstVertexMap_initialVertexArrow {K : SSet.{1}} (e : K _⦋1⦌) :
    (firstVertexMap K).app (op ⦋1⦌) (ComposableArrows.mk₁ (initialVertexArrow e)) =
      K.σ 0 (K.δ 1 e) := by
  let c := ComposableArrows.mk₁ (initialVertexArrow e) ⋙
    (ULiftHom.down : simplexCategoryOf K ⥤ K.Elements) ⋙ CategoryOfElements.π K
  change K.map (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β c).op e = _
  have h : StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.β c = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 := by
    ext i : 3
    fin_cases i <;> rfl
  refine (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ K.map f.op e) h).trans ?_
  change K.map ((SimplexCategory.δ (n := 0) 1).op ≫ (SimplexCategory.σ (n := 0) 0).op) e = _
  rw [K.map_comp]
  rfl

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

def mayF4InitialSubdivisionEdge : (nerve (simplexCategoryOf (mayOperatorBar X))) _⦋1⦌ :=
  ComposableArrows.mk₁ (initialVertexArrow (mayF4BarEdge X J g))

theorem mayF4InitialSubdivision_first :
    (firstVertexMap (mayOperatorBar X)).app (op ⦋1⦌) (mayF4InitialSubdivisionEdge X J g) =
      (mayOperatorBar X).σ 0 ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g)) :=
  firstVertexMap_initialVertexArrow _

end StableAdams.EvenPicardSpectrum.MayRectification
