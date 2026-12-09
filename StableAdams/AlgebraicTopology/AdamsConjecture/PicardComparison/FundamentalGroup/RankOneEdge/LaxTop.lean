module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LaxTopEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalFiberArrow
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev s := mayF4BarEdge X J g

theorem mayF4NativeGrothArrow_initial :
    mayOperatorBarGrothArrow X (initialVertexArrow (s X J g)) =
      mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 1) (s X J g) := by
  unfold mayOperatorBarGrothArrow
  exact Category.comp_id _

theorem mayF4NativeGrothArrowAt_base (v : ⦋0⦌ ⟶ ⦋1⦌) :
    Arrow.mk (mayOperatorBarGrothArrowAt X v (s X J g)).base = Arrow.mk (𝟙 (CoCart.pt.{1} 1)) := by
  change Arrow.mk (mayOperatorBarSkip X (s X J g) (v.toOrderHom 0)) = _
  generalize v.toOrderHom 0 = i
  fin_cases i <;> rfl

theorem mayF4LaxTop_terminal (h : MayOperatorBarGrothLaws X) :
    HEq (Arrow.mk (topv (laxSimp (mayOperatorBarLaxCone X h) (mayF4SubdivisionEdge X J g))).hom)
      (Arrow.mk (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 0) (s X J g)).fiber) := by
  let f := terminalVertexArrow (s X J g)
  refine (heq_of_eq (laxSimp_mk₁_top_arrow (mayOperatorBarLaxCone X h) f)).trans ?_
  refine (transportedGrothCone_arrow (mayOperatorBarGrothFunctor X h) _
    (mayOperatorBarGrothFunctor_base X h) f).trans ?_
  have hφ := mayF4NativeGrothArrow X J g
  exact hφ ▸ HEq.rfl

theorem mayF4LaxTop_initial (h : MayOperatorBarGrothLaws X) :
    HEq (Arrow.mk (topv (laxSimp (mayOperatorBarLaxCone X h) (mayF4InitialSubdivisionEdge X J g))).hom)
      (Arrow.mk (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 1) (s X J g)).fiber) := by
  let f := initialVertexArrow (s X J g)
  refine (heq_of_eq (laxSimp_mk₁_top_arrow (mayOperatorBarLaxCone X h) f)).trans ?_
  refine (transportedGrothCone_arrow (mayOperatorBarGrothFunctor X h) _
    (mayOperatorBarGrothFunctor_base X h) f).trans ?_
  have hφ := mayF4NativeGrothArrow_initial X J g
  exact hφ ▸ HEq.rfl

end StableAdams.EvenPicardSpectrum.MayRectification
