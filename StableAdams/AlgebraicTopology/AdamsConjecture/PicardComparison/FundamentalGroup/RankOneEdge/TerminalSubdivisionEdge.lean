module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

def mayF4SubdivisionEdge : (nerve (simplexCategoryOf (mayOperatorBar X))) _⦋1⦌ :=
  ComposableArrows.mk₁ (terminalVertexArrow (mayF4BarEdge X J g))

theorem mayF4Subdivision_first :
    (firstVertexMap (mayOperatorBar X)).app (op ⦋1⦌) (mayF4SubdivisionEdge X J g) =
      mayF4BarEdge X J g :=
  firstVertexMap_terminalVertexArrow _

private theorem mayF4BarEdge_fiber :
    (OpRec.ιF (OpRec.ofFunctor (mayOperatorBarDiagram X)) (CoCart.pt 1)).app (op ⦋1⦌)
      (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)) = mayF4BarEdge X J g := by
  apply ComposableArrows.ext₁ (by rfl) (by rfl)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem mayF4Subdivision_beta :
    ((firstVertexMap (mayOperatorBar X)) ≫ OpRec.beta (mayOperatorBarDiagram X)).app
        (op ⦋1⦌) (mayF4SubdivisionEdge X J g) =
      (RelNerve.fiberIncl (mayOperatorBarDiagram X) (CoCart.pt 1)).app (op ⦋1⦌)
        (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, mayF4Subdivision_first, ← mayF4BarEdge_fiber]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (OpRec.ιF_beta (mayOperatorBarDiagram X) (CoCart.pt 1)) (op ⦋1⦌)) _

end StableAdams.EvenPicardSpectrum.MayRectification
