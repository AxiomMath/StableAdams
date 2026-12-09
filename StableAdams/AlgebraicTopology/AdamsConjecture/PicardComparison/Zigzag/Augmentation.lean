module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FiberwiseWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.SimplexwiseWeakBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

abbrev mayOperatorBarFirstProjection : nerve (simplexCategoryOf (mayOperatorBar X)) ⟶ CoCart.NFin.{1} :=
  nerveMap (firstTag (mayOperatorBarTag X))

def mayOperatorBarFirstOver :
    Over.mk (mayOperatorBarFirstProjection X) ⟶ Over.mk (mayOperatorBarTag X) :=
  Over.homMk (firstVertexMap (mayOperatorBar X)) (nerveMap_firstTag (mayOperatorBarTag X)).symm

def mayOperatorBarAugmentation :
    PicardGamma.gamma (mayOperatorBarFirstProjection X) ⟶ mayZeroSectionGamma X :=
  augmentationOfSpan (inversePairLabelMay X) (mayOperatorBarFirstProjection X)
    (mayOperatorBarFirstOver X ≫ operatorBarToTotal (inversePairLabelMay X)) ≫
      forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv

theorem mayOperatorBarAugmentation_levelWeak :
    GammaSpace.IsLevelWeakEquivalence (mayOperatorBarAugmentation X).hom := by
  let A := inversePairLabelMay X
  let a := mayOperatorBarFirstOver X ≫ operatorBarToTotal A
  have ha : CommaRect.IsWL (mayOperatorBarFirstProjection X) (rectifiedProjection A) a.left (Over.w a) := by
    intro b
    change SSetW.IsWeakEquivalence ((CommaRect.Lfun.map (mayOperatorBarFirstOver X ≫ operatorBarToTotal A)).app b)
    rw [Functor.map_comp, NatTrans.comp_app]
    exact (firstVertexMap_WL (mayOperatorBarTag X) b).comp
      (Univ.simplexwise_weak_maps_under_arbitrary_base_change.2
        (OpRec.beta (rectifiedTotalDiagram A)) (OpRec.beta_proj (rectifiedTotalDiagram A))
        (OpRec.beta_sx_weak (rectifiedTotalDiagram A)) b)
  intro n
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map
    ((augmentationOfSpan A (mayOperatorBarFirstProjection X) a ≫
      forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv).hom.app n))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  exact (augmentationOfSpan_levelWeak A _ a ha n).comp ((forgetLabelPairs_levelWeak X n).comp
    (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.EvenPicardSpectrum.MayRectification
