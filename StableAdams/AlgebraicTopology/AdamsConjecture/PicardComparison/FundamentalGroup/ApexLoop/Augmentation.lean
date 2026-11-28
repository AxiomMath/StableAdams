module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RectifiedEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.NormalizedAugmentation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- Generic Γ-space calculation: a composite `a ≫ f ≫ e.inv` evaluated at `x`, given the values
of `a` and of `f` through `e.hom`. Proved only from `GammaHom.ap_comp` and `e.hom_inv_id`. -/
theorem ap_comp_comp_inv_of_eq {A B C D : GammaSpace.{1}} (a : A ⟶ B) (f : B ⟶ C) (e : D ≅ C)
    (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A.obj.obj (FinPt.of n)).obj K)
    (w : (B.obj.obj (FinPt.of n)).obj K) (z : (D.obj.obj (FinPt.of n)).obj K)
    (ha : GammaHom.ap a n K x = w) (hf : GammaHom.ap f n K w = GammaHom.ap e.hom n K z) :
    GammaHom.ap (a ≫ f ≫ e.inv) n K x = z :=
  (GammaHom.ap_comp a (f ≫ e.inv) n K x).trans <|
    (congrArg (GammaHom.ap (f ≫ e.inv) n K) ha).trans <|
      (GammaHom.ap_comp f e.inv n K w).trans <|
        (congrArg (GammaHom.ap e.inv n K) hf).trans (GammaHom.inv_hom_apply e n K z)

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

/-- The `.hom` definitional bridge for the native May augmentation, by unfolding its definition. -/
theorem mayOperatorBarAugmentation_eq_comp :
    mayOperatorBarAugmentation X =
      augmentationOfSpan (inversePairLabelMay X) (mayOperatorBarFirstProjection X)
        (mayOperatorBarFirstOver X ≫ operatorBarToTotal (inversePairLabelMay X)) ≫
        forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv := by
  unfold mayOperatorBarAugmentation
  rfl

-- Declaration-local heartbeat budget for the kernel check of this one theorem
-- (a Linux check of the original proof hit a kernel deterministic timeout at the default).
set_option maxHeartbeats 1000000 in
theorem mayF4Augmentation_edge :
    (((mayOperatorBarAugmentation X).hom.app one).app d₁).toFun (mayF4RectifiedEdge X J g) =
      mayF4OriginalZeroSimplex X J g :=
  (congrArg (fun f => GammaHom.ap f 1 d₁ (mayF4RectifiedEdge X J g))
      (mayOperatorBarAugmentation_eq_comp X)).trans
    (ap_comp_comp_inv_of_eq _ (forgetLabelPairs X) (mayZeroSectionLabelIso X) 1 d₁ _ _ _
      (mayF4NormalizedAugmentation_edge X J g) (mayF4MarkedProjection X J g))

end StableAdams.EvenPicardSpectrum.MayRectification
