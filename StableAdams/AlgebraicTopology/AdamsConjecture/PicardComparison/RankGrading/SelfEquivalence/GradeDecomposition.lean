module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

abbrev mayZeroSectionGammaGradeFamily := fiberFam (BGX X).G 1

private abbrev unary := FinPt.of 1
private abbrev unarySpace := PtSSet.toSSet.obj ((mayZeroSectionGamma X).obj.obj unary)

/-- The grade decomposition of the actual unary space, in the direction of its inclusions. -/
def mayZeroSectionGammaGradeIso : sig (mayZeroSectionGammaGradeFamily X) ≅ unarySpace X :=
  (gradedSigmaIso (BGX X).G 1).symm ≪≫
    asIso (PtSSet.toSSet.map ((mayZeroSectionLabelIso X).inv.hom.app unary))

def mayZeroSectionGammaGradeInclusion (i : ULift.{1} (Vec 1)) :
    mayZeroSectionGammaGradeFamily X i ⟶ unarySpace X :=
  sigι _ i ≫ (mayZeroSectionGammaGradeIso X).hom

theorem mayZeroSectionGammaGradeInclusion_app (i : ULift.{1} (Vec 1)) (k : SimplexCategoryᵒᵖ)
    (s : (mayZeroSectionGammaGradeFamily X i).obj k) :
    (mayZeroSectionGammaGradeInclusion X i).app k s =
      (PtSSet.toSSet.map ((mayZeroSectionLabelIso X).inv.hom.app unary)).app k s.val := rfl

end StableAdams.EvenPicardSpectrum
