module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.EvenPicardSpectrum StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.EvenPicardSpectrum.MayRectification

/-- The actual rectified May source is special, by its actual augmentation
to the literal May Γ-space. -/
theorem sphereMayOperatorBarGamma_isSpecial (p : ℕ) [Fact p.Prime] :
    (sphereMayOperatorBarGamma p).IsSpecial := by
  let X := singularLocalTwoSphere p
  let comparison := mayZeroSectionLabelIso X
  have labelSpecial : (labelMay X).IsSpecial := mayRigSObjK_special _
  have comparisonWeak : GammaSpace.IsLevelWeakEquivalence comparison.hom.hom := by
    intro n
    have : IsIso (PtSSet.toSSet.map (comparison.hom.hom.app n)) :=
      (PtSSet.toSSet.mapIso ((StableAdams.GammaSpaceHomotopyTheory.IsReduced.ι ⋙ (evaluation _ _).obj n).mapIso
        comparison)).isIso_hom
    exact SSetW.isWeakEquivalence_of_isIso _
  have literalSpecial :=
    (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence _ comparisonWeak).2 labelSpecial
  exact (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence _
    (mayOperatorBarAugmentation_levelWeak X)).2 literalSpecial

end StableAdams.EvenPicardSpectrum.MayRectification
