module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBar
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderClassifier
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.Augmentation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray
open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
  (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))
  (hpq : p ≠ q)

/-- Compare the actual strict cylinder and the corrected Γ action bar by their
specified comparisons with the named orbit and the marked reduced bar. -/
def placStrictCylinderToCorrectedActionBarIso :
    Ho.obj (placStrictAdamsCylinder p q s) ≅ Ho.obj (placCorrectedActionBar p q hpq) :=
  placStrictAdamsCylinderIso p q s ≪≫ (placProjectiveStrictOrbitIso p q s).symm ≪≫
    (markedOrbitBarIso p q).symm ≪≫ placMarkedActionBarCorrectedIso p q hpq

end StableAdams.PLocalStableAdamsConjecture
