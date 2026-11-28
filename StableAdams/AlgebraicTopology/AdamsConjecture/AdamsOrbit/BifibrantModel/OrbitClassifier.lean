module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.OrbitComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
variable (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))

variable (hpq : p ≠ q)

/-- The named classifier of Theorem 5.12 transported to the actual strict derived coequalizer. -/
def placProjectiveStrictOrbitJ :
    Ho.obj (homotopyOrbits (placStrictConjAdams p q s) : Spectrum.{1}) ⟶
      Ho.obj (evenPicardSpectrum p) :=
  (placProjectiveStrictOrbitIso p q s).inv ≫ homotopyOrbitJ p q hpq

end StableAdams.PLocalStableAdamsConjecture
