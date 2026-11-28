module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ApexLoopDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence

@[expose] public section

/-!
# The same-frame left trace before the May roof

The physical forward loop in the rank-one square of Theorem 5.11 of
Kitchloo has the literal May trace of the indicated Adams frame.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private gammaCylinder_sameFrame_leftTrace from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ApexLoopDegree

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- The physical forward class and the apex loop of the supplied native
Adams label have the same ordered trace in the literal May spectrum. -/
theorem placCorrectedRankOneUnaryLeftForward_literalTrace_at_label
    (frame : RankOneFrame p q)
    {g : GK (rankOneFactors (singularLocalTwoSphere p) RankOneFractureZero.rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    placCorrectedRankOneUnaryLeftForward_trace p q hpq frame =
      stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p RankOneFractureZero.rankOne g).map
          (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) := by
  rw [placCorrectedRankOneUnaryLeftForward_stable,
    gammaCylinder_sameFrame_leftTrace p q hpq hg]

end StableAdams.PLocalStableAdamsConjecture
