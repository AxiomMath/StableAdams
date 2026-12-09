module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ReturnLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ReturnLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ApexLoopClass

@[expose] public section

/-!
# The actual sphere-bar return in the unary square

At the left arrow of the rank-one square in Kitchloo's paper, the interval
contributes a constant path and the return carries the same-frame trace.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private frameVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
open private sphereLeft sphereMay forward chosenClosing from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
open private unaryReal unaryAdams unaryVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private sphereBase sphereBase_invariant from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ReturnLoop

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- The physical forward class maps to the class of its actual return in the sphere bar. -/
theorem placCorrectedRankOneUnaryToSphereBar_forwardClass_eq_return
    (z : unaryReal p q hpq) (c : Path (unaryAdams p q hpq z) z) :
    FundamentalGroup.map (sphereLeft p q hpq) (unaryVertex p q hpq z)
      (FundamentalGroup.fromPath ⟦placCorrectedRankOneUnaryForwardLoop p q hpq z c⟧) =
      FundamentalGroup.fromPath ⟦placCorrectedRankOneUnarySphereBarReturn p q hpq z c⟧ :=
  congrArg FundamentalGroup.fromPath
    (Quotient.sound (placCorrectedRankOneUnaryToSphereBar_forward_homotopic_return p q hpq z c))

/-- Every closing at the physical mark has the same-frame trace before the literal May roof. -/
theorem placCorrectedRankOneUnarySphereBarReturn_literalTrace_at_label
    (frame : RankOneFrame p q)
    (c : Path (unaryAdams p q hpq (frameVertex p q hpq frame)) (frameVertex p q hpq frame))
    {g : GK (rankOneFactors (singularLocalTwoSphere p) RankOneFractureZero.rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    let z := frameVertex p q hpq frame
    let B := sphereMay p
    let x := sphereBase p q hpq z
    Multiplicative.toAdd (placQZeroTrace (mayZeroSectionSpectrum p) (B x)
      (FundamentalGroup.map B x (FundamentalGroup.fromPath
        ⟦placCorrectedRankOneUnarySphereBarReturn p q hpq z c⟧))) =
      stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p RankOneFractureZero.rankOne g).map
          (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) := by
  let z := frameVertex p q hpq frame
  let x := sphereBase p q hpq z
  let B := sphereMay p
  let d := chosenClosing p q hpq frame
  let F := fun a : FundamentalGroup _ x =>
    Multiplicative.toAdd (placQZeroTrace (mayZeroSectionSpectrum p) (B x) (FundamentalGroup.map B x a))
  let left := sphereBase p q hpq
  have hd := (placCorrectedRankOneUnaryFibre_simplyConnected p q hpq).paths_homotopic d c
  have hReturn : FundamentalGroup.fromPath ⟦placCorrectedRankOneUnarySphereBarReturn p q hpq z d⟧ =
      FundamentalGroup.fromPath ⟦placCorrectedRankOneUnarySphereBarReturn p q hpq z c⟧ :=
    congrArg (fun l : Path.Homotopic.Quotient (left (unaryAdams p q hpq z)) (left z) =>
      FundamentalGroup.fromPath (l.cast (sphereBase_invariant p q hpq z).symm rfl))
      (Quotient.sound (hd.map left))
  have h := placCorrectedRankOneUnaryToSphereBar_forwardClass_eq_return p q hpq z d
  exact (congrArg F (h.trans hReturn)).symm.trans
    (placCorrectedRankOneUnaryLeftForward_literalTrace_at_label p q hpq frame hg)

end StableAdams.PLocalStableAdamsConjecture
