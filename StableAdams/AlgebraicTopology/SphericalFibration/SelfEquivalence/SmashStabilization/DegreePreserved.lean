module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreeScalar
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.UnitLoopSmash
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.EvenPicardSpectrum
noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev mark := originalMayPositiveSphereUnitLoop p m
private abbrev step := selfEqTensorOneHom (singularLocalTwoSphere p) (m+1)
private abbrev singStep := TopCat.toSSet.map (TopCat.ofHom (step p m).toContinuousMap)

theorem originalMayPositiveSmashScalar_eq_self (r : PLocal.R p) : originalMayPositiveSmashScalar p m r = r := by
  apply originalMayPositiveSmashScalar_eq_self_of_nonzero p m (mark p 0)
  intro hz
  have hz' := DFunLike.congr_fun hz (Additive.ofMul (hcls (mark p m)))
  change hcls (originalMayPositiveSmashLoop p m (mark p m) (mark p 0)) = 1 at hz'
  exact originalMayPositiveSphereUnitLoop_ne_one p (m+1) ((congrArg hcls (originalMayPositiveSphereUnitLoop_smash p m)).symm.trans hz')

theorem originalMayPositiveUnitStabilization_eq_id : originalMayPositiveUnitStabilization p m = MonoidHom.id _ := by
  ext u : 1
  apply Units.ext
  exact (originalMayPositiveSmashScalar_unit p m u).symm.trans (originalMayPositiveSmashScalar_eq_self p m _)

theorem originalMayPositiveLabelDegree_stabilize (f : SM (singularLocalTwoSphere p) (m+1)) :
    originalMayPositiveLabelDegree p (m+1) (step p m f) = originalMayPositiveLabelDegree p m f := by
  rw [← originalMayPositiveUnitStabilization_degree, originalMayPositiveUnitStabilization_eq_id p m]
  rfl

end StableAdams.SectionedFibrationClassification.CBar
