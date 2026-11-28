module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.BasedEndomorphism
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.UnitDegreeHom
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.BasedEndomorphism
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ConnectiveComplexKTheory.ContData StableAdams.EvenPicardSpectrum
noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev E := originalMayPositivePtEndDegreeEquiv p m

def originalMayPositiveSmashScalar (x : PLocal.R p) : PLocal.R p :=
  E p (m+1) (originalMayPositiveSmashEnd p m ((E p m).symm x))

theorem originalMayPositiveSmashScalar_unit (u : (PLocal.R p)ˣ) :
    originalMayPositiveSmashScalar p m u = (originalMayPositiveUnitStabilization p m u).val := by
  obtain ⟨f, rfl⟩ := originalMayPositiveLabelDegree_surjective p m u
  rw [originalMayPositiveUnitStabilization_degree, originalMayPositiveLabelDegree_coe,
    originalMayPositiveLabelDegree_coe]
  unfold originalMayPositiveSmashScalar
  rw [(E p m).symm_apply_apply]
  rfl

end StableAdams.SectionedFibrationClassification.CBar
