module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare.Telescope StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.EvenPicardSpectrum

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev deg := originalMayPositiveLabelDegree p m
private abbrev step := selfEqTensorOneHom (X p) (m+1)
private abbrev U := (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ

private def unitStep (u : U p) : U p :=
  originalMayPositiveLabelComponentsEquiv p (m+1)
    (Quotient.map (step p m) (fun _ _ (h : Joined _ _) => h.map (step p m).continuous)
      ((originalMayPositiveLabelComponentsEquiv p m).symm u))

private theorem unitStep_degree (f : SM (X p) (m+1)) :
    unitStep p m (deg p m f) = deg p (m+1) (step p m f) := by
  unfold unitStep
  rw [show deg p m f = originalMayPositiveLabelComponentsEquiv p m (ZerothHomotopy.mk f) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- Tensoring a positive-rank self-equivalence with the identity, in unit degree coordinates. -/
def originalMayPositiveUnitStabilization : U p →* U p where
  toFun := unitStep p m
  map_one' := by simpa using unitStep_degree p m 1
  map_mul' u v := by
    obtain ⟨f, rfl⟩ := originalMayPositiveLabelDegree_surjective p m u
    obtain ⟨g, rfl⟩ := originalMayPositiveLabelDegree_surjective p m v
    rw [← map_mul, unitStep_degree, unitStep_degree, unitStep_degree, map_mul, map_mul]

theorem originalMayPositiveUnitStabilization_degree (f : SM (X p) (m+1)) :
    originalMayPositiveUnitStabilization p m (originalMayPositiveLabelDegree p m f) =
      originalMayPositiveLabelDegree p (m+1) (selfEqTensorOneHom (X p) (m+1) f) :=
  unitStep_degree p m f

end StableAdams.SectionedFibrationClassification.CBar
