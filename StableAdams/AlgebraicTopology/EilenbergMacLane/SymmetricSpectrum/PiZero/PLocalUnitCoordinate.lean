module

public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZeroEquiv
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalUnit
import StableAdams.RingTheory.Localization.AtPrime.AddMonoidHomExt
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.EilenbergMacLaneRingSpectrum StableAdams.SmashingLocalization
open StableAdams.EtaleHomotopyType.LocalSphere StableAdams.SegalSphereSpectrum.SphereCells
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.HZ.Classify
variable (p : ℕ) [Fact p.Prime]

def localUnitCoordinate : StableAdams.ArithmeticFractureSquare.PLocal.R p →+ StableAdams.ArithmeticFractureSquare.PLocal.R p :=
 (coefficientPiZeroNormalized _).toAddMonoidHom.comp
  (((piSeq 0).map (localizedCoefficientUnit p)).hom.comp
   (localSpherePiZeroEquiv p).symm.toAddMonoidHom)

theorem localUnitCoordinate_integer (z : ℤ) :
 localUnitCoordinate p (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z) =
 algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z := by
 let x := symSpherePiZeroEquiv.symm z
 have hs : localSpherePiZeroEquiv p
   (((piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum))).hom x) =
   algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z := by
  simpa only [x, AddEquiv.apply_symm_apply] using localSpherePiZeroEquiv_unit p x
 have hi : (localSpherePiZeroEquiv p).symm
   (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z) =
   (((piSeq 0).map (centralUnit p (𝟙_ SymmetricSpectrum))).hom x) := by
  rw [← hs, AddEquiv.symm_apply_apply]
 change coefficientPiZeroNormalized _
  (((piSeq 0).map (localizedCoefficientUnit p)).hom
   ((localSpherePiZeroEquiv p).symm (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) z))) = _
 rw [hi, localizedCoefficientUnit_on_integral]
 simp only [x, AddEquiv.apply_symm_apply]
 exact (map_intCast (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p)) z).symm

theorem localUnitCoordinate_eq_id :
 localUnitCoordinate p = AddMonoidHom.id (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
 localAddHom_ext p _ _ (localUnitCoordinate_integer p)

theorem localizedCoefficientUnit_piZero (x : (piSeq 0).obj (Rp p)) :
 coefficientPiZeroNormalized _
  (((piSeq 0).map (localizedCoefficientUnit p)).hom x) = localSpherePiZeroEquiv p x := by
 have h := congrArg (fun f : StableAdams.ArithmeticFractureSquare.PLocal.R p →+ StableAdams.ArithmeticFractureSquare.PLocal.R p =>
  f (localSpherePiZeroEquiv p x)) (localUnitCoordinate_eq_id p)
 change coefficientPiZeroNormalized _
  (((piSeq 0).map (localizedCoefficientUnit p)).hom
   ((localSpherePiZeroEquiv p).symm (localSpherePiZeroEquiv p x))) =
  localSpherePiZeroEquiv p x at h
 rw [AddEquiv.symm_apply_apply] at h
 exact h

end StableAdams.EilenbergMacLanePiZero
