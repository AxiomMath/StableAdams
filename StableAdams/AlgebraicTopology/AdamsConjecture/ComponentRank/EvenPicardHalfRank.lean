module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.EvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.RankOneGenerator

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalIntegerRank
open StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open private onIso from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- Group completion extends the rank comparison on unary components to all virtual May classes. -/
theorem placMayRoof_virtualRank (x : (mayZeroSectionSpectrum p).stableHomotopyGroup 0) :
    evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) x) =
      mayZeroSectionSpectrumIntegralRankEquiv (singularLocalTwoSphere p) x := by
  let X := singularLocalTwoSphere p
  let G := (BGXX X).X.zeroGraded
  let a := placMayRankOneComponent p
  let rank := mayZeroSectionSpectrumIntegralRankEquiv X
  have one : rank (placSegalComponent _ a) = 1 := by
    rw [placSegalComponent_eq_stableHom _ (mayZeroSectionGamma_isSpecial X)]
    have z := gradingRank_component G (mayZeroSectionGamma_isSpecial X) a
    have ha : mayZeroSectionGammaComponentRank X a = 1 :=
      (Equiv.ofBijective _ (mayZeroSectionGammaComponentRank_bijective X)).apply_symm_apply 1
    exact z.trans (congrArg (fun n : ℕ => (n : ℤ))
      ((congrFun (mayZeroSectionGammaComponentRank_eq_componentRank X) a).symm.trans ha))
  change rank (placSegalComponent (mayZeroSectionGamma (singularLocalTwoSphere p)) (placMayRankOneComponent p)) = 1 at one
  have h := congrArg rank (placLiteralMay_component_zsmul p x)
  simpa only [map_zsmul, one, zsmul_eq_mul, Int.cast_id, mul_one] using h

/-- The rank transported from the original May classifier equals the intrinsic Picard half-rank. -/
theorem placIntegralRankViaMayEquiv_eq_intrinsic :
    placIntegralRankViaMayEquiv p = evenStableIntegerRank_addEquiv p := by
  let := placMayRoof_isIso p
  let e := onIso (asIso (mayToEvenPicardHo p))
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change mayZeroSectionSpectrumIntegralRankEquiv _ (e.symm (e x)) = evenStableIntegerRank p _
  rw [AddEquiv.symm_apply_apply]
  exact (placMayRoof_virtualRank p x).symm

end StableAdams.PLocalStableAdamsConjecture
