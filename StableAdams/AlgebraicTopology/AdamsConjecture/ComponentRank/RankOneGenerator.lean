module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents
import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparisonIsIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EvenPicardSpectrum StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

/-- The literal component corresponding to a single complex suspension coordinate. -/
def placMayRankOneComponent : ((mayZeroSectionGamma (singularLocalTwoSphere p)).level 1).π₀ :=
  (Equiv.ofBijective _ (mayZeroSectionGammaComponentRank_bijective (singularLocalTwoSphere p))).symm 1

private def gen := placSegalComponent _ (placMayRankOneComponent p)

private theorem image_rank_one :
    evenStableIntegerRank_addEquiv p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) (gen p)) = 1 := by
  rw [evenStableIntegerRank_addEquiv_apply]
  change evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p)
    (placSegalComponent _ (placMayRankOneComponent p))) = 1
  rw [placMayRoof_rank_on_component]
  have one := (Equiv.ofBijective _ (mayZeroSectionGammaComponentRank_bijective
    (singularLocalTwoSphere p))).apply_symm_apply 1
  exact congrArg (fun n : ℕ => (n : ℤ)) one

theorem placMayRoof_component_zsmul (x : (evenPicard p : Spectrum.{1}).stableHomotopyGroup 0) :
    evenStableIntegerRank p x • stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p)
      (placSegalComponent _ (placMayRankOneComponent p)) = x := by
  apply (evenStableIntegerRank_addEquiv p).injective
  rw [map_zsmul]
  erw [image_rank_one p]
  exact mul_one _

theorem placLiteralMay_component_zsmul (x : (mayZeroSectionSpectrum p).stableHomotopyGroup 0) :
    evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) x) •
      placSegalComponent _ (placMayRankOneComponent p) = x := by
  let := placMayRoof_isIso p
  let iso := ((stableGroupHoFac 0).app (mayZeroSectionSpectrum p)).symm ≪≫
    (stableGroupHo 0).mapIso (asIso (mayToEvenPicardHo p)) ≪≫ (stableGroupHoFac 0).app (evenPicardSpectrum p)
  have hi : IsIso (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p)) := iso.isIso_hom
  apply ((ConcreteCategory.isIso_iff_bijective _).1 hi).injective
  rw [map_zsmul]
  exact placMayRoof_component_zsmul p _

end StableAdams.PLocalStableAdamsConjecture
