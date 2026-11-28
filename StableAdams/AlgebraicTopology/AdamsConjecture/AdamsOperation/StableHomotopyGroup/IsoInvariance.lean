module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.AlgebraicPermutativeCategories.RankLocal

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private theorem group_iso {E F : Spectrum.{1}} (e : Ho.obj E ≅ Ho.obj F) (d : ℤ) :
    IsIso (stableHomotopyGroupHoMap d e.hom) := by
  let iso := ((stableGroupHoFac d).app E).symm ≪≫ (stableGroupHo d).mapIso e ≪≫ (stableGroupHoFac d).app F
  exact iso.isIso_hom

end StableAdams.PLocalStableAdamsConjecture
