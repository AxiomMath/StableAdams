module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankPullback
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.RankwiseLocalizedModel
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.RankwiseLocalizedModel
import Mathlib.CategoryTheory.EffectiveEpi.Comp

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private kToB kToVirtual L from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
open private kuLiftToBLoc kuLiftToBLocIso from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankPullback
open private virtualLeft virtualRight from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.RankwiseLocalizedModel

variable (p : ℕ) [Fact p.Prime]
private abbrev nK := nablaULIso (kLocV (L p))
private abbrev nS := nablaULIso (sLocV (L p))
private abbrev b := GammaSpace.nablaMap (ghUL (kToB p)).f
private abbrev s := GammaSpace.nablaMap (kToVirtual p)

private theorem bSquare : (nK p).hom ≫ b p = virtualLeft p ≫ kuLiftToBLoc p := by
  change (nK p).hom ≫ GammaSpace.nablaMap (gammaULMap (kLocVToK (L p) ≫ klToBl (L p))) = _
  rw [← nablaULIso_natural]
  change spectrumUL.map (nablaFunctor.map (_ ≫ _)) ≫ _ =
    spectrumUL.map (nablaFunctor.map _) ≫ spectrumUL.map (nablaFunctor.map _) ≫ _
  rw [nablaFunctor.map_comp,spectrumUL.map_comp,Category.assoc]

theorem placGeometricGrade_virtualSquare :
    Ho.map (b p) ≫ (derivedRowZeroToBLoc p analyticBaseVertex).inv ≫
      (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫ (kuRankLocalVirtualIso p).hom ≫ Ho.map (nS p).hom =
      Ho.map (s p) := by
  apply (cancel_epi (Ho.map (nK p).hom)).1
  rw [← Ho.map_comp_assoc,bSquare,Ho.map_comp,Category.assoc]
  let left := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (virtualLeft p)
    (spectrumUL_stableWeak _ (kuLocVToK_stable_pU p))
  let right := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (virtualRight p)
    (spectrumUL_stableWeak _ (nabla_kLocVToS_stable p))
  change left.hom ≫ (kuLiftToBLocIso p).hom ≫ (derivedRowZeroToBLoc p analyticBaseVertex).inv ≫
    (localizedRowRankPullbackIso p analyticBaseVertex).hom ≫
    (((localizedRowRankPullbackIso p analyticBaseVertex).inv ≫ (derivedRowZeroToBLoc p analyticBaseVertex).hom ≫
      (kuLiftToBLocIso p).inv) ≫ left.inv ≫ right.hom) ≫ Ho.map (nS p).hom = _
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]
  change Ho.map (virtualRight p) ≫ Ho.map (nS p).hom = _
  rw [← Ho.map_comp,← Ho.map_comp]
  exact congrArg Ho.map (nablaULIso_natural (kLocVToS (L p)))

end StableAdams.PLocalStableAdamsConjecture
