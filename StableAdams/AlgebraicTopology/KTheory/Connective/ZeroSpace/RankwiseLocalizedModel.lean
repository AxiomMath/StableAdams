module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Collapse
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.StableEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.StableHomotopyGroup
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

/-- The rankwise localized geometric unitary model for the source of Theorem 5.12. -/
abbrev kuRankLocal : Spectrum.{1} :=
  spectrumUL.obj (kuLoc (pUFunctor.{0} p))

/-- The literal source of Theorem 5.12 is the spectrum associated to the rankwise localized
geometric unitary Γ-space, transported to the universe of the selected pullback. -/
def kuRankLocalIso :
    Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ≅ Ho.obj (kuRankLocal p) :=
  (localizedRowRankPullbackIso p analyticBaseVertex).symm ≪≫ localizedRowToKuLift p analyticBaseVertex

/-- The virtual, grouplike unitary model whose derived zero space has one
component of localized stable bundles for every integral rank. -/
abbrev kuRankLocalVirtual : Spectrum.{1} :=
  spectrumUL.obj ((sLocV (pUFunctor.{0} p)).nabla)

abbrev placKuVirtualRank : kuRankLocalVirtual p ⟶ liftedIntegerGamma.nabla :=
  spectrumUL.map (GammaSpace.nablaMap (locRankV sRank (pUFunctor.{0} p))) ≫
    liftedHZGammaIso.hom

private abbrev virtualLeft :=
  spectrumUL.map (GammaSpace.nablaMap (kLocVToK (pUFunctor.{0} p)))

private abbrev virtualRight :=
  spectrumUL.map (GammaSpace.nablaMap (kLocVToS (pUFunctor.{0} p)))

/-- The geometric unitary model and its grouplike virtual version are compared
by the rankwise localized Segal group-completion zigzag. -/
def kuRankLocalToVirtual : Ho.obj (kuRankLocal p) ≅ Ho.obj (kuRankLocalVirtual p) :=
  (Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (virtualLeft p)
    (spectrumUL_stableWeak _ (kuLocVToK_stable_pU p))).symm ≪≫
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (virtualRight p)
    (spectrumUL_stableWeak _ (nabla_kLocVToS_stable p))

def kuRankLocalVirtualIso : Ho.obj (kuLocalRankPullback p : Spectrum.{1}) ≅ Ho.obj (kuRankLocalVirtual p) :=
  kuRankLocalIso p ≪≫ kuRankLocalToVirtual p

end StableAdams.PLocalStableAdamsConjecture
