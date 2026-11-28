module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

private abbrev evenQUnit :=
  PtSSet.toSSet.map ((Spectrum.qUnitNat.app (evenPicardSpectrum p)).f 0)

private theorem evenQUnit_weak : SSetW.IsWeakEquivalence (evenQUnit p) :=
  TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_of_isOmegaSpectrum (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p).1 0

/-- The derived zero space of the codomain of the named stable maps is the
actual even Picard space. The comparison is from the specified zero-level
unit of the already Omega fibrant even Picard model. -/
def evenPicardZeroSpaceIso :
    derivedZeroSpace.obj (Ho.obj (evenPicardSpectrum p)) ≅
      SSetW.weakEquivalences.{1}.Q.obj (StableAdams.EvenPicardSpectrum.evenPicardSpace p) :=
  derivedZeroSpaceFacIso.app (evenPicardSpectrum p) ≪≫
    (Localization.isoOfHom SSetW.weakEquivalences.{1}.Q SSetW.weakEquivalences
      (evenQUnit p) (evenQUnit_weak p)).symm

/-- The identification agrees with the canonical unit of the replacement. -/
theorem evenPicardZeroSpaceIso_qUnit :
    (evenPicardZeroSpaceIso p).hom ≫ SSetW.weakEquivalences.{1}.Q.map (evenQUnit p) =
      derivedZeroSpaceFacIso.hom.app (evenPicardSpectrum p) := by
  unfold evenPicardZeroSpaceIso
  let i := Localization.isoOfHom SSetW.weakEquivalences.{1}.Q SSetW.weakEquivalences
    (evenQUnit p) (evenQUnit_weak p)
  change ((derivedZeroSpaceFacIso.app (evenPicardSpectrum p)).hom ≫ i.inv) ≫ i.hom =
    (derivedZeroSpaceFacIso.app (evenPicardSpectrum p)).hom
  let f := (derivedZeroSpaceFacIso.app (evenPicardSpectrum p)).hom
  exact (Category.assoc f i.inv i.hom).trans
    ((congrArg (f ≫ ·) i.inv_hom_id).trans (Category.comp_id f))

end StableAdams.PLocalStableAdamsConjecture
