module

public import StableAdams.AlgebraicTopology.Picard.Spectrum.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.Components
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Shift
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.Level
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

namespace StableAdams.PicardGammaSpace.PicardSpectrum

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

theorem nabla_connective (q : ℤ) (hq : q < 0) :
    IsZero ((nablaFunctor.obj (gamma p hm)).stableHomotopyGroup q) :=
  StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla_universe
    (gamma p hm) q hq

theorem spectrum_connective (q : ℤ) (hq : q < 0) :
    IsZero ((spectrum p hm).stableHomotopyGroup q) := by
  let := OmegaSpectrumReplacement.omega_spectrum_replacement.2.2 (nablaFunctor.obj (gamma p hm)) q
  exact (nabla_connective p hm q hq).of_iso
    (asIso (Spectrum.stableHomotopyGroupMap (Spectrum.qUnitNat.app (nablaFunctor.obj (gamma p hm))) q)).symm

def parametrizedComponents :
    letI := InvertibleComponents.componentMonoid (coreProjection p hm)
      (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
    (CommaRect.Eb (coreProjection p hm) (CoCart.pt 1) : SSet.{u}).π₀ ≃*
      (lev (SpectrificationSegalCondition.gasSp (gamma p hm) (special p hm)) 1).π₀ := by
  letI := InvertibleComponents.componentMonoid (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
  letI := GammaSpace.piZeroCommMonoid (gamma p hm) (special p hm)
  exact (PicardGammaComponents.componentMulEquiv (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2).trans
      ((componentConvention (gamma p hm) (special p hm)).trans
        (MulEquiv.ofBijective (SpectrificationSegalCondition.unitPi0Hom (gamma p hm) (special p hm))
          (GrouplikeOmegaSpectrum.unitPi0Hom_bijective_of_grouplike
            (gamma p hm) (special p hm) (grouplike p hm))))

theorem parametrizedComponents_apply
    (a : (CommaRect.Eb (coreProjection p hm) (CoCart.pt 1) : SSet.{u}).π₀) :
    parametrizedComponents p hm a =
      mapπ₀ (CommaRect.incl (coreProjection p hm) (CoCart.pt 1) ≫
        (GammaNormalize.quotientMap (PicardGamma.diagram (coreProjection p hm))).app
          (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ≫
        PtSSet.toSSet.map ((parametrizedUnit p hm).hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))) a := by
  change mapπ₀ (PtSSet.toSSet.map ((parametrizedUnit p hm).hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)))
    (mapπ₀ ((GammaNormalize.quotientMap (PicardGamma.diagram (coreProjection p hm))).app
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))
      (mapπ₀ (CommaRect.incl (coreProjection p hm) (CoCart.pt 1)) a)) = _
  simp only [mapπ₀_comp_apply]
  exact (mapπ₀_comp_apply
    ((GammaNormalize.quotientMap (PicardGamma.diagram (coreProjection p hm))).app
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))
    (PtSSet.toSSet.map ((parametrizedUnit p hm).hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)))
    (mapπ₀ (CommaRect.incl (coreProjection p hm) (CoCart.pt 1)) a)).symm

theorem unit_components (x : InvertibleComponents.vertex (coreProjection p hm) 1)
    (h : InvertibleComponents.Unit (coreProjection p hm) x) :
    parametrizedComponents p hm (π₀.mk x) = 1 := by
  let := InvertibleComponents.componentMonoid (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
  rw [InvertibleComponents.unit_component (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2 x h]
  exact (parametrizedComponents p hm).map_one

end
end StableAdams.PicardGammaSpace.PicardSpectrum
