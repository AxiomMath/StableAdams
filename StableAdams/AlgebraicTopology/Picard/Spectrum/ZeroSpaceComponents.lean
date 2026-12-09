module

public import StableAdams.AlgebraicTopology.Picard.Spectrum.SpectrumDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.BarEdge
public import StableAdams.AlgebraicTopology.Picard.Spectrum.Connectivity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

namespace StableAdams.PicardGammaSpace.PicardSpectrumRankOne

noncomputable section
universe u
attribute [-instance] CategoryTheory.catToReflQuiver

def spectrumIso (A : GammaSpace.{u}) :
    (PicardSpectralDiagram.diagram A).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ≅
      Spectrum.qFunctor.obj (nablaFunctor.obj A) :=
  Spectrum.qFunctor.mapIso (nablaFunctor.mapIso (ComponentMonoidGroupCompletion.oneIso A))

def zeroIso (A : GammaSpace.{u}) :
    (ParametrizedSpectrification.GAs A).level 1 ≅
      PtSSet.toSSet.obj ((Spectrum.qFunctor.obj (nablaFunctor.obj A)).E 0) :=
  PtSSet.toSSet.mapIso ((Spectrum.level 0).mapIso (spectrumIso A))

theorem sR_oneIso (A : GammaSpace.{u}) :
    ParametrizedSpectrification.sR A (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ≫
      (ComponentMonoidGroupCompletion.oneIso A).hom.hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) = 𝟙 _ := by
  change A.obj.map _ ≫ A.obj.map _ = _
  erw [← Functor.map_comp]
  have h : FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1 ≫
      (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.oneSmash (FinPt.of 1)).hom = 𝟙 _ :=
    FinPt.hom_ext fun j => by fin_cases j <;> decide
  erw [h]
  exact A.obj.map_id _

theorem unitG_zeroIso (A : GammaSpace.{u}) :
    PtSSet.toSSet.map ((ParametrizedSpectrification.unitG A).hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) ≫
      (zeroIso A).hom =
    PtSSet.toSSet.map A.nablaZeroIso.inv ≫
      PtSSet.toSSet.map ((Spectrum.qUnitNat.app (nablaFunctor.obj A)).f 0) := by
  let f := nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso A).hom
  have hq := Spectrum.qUnit_naturality f 0
  have hn := ParametrizedSpectrification.nablaZeroIso_inv_naturality (ComponentMonoidGroupCompletion.oneIso A).hom
  have hp : ParametrizedSpectrification.unitGApp A (FinPt.of 1) ≫ Spectrum.qMap f 0 =
      A.nablaZeroIso.inv ≫ (nablaFunctor.obj A).qUnit 0 := by
    unfold ParametrizedSpectrification.unitGApp ParametrizedSpectrification.qU
    calc
      _ = ParametrizedSpectrification.sR A (FinPt.of 1) ≫
          (ParametrizedSpectrification.shift A (FinPt.of 1)).nablaZeroIso.inv ≫
          ((nablaFunctor.obj (ParametrizedSpectrification.shift A (FinPt.of 1))).qUnit 0 ≫
            Spectrum.qMap f 0) := by erw [Category.assoc, Category.assoc]
      _ = ParametrizedSpectrification.sR A (FinPt.of 1) ≫
          (ParametrizedSpectrification.shift A (FinPt.of 1)).nablaZeroIso.inv ≫
          (f.f 0 ≫ (nablaFunctor.obj A).qUnit 0) :=
        congrArg (fun t => ParametrizedSpectrification.sR A (FinPt.of 1) ≫
          (ParametrizedSpectrification.shift A (FinPt.of 1)).nablaZeroIso.inv ≫ t) hq.symm
      _ = (ParametrizedSpectrification.sR A (FinPt.of 1) ≫
          ((ComponentMonoidGroupCompletion.oneIso A).hom.hom.app (FinPt.of 1))) ≫
          A.nablaZeroIso.inv ≫ (nablaFunctor.obj A).qUnit 0 := by
        erw [← Category.assoc _ (f.f 0), hn]
        erw [Category.assoc, Category.assoc]
        rfl
      _ = A.nablaZeroIso.inv ≫ (nablaFunctor.obj A).qUnit 0 := by
        rw [sR_oneIso, Category.id_comp]
  exact (PtSSet.toSSet.map_comp _ _).symm.trans
    ((congrArg PtSSet.toSSet.map hp).trans (PtSSet.toSSet.map_comp _ _))

def components (A : GammaSpace.{u}) :
    ((ParametrizedSpectrification.GAs A).level 1).π₀ ≃
      (PtSSet.toSSet.obj ((Spectrum.qFunctor.obj (nablaFunctor.obj A)).E 0)).π₀ :=
  (SSet.π₀Functor.mapIso (zeroIso A)).toEquiv

def spectralZero (A : GammaSpace.{u}) (hA : A.IsSpecial) :=
  components A (1 : (lev (SpectrificationSegalCondition.gasSp A hA) 1).π₀)

theorem spectralZero_basepoint (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    spectralZero A hA =
      π₀.mk (OmegaSpectrumReplacement.pt0 ((Spectrum.qFunctor.obj (nablaFunctor.obj A)).E 0)) := by
  change mapπ₀ (zeroIso A).hom (π₀.mk (OmegaSpectrumReplacement.pt0 _)) = _
  rw [mapπ₀_mk]
  exact congrArg π₀.mk (OmegaSpectrumReplacement.pt0_naturality ((Spectrum.level 0).map (spectrumIso A).hom))

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

def actualComponents :
    (CommaRect.Eb (PicardSpectrum.coreProjection p hm) (CoCart.pt 1) : SSet.{u}).π₀ ≃
      (PtSSet.toSSet.obj ((PicardSpectrum.spectrum p hm).E 0)).π₀ := by
  letI := InvertibleComponents.componentMonoid (PicardSpectrum.coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
  exact (PicardSpectrum.parametrizedComponents p hm).toEquiv.trans
    (components (PicardSpectrum.gamma p hm))

theorem actualComponents_apply
    (a : (CommaRect.Eb (PicardSpectrum.coreProjection p hm) (CoCart.pt 1) : SSet.{u}).π₀) :
    actualComponents p hm a =
      mapπ₀ (CommaRect.incl (PicardSpectrum.coreProjection p hm) (CoCart.pt 1) ≫
        (GammaNormalize.quotientMap
          (PicardGamma.diagram (PicardSpectrum.coreProjection p hm))).app (FinPt.of 1) ≫
        PicardSpectrum.zeroUnit p hm) a := by
  change mapπ₀ (zeroIso (PicardSpectrum.gamma p hm)).hom
    (PicardSpectrum.parametrizedComponents p hm a) = _
  rw [PicardSpectrum.parametrizedComponents_apply, ← mapπ₀_comp_apply]
  congr 1
  erw [Category.assoc, Category.assoc, unitG_zeroIso]
  rfl

theorem unit_components
    (x : InvertibleComponents.vertex (PicardSpectrum.coreProjection p hm) 1)
    (h : InvertibleComponents.Unit (PicardSpectrum.coreProjection p hm) x) :
    actualComponents p hm (π₀.mk x) =
      spectralZero (PicardSpectrum.gamma p hm) (PicardSpectrum.special p hm) := by
  change components _ (PicardSpectrum.parametrizedComponents p hm (π₀.mk x)) = _
  rw [PicardSpectrum.unit_components p hm x h]
  rfl

end
end StableAdams.PicardGammaSpace.PicardSpectrumRankOne
