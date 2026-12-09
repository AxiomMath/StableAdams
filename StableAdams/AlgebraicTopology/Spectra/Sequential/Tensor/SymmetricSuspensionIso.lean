module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.SymmetricSmashIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.VEnr
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SequentialMappingCone.SequentialCone

theorem vTensorIso_homEquiv (K : PtSSet.{0}) (X : Spectrum.{0})
    (Z : SymmetricSpectrum) (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) :
    forgetSeqAdj.homEquiv (tensor X K) Z ((vTensorIso K).hom.app X ≫ g) =
      pVTensorEquiv X K Z g := by
  have h : ((tensorCotensorAdj K).comp forgetSeqAdj).homEquiv X Z
      ((vTensorIso K).hom.app X ≫ g) = (pointedTensorAdj K).homEquiv X Z g := by
    rw [Adjunction.homEquiv_naturality_right]
    exact congrArg (fun z => z ≫ (forgetSeq ⋙ cotensorFunctor K).map g)
      (Adjunction.homEquiv_leftAdjointUniq_hom_app
        ((tensorCotensorAdj K).comp forgetSeqAdj) (pointedTensorAdj K) X)
  rw [Adjunction.comp_homEquiv] at h
  simp only [pointedTensorAdj, Adjunction.mkOfHomEquiv_homEquiv,
    pHomEquiv, Equiv.trans_apply] at h
  exact ((tensorCotensorAdj K).homEquiv X (forgetSeq.obj Z)).injective h

def circlePointIso : pointP ptCircle ≅ PointedSSet.circle :=
  PointedSSet.fromSimplicialPointed.mapIso ptCircleIso ≪≫
    (PointedSSet.unitIso.app PointedSSet.circle).symm

def circleFreeIso : pointFree ptCircle ≅ (freeSpectrum 0).obj PointedSSet.circle :=
  (freeSpectrum 0).mapIso circlePointIso

abbrev symmetricSuspension : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  tensorRight ((freeSpectrum 0).obj PointedSSet.circle)

def vSuspensionIso :
    suspensionFunctor.{0} ⋙ forgetSeqLeft ≅ forgetSeqLeft ⋙ symmetricSuspension :=
  vTensorIso ptCircle ≪≫
    Functor.isoWhiskerLeft forgetSeqLeft ((tensoringRight SymmetricSpectrum).mapIso circleFreeIso)

end StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
