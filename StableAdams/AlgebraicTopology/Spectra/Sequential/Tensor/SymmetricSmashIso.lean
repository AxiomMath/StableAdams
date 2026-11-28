module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.SymmetricInternalHomEquiv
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

def pHomEquiv (K : PtSSet.{0}) (X : Spectrum.{0}) (Z : SymmetricSpectrum) :
    (forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) ≃
      (X ⟶ cotensor (forgetSeq.obj Z) K) :=
  (pVTensorEquiv X K Z).trans ((tensorCotensorAdj K).homEquiv X (forgetSeq.obj Z))

theorem pHomEquiv_left (K : PtSSet.{0}) {X X' : Spectrum.{0}} (e : X' ⟶ X)
    (Z : SymmetricSpectrum) (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) :
    pHomEquiv K X' Z ((forgetSeqLeft.map e ▷ pointFree K) ≫ g) =
      e ≫ pHomEquiv K X Z g := by
  change (tensorCotensorAdj K).homEquiv _ _ (pVTensorEquiv _ _ _ _) = _
  rw [pVTensorEquiv_natX]
  exact (tensorCotensorAdj K).homEquiv_naturality_left _ _

theorem pHomEquiv_right (K : PtSSet.{0}) (X : Spectrum.{0})
    {Z Z' : SymmetricSpectrum} (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z)
    (f : Z ⟶ Z') :
    pHomEquiv K X Z' (g ≫ f) =
      pHomEquiv K X Z g ≫ cotensorMap (forgetSeq.map f) K := by
  change (tensorCotensorAdj K).homEquiv _ _ (pVTensorEquiv _ _ _ _) = _
  rw [pVTensorEquiv_natZ]
  exact (tensorCotensorAdj K).homEquiv_naturality_right _ _

def pointedTensorAdj (K : PtSSet.{0}) :
    forgetSeqLeft ⋙ tensorRight (pointFree K) ⊣ forgetSeq ⋙ cotensorFunctor K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := pHomEquiv K
      homEquiv_naturality_left_symm := fun {X X' Z} e g => by
        apply (pHomEquiv K X Z).injective
        change _ = pHomEquiv K X Z
          ((forgetSeqLeft.map e ▷ pointFree K) ≫ (pHomEquiv K X' Z).symm g)
        exact ((pHomEquiv K X Z).apply_symm_apply (e ≫ g)).trans
          ((pHomEquiv_left K e Z ((pHomEquiv K X' Z).symm g)).trans
            (congrArg (fun z => e ≫ z) ((pHomEquiv K X' Z).apply_symm_apply g))).symm
      homEquiv_naturality_right := fun g f => pHomEquiv_right K _ g f }

def vTensorIso (K : PtSSet.{0}) :
    tensorFunctor K ⋙ forgetSeqLeft ≅ forgetSeqLeft ⋙ tensorRight (pointFree K) :=
  Adjunction.leftAdjointUniq ((tensorCotensorAdj K).comp forgetSeqAdj) (pointedTensorAdj K)

end StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
