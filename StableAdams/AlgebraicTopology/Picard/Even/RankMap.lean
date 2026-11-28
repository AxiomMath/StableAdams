module

public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.Classification
public import StableAdams.AlgebraicTopology.Picard.PLocal.PiZero
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.Extension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace SSet
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum

abbrev RankGroup := ULift.{1} (Multiplicative ℤ)

def upDegree : Multiplicative ℤ →* RankGroup where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl

variable (p : ℕ) [Fact p.Prime]

abbrev presentation := StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p
abbrev monoidalPresentation := StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p
abbrev picardGamma := PicardSpectrum.gamma (presentation p) (monoidalPresentation p)
abbrev picardSpecial := PicardSpectrum.special (presentation p) (monoidalPresentation p)
abbrev parametrizedPicard := SpectrificationSegalCondition.gasSp (picardGamma p) (picardSpecial p)
abbrev rankGammaTarget : GammaSpace.{1} := GrouplikeOmegaSpectrum.HM RankGroup

def componentDegree : (lev (parametrizedPicard p) 1).π₀ →* RankGroup :=
  upDegree.comp ((StableAdams.PLocalPicardGroup.InvertibleSpectra.picSetDegreeMulEquiv p).toMonoidHom.comp
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.picGammaEquiv p).symm.toMonoidHom)

theorem componentDegree_class (x : StableAdams.AlgebraicPermutativeCategories.PicardCore.PicSet p) :
    componentDegree p (StableAdams.AlgebraicPermutativeCategories.PicardCore.picGammaEquiv p x) =
      ULift.up (Multiplicative.ofAdd (StableAdams.PLocalPicardGroup.InvertibleSpectra.picSetDegree p x)) := by
  change ULift.up (StableAdams.PLocalPicardGroup.InvertibleSpectra.picSetDegreeMulEquiv p
    ((StableAdams.AlgebraicPermutativeCategories.PicardCore.picGammaEquiv p).symm
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.picGammaEquiv p x))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

def parametrizedRank : (parametrizedPicard p).obj ⟶ rankGammaTarget :=
  GrouplikeOmegaSpectrum.toHM (parametrizedPicard p) (componentDegree p)

theorem parametrizedRank_coordinate (a : (lev (parametrizedPicard p) 1).π₀) :
    GrouplikeOmegaSpectrum.hmEval RankGroup
      (mapπ₀ (PtSSet.toSSet.map ((parametrizedRank p).hom.app (FinPt.of 1))) a) =
        componentDegree p a :=
  GrouplikeOmegaSpectrum.hmEval_toHM (parametrizedPicard p) (componentDegree p) a

def rankGamma : picardGamma p ⟶ rankGammaTarget :=
  PicardSpectrum.parametrizedUnit (presentation p) (monoidalPresentation p) ≫ parametrizedRank p

abbrev rankSpectrumTarget : Spectrum.{1} :=
  Spectrum.qFunctor.obj (nablaFunctor.obj rankGammaTarget)

def rankSpectrum :
    PicardSpectrum.spectrum (presentation p) (monoidalPresentation p) ⟶ rankSpectrumTarget :=
  Spectrum.qFunctor.map (nablaFunctor.map (rankGamma p))

end StableAdams.EvenPicardSpectrum
