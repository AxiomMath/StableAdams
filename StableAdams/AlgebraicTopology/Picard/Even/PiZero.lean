module

public import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.PiZeroComponents
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.NonpositiveDegrees
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationPositiveDegrees
import StableAdams.AlgebraicTopology.Picard.Even.EilenbergMacLaneHomotopy
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum

set_option backward.isDefEq.respectTransparency false
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

private abbrev zeroUnit (A : GammaSpace.{1}) :
    A.level 1 ⟶ toSSet.obj ((qFunctor.obj A.nabla).E 0) :=
  toSSet.map A.nablaZeroIso.inv ≫ toSSet.map ((qUnitNat.app A.nabla).f 0)

private theorem zeroUnit_natural {A B : GammaSpace.{1}} (f : A ⟶ B) :
    zeroUnit A ≫ toSSet.map ((qFunctor.map (nablaFunctor.map f)).f 0) =
      toSSet.map (f.hom.app (FinPt.of 1)) ≫ zeroUnit B := by
  have h : A.nablaZeroIso.inv ≫ A.nabla.qUnit 0 ≫ qMap (nablaFunctor.map f) 0 =
      f.hom.app (FinPt.of 1) ≫ B.nablaZeroIso.inv ≫ B.nabla.qUnit 0 := by
    rw [← qUnit_naturality]
    erw [← Category.assoc, ParametrizedSpectrification.nablaZeroIso_inv_naturality, Category.assoc]
  change (toSSet.map A.nablaZeroIso.inv ≫ toSSet.map (A.nabla.qUnit 0)) ≫
      toSSet.map (qMap (nablaFunctor.map f) 0) =
    toSSet.map (f.hom.app (FinPt.of 1)) ≫
      (toSSet.map B.nablaZeroIso.inv ≫ toSSet.map (B.nabla.qUnit 0))
  simp only [Category.assoc, ← Functor.map_comp]
  exact congrArg toSSet.map h

private theorem hmEval_bijective : Function.Bijective (GrouplikeOmegaSpectrum.hmEval RankGroup) :=
  Additive.toMul.bijective.comp (MonoidGamma.evalOne_bijective (Additive RankGroup))

private theorem rankZeroUnit_bijective :
    Function.Bijective (SSet.mapπ₀ (zeroUnit rankGammaTarget)) :=
  (GrouplikeOmegaSpectrum.zeroSpace_qUnit_weak_of_grouplike
    (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup) (GrouplikeOmegaSpectrum.hm_isGrouplike RankGroup)).bijective_mapπ₀

variable (p : ℕ) [Fact p.Prime]

private theorem componentDegree_bijective : Function.Bijective (componentDegree p) :=
  ULift.up_bijective.comp ((StableAdams.PLocalPicardGroup.InvertibleSpectra.picSetDegreeMulEquiv p).bijective.comp
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.picGammaEquiv p).symm.bijective)

theorem rankGamma_components_bijective :
    Function.Bijective (SSet.mapπ₀ (toSSet.map ((rankGamma p).hom.app (FinPt.of 1)))) := by
  have eq : GrouplikeOmegaSpectrum.hmEval RankGroup ∘
      SSet.mapπ₀ (toSSet.map ((parametrizedRank p).hom.app (FinPt.of 1))) = componentDegree p :=
    funext (parametrizedRank_coordinate p)
  have bij := (Function.Bijective.of_comp_iff' hmEval_bijective _).1 (eq.symm ▸ componentDegree_bijective p)
  change Function.Bijective (SSet.mapπ₀ (toSSet.map
    ((PicardSpectrum.parametrizedUnit (presentation p) (monoidalPresentation p)).hom.app (FinPt.of 1) ≫
      (parametrizedRank p).hom.app (FinPt.of 1))))
  rw [Functor.map_comp]
  have comp : ∀ x, SSet.mapπ₀
      (toSSet.map ((PicardSpectrum.parametrizedUnit (presentation p)
       (monoidalPresentation p)).hom.app (FinPt.of 1)) ≫
        toSSet.map ((parametrizedRank p).hom.app (FinPt.of 1))) x = _ := fun x =>
    SSet.mapπ₀_comp_apply _ _ x
  rw [funext comp]
  exact bij.comp (PicardSpectrum.parametrizedUnit_weak (presentation p)
    (monoidalPresentation p) (FinPt.of 1)).bijective_mapπ₀

theorem rankSpectrum_stableHomotopyGroupMap_zero_bijective : Function.Bijective (stableHomotopyGroupMap (rankSpectrum p) 0) := by
  apply (stableHomotopyGroupMap_zero_bijective_iff_components
    (PicardSpectrum.spectrum_omega (presentation p) (monoidalPresentation p))
    (OmegaSpectrumReplacement.omega_spectrum_replacement.1 rankGammaTarget.nabla) _).2
  have eq : SSet.mapπ₀ (toSSet.map ((rankSpectrum p).f 0)) ∘
      SSet.mapπ₀ (zeroUnit (picardGamma p)) = SSet.mapπ₀ (zeroUnit rankGammaTarget) ∘
        SSet.mapπ₀ (toSSet.map ((rankGamma p).hom.app (FinPt.of 1))) := by
    funext x
    simp only [Function.comp_apply, ← SSet.mapπ₀_comp_apply]
    exact congrArg (fun f => SSet.mapπ₀ f x) (zeroUnit_natural (rankGamma p))
  apply (Function.Bijective.of_comp_iff _ ((PicardSpectrum.zeroUnit_weak (presentation p)
    (monoidalPresentation p)).bijective_mapπ₀)).1
  exact eq.symm ▸ rankZeroUnit_bijective.comp (rankGamma_components_bijective p)

private abbrev evenRankFibre := fibRep Positive.stF (spQMap doubleSpectrum)

abbrev evenRankProjection : evenPicard p ⟶ evenRankFibre :=
  Positive.homotopyPullbackSnd (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)

private theorem evenRankProjection_low (degree : ℤ) (low : degree ≤ 0) :
    Function.Bijective (stableHomotopyGroupMap (evenRankProjection p : (evenPicard p : Spectrum.{1}) ⟶ _) degree) :=
  Positive.homotopyPullbackSnd_low _ _
    (fun q hq => Positive.sub_of_isZero (PicardSpectrum.spectrum_connective (presentation p)
      (monoidalPresentation p) q hq))
    (fun q hq => Positive.sub_of_isZero (rankSpectrumTarget_nonzero_zero q hq))
    (rankSpectrum_stableHomotopyGroupMap_zero_bijective p) degree low

theorem evenPicard_connective (degree : ℤ) (negative : degree < 0) :
    Limits.IsZero ((evenPicard p : Spectrum.{1}).stableHomotopyGroup degree) := by
  have := Positive.sub_fibRep (spQMap doubleSpectrum)
    (fun q hq => Positive.sub_of_isZero (rankSpectrumTarget_nonzero_zero q hq)) degree negative.ne
  exact @AddCommGrpCat.isZero_of_subsingleton _
    ((evenRankProjection_low p degree negative.le).1.subsingleton)

/-- Degree zero of the second projection of the native even Picard pullback,
with the fibration replacement of doubling removed. -/
def evenStableRankEquiv :
    (evenPicard p : Spectrum.{1}).stableHomotopyGroup 0 ≃+
      rankSpectrumTarget.stableHomotopyGroup 0 :=
  (AddEquiv.ofBijective (stableHomotopyGroupMap
    (evenRankProjection p : (evenPicard p : Spectrum.{1}) ⟶ _) 0).hom
    (evenRankProjection_low p 0 le_rfl)).trans <|
      (AddEquiv.ofBijective (stableHomotopyGroupMap
        (fibRepI Positive.stF (spQMap doubleSpectrum) : spQ rankSpectrumTarget ⟶ evenRankFibre) 0).hom
        (Positive.bij_of_stable _ (Positive.fibRepI_stable (spQMap doubleSpectrum)) 0)).symm

/-- The stable half-rank of the comparison from an actual strict rank square
is the map of its stated rank leg. -/
theorem evenStableRankEquiv_comparison {E : SpQ.{1}}
    (pic : E ⟶ spQ (PicardSpectrum.spectrum (presentation p) (monoidalPresentation p)))
    (rank : E ⟶ spQ rankSpectrumTarget)
    (square : pic ≫ spQMap (rankSpectrum p) = rank ≫ spQMap doubleSpectrum)
    (x : (E : Spectrum.{1}).stableHomotopyGroup 0) :
    evenStableRankEquiv p (stableHomotopyGroupMap (comparison Positive.stF (spQMap (rankSpectrum p))
      (spQMap doubleSpectrum) pic rank square : (E : Spectrum.{1}) ⟶
        (evenPicard p : Spectrum.{1})) 0 x) = stableHomotopyGroupMap rank 0 x := by
  let i := (fibRepI Positive.stF (spQMap doubleSpectrum) :
    spQ rankSpectrumTarget ⟶ evenRankFibre)
  let lift := comparison Positive.stF (spQMap (rankSpectrum p)) (spQMap doubleSpectrum)
    pic rank square
  let e := AddEquiv.ofBijective (stableHomotopyGroupMap i 0).hom
    (Positive.bij_of_stable _ (Positive.fibRepI_stable (spQMap doubleSpectrum)) 0)
  have hs : lift ≫ evenRankProjection p = rank ≫ i :=
    comparison_snd Positive.stF _ _ pic rank square
  change e.symm (stableHomotopyGroupMap (evenRankProjection p) 0 (stableHomotopyGroupMap lift 0 x)) = stableHomotopyGroupMap rank 0 x
  apply e.injective
  rw [AddEquiv.apply_symm_apply]
  exact (congrFun (Positive.comp_fun_eq lift (evenRankProjection p) (rank ≫ i) hs 0) x).trans
    (congrFun (Positive.comp_fun_eq rank i (rank ≫ i) rfl 0) x).symm

/-- The integral coordinate on the stable degree zero of the rank spectrum. -/
def rankSpectrumIntegerEquiv : rankSpectrumTarget.stableHomotopyGroup 0 ≃ ℤ :=
  (stableZeroComponents rankSpectrumTarget (OmegaSpectrumReplacement.omega_spectrum_replacement.1 _)).symm.trans <|
    (Equiv.ofBijective _ rankZeroUnit_bijective).symm.trans <|
    (Equiv.ofBijective _ hmEval_bijective).trans
      ⟨fun rank => Multiplicative.toAdd rank.down,
        fun rank => ULift.up (Multiplicative.ofAdd rank), fun _ => rfl, fun _ => rfl⟩

/-- The native even Picard spectrum has integral rank, read through its actual
second projection. -/
def evenStableIntegerRank : (evenPicard p : Spectrum.{1}).stableHomotopyGroup 0 ≃ ℤ :=
  (evenStableRankEquiv p).toEquiv.trans rankSpectrumIntegerEquiv

end StableAdams.EvenPicardSpectrum
