module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
import StableAdams.AlgebraicTopology.Picard.Even.PiZero
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationPositiveDegrees
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.Level
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.FirstDelooping
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Components
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.ProjectionZeroLevel
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable (p : ℕ) [Fact p.Prime]

private theorem strictEvenRank_nabla_omega : (strictEvenRankGamma p).nabla.IsOmegaSpectrum :=
  GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike
    (strictEvenRankGamma_isSpecial p) (strictEvenRankGamma_grouplike p)

theorem strictEvenRankPicard_stable_positive (degree : ℤ) (positive : 1 ≤ degree) :
    Function.Bijective (stableHomotopyGroupMap (GammaSpace.nablaMap (strictEvenRankPicard p)) degree) := by
  let map := GammaSpace.nablaMap (strictEvenRankPicard p)
  have hE := strictEvenRank_nabla_omega p
  have hF := StableAdams.PicardGammaSpace.PicardSpectrum.nabla_omega (presentation p) (monoidalPresentation p)
  let n := degree.toNat - 1
  have index : (↑(n + 1) : ℤ) = degree := by dsimp [n]; omega
  rw [← index]
  apply (stableHomotopyGroupMap_bijective_iff_firstDelooping map (fun k _ => hE k) (fun k _ => hF k) (n + 1)).2
  apply (Function.Bijective.of_comp_iff _ (RelativeCategoryHammocks.bijective_suspMap hE 0 n)).1
  rw [← RelativeCategoryHammocks.suspMap_naturality map 0 (n + 1)]
  exact (RelativeCategoryHammocks.bijective_suspMap hF 0 n).comp (strictEvenRankPicard_zeroLevel_homotopy_bijective p n)

private theorem strictEvenRankHalfRank_stable_zero :
    Function.Bijective (stableHomotopyGroupMap (GammaSpace.nablaMap (strictEvenRankHalfRank p)) 0) := by
  let A := strictEvenRankGamma p
  let B := rankGammaTarget
  let φ := strictEvenRankHalfRank p
  have hB := GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike
    (GrouplikeOmegaSpectrum.hm_isSpecial RankGroup) (GrouplikeOmegaSpectrum.hm_isGrouplike RankGroup)
  apply (stableHomotopyGroupMap_zero_bijective_iff_components (strictEvenRank_nabla_omega p) hB _).2
  let eval := evalU (FinPt.of 1)
  let a := PtSSet.toSSet.mapIso A.nablaZeroIso
  let b := PtSSet.toSSet.mapIso B.nablaZeroIso
  let f := PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f 0)
  have square : a.inv ≫ f = eval.map φ ≫ b.inv := by
    simp only [a, b, f]
    exact congrArg PtSSet.toSSet.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality φ)
  have components : SSet.mapπ₀ f ∘ SSet.mapπ₀ a.inv =
      SSet.mapπ₀ b.inv ∘ SSet.mapπ₀ (eval.map φ) := by
    funext x
    exact (SSet.mapπ₀_comp_apply a.inv f x).symm.trans
      ((congrArg (fun m => SSet.mapπ₀ m x) square).trans
        (SSet.mapπ₀_comp_apply (eval.map φ) b.inv x))
  have aBij := (SSetW.isWeakEquivalence_of_isIso a.inv).bijective_mapπ₀
  have bBij := (SSetW.isWeakEquivalence_of_isIso b.inv).bijective_mapπ₀
  exact (Function.Bijective.of_comp_iff _ aBij).1
    ((congrArg Function.Bijective components).mpr
      (bBij.comp (strictEvenRankHalfRank_components_bijective p)))

private theorem strictEvenRankComparison_zero :
    Function.Bijective (stableHomotopyGroupMap (strictEvenRankComparison p) 0) := by
  let A := strictEvenRankGamma p
  let u := qUnitNat.app A.nabla
  let φ := GammaSpace.nablaMap (strictEvenRankHalfRank p)
  let v := qUnitNat.app rankGammaTarget.nabla
  let lift : qFunctor.obj A.nabla ⟶ (evenPicard p : Spectrum.{1}) :=
    evenPicardLift p (strictEvenRankPicard p) (strictEvenRankHalfRank p) pullback.condition
  have hv := (ConcreteCategory.isIso_iff_bijective _).1
    (OmegaSpectrumReplacement.omega_spectrum_replacement.2.2 rankGammaTarget.nabla 0)
  have half : ⇑(evenStableRankEquiv p) ∘ ⇑(stableHomotopyGroupMap (strictEvenRankComparison p) 0) =
      ⇑(stableHomotopyGroupMap v 0) ∘ ⇑(stableHomotopyGroupMap φ 0) := by
    funext x
    change evenStableRankEquiv p (stableHomotopyGroupMap (strictEvenRankComparison p) 0 x) = _
    rw [← congrFun (Positive.comp_fun_eq u lift (strictEvenRankComparison p) rfl 0) x]
    refine (evenStableRankEquiv_comparison p
      (picardSquareMap p A (strictEvenRankPicard p))
      (rankSquareMap A (strictEvenRankHalfRank p))
      (evenRankSquare_spectrum p _ _ pullback.condition) (stableHomotopyGroupMap u 0 x)).trans ?_
    exact (congrFun (Positive.comp_fun_eq u (qFunctor.map φ) (φ ≫ v)
      (qUnitNat.naturality φ).symm 0) x).trans
      (congrFun (Positive.comp_fun_eq φ v (φ ≫ v) rfl 0) x).symm
  exact (Function.Bijective.of_comp_iff' (evenStableRankEquiv p).bijective _).1
    ((congrArg Function.Bijective half).mpr (hv.comp (strictEvenRankHalfRank_stable_zero p)))

/-- The strict, special and grouplike Γ-model gives the actual retained
even Picard spectrum, with the comparison from its two rank projections. -/
theorem strictEvenRankComparison_stable :
    IsStableWeakEquivalence (strictEvenRankComparison p) := by
  apply (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).2
  intro degree
  rcases lt_trichotomy degree 0 with negative | zero | positive
  · have := Positive.sub_of_isZero
      (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla_universe
        (strictEvenRankGamma p) degree negative)
    have := Positive.sub_of_isZero (evenPicard_connective p degree negative)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
  · subst degree
    exact strictEvenRankComparison_zero p
  · have lower : 1 ≤ degree := by omega
    let φ := GammaSpace.nablaMap (strictEvenRankPicard p)
    let v := qUnitNat.app (picardGamma p).nabla
    have hv := (ConcreteCategory.isIso_iff_bijective _).1
      (OmegaSpectrumReplacement.omega_spectrum_replacement.2.2 (picardGamma p).nabla degree)
    have square := (Positive.comp_fun_eq (strictEvenRankComparison p) (evenProjection p) (φ ≫ v)
      (picardBaseLift_projection p _ _ pullback.condition) degree).trans
      (Positive.comp_fun_eq φ v (φ ≫ v) rfl degree).symm
    exact (Function.Bijective.of_comp_iff' (evenProjection_positive p degree lower) _).1
      ((congrArg Function.Bijective square).mpr (hv.comp (strictEvenRankPicard_stable_positive p degree lower)))

theorem rectifiedMayToEvenPicard_weak_iff_strictEvenLeg :
    IsStableWeakEquivalence (rectifiedMayToEvenPicard p) ↔
      IsStableWeakEquivalence (GammaSpace.nablaMap (originalMayStrictEvenLeg p)) := by
  rw [← originalMayStrictEvenLeg_comparison p]
  exact ⟨IsStableWeakEquivalence.of_comp_left (strictEvenRankComparison_stable p),
    fun h => IsStableWeakEquivalence.comp h (strictEvenRankComparison_stable p)⟩

end StableAdams.EvenPicardSpectrum.MayRectification
