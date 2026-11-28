module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankSquare
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

private instance selectedRankRightProper : ProperModelDerivedPullback.IsRightProper SpQ.{1} :=
  TwoSidedNerveBarComparison.QLocalModel.isRightProper stableData_A4 stableData_A5 stableData_A6

abbrev liftedPLocalIntegerSpectrum (p : ℕ) [Fact p.Prime] : Spectrum.{1} :=
  (gammaUL (gammaSpace (StableAdams.ArithmeticFractureSquare.PLocal.R p))).nabla

abbrev liftedHZGammaIso :
    spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ ≅ liftedIntegerGamma.nabla :=
  nablaULIso (gammaSpace ℤ)

abbrev liftedHpGammaIso (p : ℕ) [Fact p.Prime] :
    spectrumUL.obj (Hp p) ≅ liftedPLocalIntegerSpectrum p :=
  nablaULIso (gammaSpace (StableAdams.ArithmeticFractureSquare.PLocal.R p))

abbrev centralRankToPLocalGamma (p : ℕ) [Fact p.Prime] :
    centralReplacementUL p ⟶ spQ (liftedPLocalIntegerSpectrum p) :=
  centralRankUL p ≫ spQMap (liftedHpGammaIso p).hom

abbrev kuRankToIntegerGamma (p : ℕ) [Fact p.Prime] :
    spQ (spectrumUL.obj (kuLoc (pUFunctor p))) ⟶ spQ liftedIntegerGamma.nabla :=
  rankUL p ≫ spQMap liftedHZGammaIso.hom

theorem supplierRankSquareSelected (p : ℕ) [Fact p.Prime] :
    eSupUL p ≫ centralRankToPLocalGamma p = kuRankToIntegerGamma p ≫ spQMap (liftedCoefficientLocalization p) := by
  let r := spQMap (liftedHpGammaIso p).hom
  let z := spQMap liftedHZGammaIso.hom
  let c := spQMap (liftedCoefficientLocalization p)
  have h : coefficientUL p ≫ r = z ≫ c := liftedCoefficientLocalization_comm p
  calc
    eSupUL p ≫ centralRankToPLocalGamma p = (eSupUL p ≫ centralRankUL p) ≫ r :=
      (Category.assoc _ _ _).symm
    _ = (rankUL p ≫ coefficientUL p) ≫ r := congrArg (fun f => f ≫ r) (supplierRankSquareUL p)
    _ = rankUL p ≫ (coefficientUL p ≫ r) := Category.assoc _ _ _
    _ = rankUL p ≫ (z ≫ c) := congrArg (fun f => rankUL p ≫ f) h
    _ = kuRankToIntegerGamma p ≫ c := (Category.assoc _ _ _).symm

theorem supplierRankCartesianSelected (p : ℕ) [Fact p.Prime] :
    ProperModelDerivedPullback.IsHomotopyCartesian rankStableFactUL (centralRankToPLocalGamma p)
      (spQMap (liftedCoefficientLocalization p)) (eSupUL p) (kuRankToIntegerGamma p)
      (supplierRankSquareSelected p) := by
  let r := spQMap (liftedHpGammaIso p).hom
  let z := spQMap liftedHZGammaIso.hom
  have hr : WeakEquivalence r := (weakEquivalence_iff _).2
    ((StablePushoutMayerVietoris.wQ_iff _).2 (StablePushoutMayerVietoris.isStableWeak_of_isIso (liftedHpGammaIso p).hom))
  have hz : WeakEquivalence z := (weakEquivalence_iff _).2
    ((StablePushoutMayerVietoris.wQ_iff _).2 (StablePushoutMayerVietoris.isStableWeak_of_isIso liftedHZGammaIso.hom))
  have w₁ : centralRankUL p ≫ r = 𝟙 _ ≫ centralRankToPLocalGamma p := (Category.id_comp _).symm
  have w₂ : coefficientUL p ≫ r = z ≫ spQMap (liftedCoefficientLocalization p) :=
    liftedCoefficientLocalization_comm p
  have w₃ : eSupUL p ≫ 𝟙 _ = 𝟙 _ ≫ eSupUL p :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have w₄ : rankUL p ≫ z = 𝟙 _ ≫ kuRankToIntegerGamma p := (Category.id_comp _).symm
  exact (PuncturedCellRetraction.isHomotopyCartesian_iff_of_weakEquivalence rankStableFactUL
    (centralRankUL p) (coefficientUL p) (eSupUL p) (rankUL p) (supplierRankSquareUL p)
    (centralRankToPLocalGamma p) (spQMap (liftedCoefficientLocalization p)) (eSupUL p) (kuRankToIntegerGamma p)
    (supplierRankSquareSelected p) (𝟙 _) z r (𝟙 _) w₁ w₂ w₃ w₄).1
    (supplierRankCartesianUL p)

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
