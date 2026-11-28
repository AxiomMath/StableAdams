module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.RankSquareIntegerGammaSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.StableComparison
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

abbrev rowRankQ := RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q

abbrev localizedRowZeroGraded (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    GradedGamma.{1} :=
  (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e)).X.zeroGraded

private abbrev kuLift (p : ℕ) [Fact p.Prime] : Spectrum.{1} :=
  spectrumUL.obj (kuLoc (pUFunctor.{0} p))

private def kuLiftToBLoc (p : ℕ) [Fact p.Prime] :
    kuLift p ⟶ (liftedBLocGraded p).E.nabla :=
  spectrumUL.map (klToBlSpec (pUFunctor.{0} p)) ≫ (nablaULIso (BLoc (pUFunctor.{0} p))).hom

private theorem kuLiftToBLoc_weak (p : ℕ) [Fact p.Prime] :
    Spectrum.IsStableWeakEquivalence (kuLiftToBLoc p) :=
  (spectrumUL_unitary_stable
    (L := pUFunctor.{0} p) (fun f hf => StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pU_map p f hf)).comp
      (@StablePushoutMayerVietoris.isStableWeak_of_isIso _ _ (nablaULIso (BLoc (pUFunctor.{0} p))).hom
        (nablaULIso (BLoc (pUFunctor.{0} p))).isIso_hom)

private theorem kuLiftToBLoc_rank (p : ℕ) [Fact p.Prime] :
    kuLiftToBLoc p ≫ zeroSpectrumIntegralRank (liftedBLocGraded p) =
      (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) := by
  let B := spectrumUL.obj (buLoc (pUFunctor.{0} p))
  let k : kuLift p ⟶ B := spectrumUL.map (klToBlSpec (pUFunctor.{0} p))
  let i : B ⟶ (liftedBLocGraded p).E.nabla :=
    (nablaULIso (BLoc (pUFunctor.{0} p))).hom
  let r : (liftedBLocGraded p).E.nabla ⟶ liftedIntegerGamma.nabla :=
    zeroSpectrumIntegralRank (liftedBLocGraded p)
  let b : B ⟶ spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ :=
    spectrumUL.map (buLocToHZ (pUFunctor.{0} p))
  let z : spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ liftedIntegerGamma.nabla :=
    liftedHZGammaIso.hom
  have h : i ≫ r = b ≫ z := liftedBLocIntegralRank_eq p
  let bK : kuLift p ⟶ spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ :=
    spectrumUL.map (kuLocToHZ (pUFunctor.{0} p))
  have h' : k ≫ b = bK := spectrumUL_unitary_rank (pUFunctor.{0} p)
  have h₁ : kuLiftToBLoc p ≫ r = k ≫ (i ≫ r) := Category.assoc k i r
  have h₂ : k ≫ (i ≫ r) = k ≫ (b ≫ z) := congrArg (fun f => k ≫ f) h
  have h₃ : k ≫ (b ≫ z) = (k ≫ b) ≫ z := (Category.assoc k b z).symm
  have h₄ : (k ≫ b) ≫ z = bK ≫ z := congrArg (fun f => f ≫ z) h'
  exact h₁.trans (h₂.trans (h₃.trans h₄))

private def kuLiftToBLocIso (p : ℕ) [Fact p.Prime] :
    rowRankQ.obj (kuLift p) ≅ rowRankQ.obj (liftedBLocGraded p).E.nabla :=
  Localization.isoOfHom rowRankQ RelativeCategoryHammocks.stableWeakEquivalences (kuLiftToBLoc p) (kuLiftToBLoc_weak p)

private theorem kuLiftToBLocIso_rank (p : ℕ) [Fact p.Prime] :
    (kuLiftToBLocIso p).hom ≫ rowRankQ.map (zeroSpectrumIntegralRank (liftedBLocGraded p)) =
      rowRankQ.map (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) :=
  (rowRankQ.map_comp _ _).symm.trans (congrArg (fun f => rowRankQ.map f) (kuLiftToBLoc_rank p))

def localizedRowToKuLift (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    rowRankQ.obj (localizedRowZeroGraded p e).E.nabla ≅ rowRankQ.obj (kuLift p) :=
  derivedRowZeroToBLoc p e ≪≫ (kuLiftToBLocIso p).symm

theorem localizedRowToKuLift_rank (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    (localizedRowToKuLift p e).hom ≫
      rowRankQ.map (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) =
      rowRankQ.map (zeroSpectrumIntegralRank (localizedRowZeroGraded p e)) := by
  have h : (kuLiftToBLocIso p).inv ≫ rowRankQ.map
      (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) =
      rowRankQ.map (zeroSpectrumIntegralRank (liftedBLocGraded p)) :=
    (Iso.inv_comp_eq _).2 (kuLiftToBLocIso_rank p).symm
  change ((derivedRowZeroToBLoc p e).hom ≫ (kuLiftToBLocIso p).inv) ≫
    rowRankQ.map (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) = _
  rw [Category.assoc, h]
  exact derivedRowZeroToBLoc_rank p e

private abbrev gammaCoefficientLeg (p : ℕ) [Fact p.Prime] :
    spQ liftedIntegerGamma.nabla ⟶ spQ (liftedPLocalIntegerSpectrum p) :=
  spQMap (liftedCoefficientLocalization p)

abbrev rankGammaHPullback (p : ℕ) [Fact p.Prime] : SpQ.{1} :=
  ProperModelDerivedPullback.hPullback rankStableFactUL (centralRankToPLocalGamma p) (gammaCoefficientLeg p)

private abbrev rankGammaHPullbackComparison (p : ℕ) [Fact p.Prime] :
    spQ (kuLift p) ⟶ rankGammaHPullback p :=
  ProperModelDerivedPullback.comparison rankStableFactUL (centralRankToPLocalGamma p) (gammaCoefficientLeg p)
    (eSupUL p) (kuRankToIntegerGamma p) (supplierRankSquareSelected p)

private def rankGammaHPullbackComparisonIso (p : ℕ) [Fact p.Prime] :
    rowRankQ.obj (kuLift p) ≅ rowRankQ.obj (rankGammaHPullback p : Spectrum.{1}) :=
  Localization.isoOfHom rowRankQ RelativeCategoryHammocks.stableWeakEquivalences
    (rankGammaHPullbackComparison p : kuLift p ⟶ (rankGammaHPullback p : Spectrum.{1}))
    ((StablePushoutMayerVietoris.wQ_iff _).1 (supplierRankCartesianSelected p))

def localizedRowRankPullbackIso (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    rowRankQ.obj (localizedRowZeroGraded p e).E.nabla ≅
      rowRankQ.obj (rankGammaHPullback p : Spectrum.{1}) :=
  localizedRowToKuLift p e ≪≫ rankGammaHPullbackComparisonIso p

private abbrev integralFactorObject (p : ℕ) [Fact p.Prime] : SpQ.{1} :=
  ProperModelDerivedPullback.fibRep (C := SpQ.{1}) rankStableFactUL (gammaCoefficientLeg p)

private abbrev integralFactorInclusion (p : ℕ) [Fact p.Prime] :
    liftedIntegerGamma.nabla ⟶ (integralFactorObject p : Spectrum.{1}) :=
  ProperModelDerivedPullback.fibRepI (C := SpQ.{1}) rankStableFactUL (gammaCoefficientLeg p)

private def integralFactorIso (p : ℕ) [Fact p.Prime] :
    rowRankQ.obj liftedIntegerGamma.nabla ≅ rowRankQ.obj (integralFactorObject p : Spectrum.{1}) :=
  Localization.isoOfHom rowRankQ RelativeCategoryHammocks.stableWeakEquivalences (integralFactorInclusion p)
    ((StablePushoutMayerVietoris.wQ_iff _).1 (ProperModelDerivedPullback.trivialCofibration_fibRepI (C := SpQ.{1}) rankStableFactUL
      (gammaCoefficientLeg p)).2)

private abbrev rankGammaHPullbackSnd (p : ℕ) [Fact p.Prime] :
    (rankGammaHPullback p : Spectrum.{1}) ⟶ (integralFactorObject p : Spectrum.{1}) :=
  pullback.snd (C := SpQ.{1}) _ _

def rankGammaHPullbackIntegral (p : ℕ) [Fact p.Prime] :
    rowRankQ.obj (rankGammaHPullback p : Spectrum.{1}) ⟶ rowRankQ.obj liftedIntegerGamma.nabla :=
  rowRankQ.map (rankGammaHPullbackSnd p) ≫ (integralFactorIso p).inv

theorem localizedRowRankPullbackIso_integral (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    (localizedRowRankPullbackIso p e).hom ≫ rankGammaHPullbackIntegral p =
      rowRankQ.map (zeroSpectrumIntegralRank (localizedRowZeroGraded p e)) := by
  have h : (rankGammaHPullbackComparisonIso p).hom ≫ rowRankQ.map (rankGammaHPullbackSnd p) =
      rowRankQ.map (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) ≫ (integralFactorIso p).hom :=
    (rowRankQ.map_comp _ _).symm.trans ((congrArg (fun f => rowRankQ.map f)
      (ProperModelDerivedPullback.comparison_snd rankStableFactUL (centralRankToPLocalGamma p) (gammaCoefficientLeg p)
        (eSupUL p) (kuRankToIntegerGamma p) (supplierRankSquareSelected p))).trans (rowRankQ.map_comp _ _))
  have h' : (rankGammaHPullbackComparisonIso p).hom ≫ rankGammaHPullbackIntegral p =
      rowRankQ.map (kuRankToIntegerGamma p : kuLift p ⟶ liftedIntegerGamma.nabla) := by
    unfold rankGammaHPullbackIntegral
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => (localizedRowToKuLift p e).hom ≫ f) h').trans
    (localizedRowToKuLift_rank p e))

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
