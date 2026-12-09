module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.LocalizationCore
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.BarSubdivision
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.LocalizationCore
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.SubdivisionTests
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ParallelEdgeLoop
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev rank (q : ℕ) := (q + 3) / 2 + 1
private abbrev source (q : ℕ) := selfEqRankBarSubdivision p (rank q)
private abbrev target := LocalizedFunctorJHomotopy.LL (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p)
private abbrev stage (q : ℕ) := selfEqRankBarSubdivisionCoreStage p (rank q)
private abbrev mark (q : ℕ) := selfEqRankBarSubdivisionVertex p (rank q)
private abbrev toLocalization (q : ℕ) :=
  degreeFiberToLocalizationCore p (2 * (rank q : ℤ))

/-- Composable simplicial homotopies in the core suffice for finite
right-leg recognition at the same source marks. -/
theorem rectifiedMayToEvenPicard_weak_of_finiteCoreHomotopyTests
    (comparison : ∀ q : ℕ, source p q ⟶ (core (target p) : SSet.{1}))
    (homotopy : ∀ q : ℕ, StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic
      (stage p q ≫ toLocalization p q) (comparison q))
    (range : ∀ q : ℕ, ∀ j ≤ q + 1,
      Function.Bijective (realVertexMapPi (comparison q) (mark p q) (j + 2))) :
    Spectrum.IsStableWeakEquivalence (rectifiedMayToEvenPicard p) :=
  rectifiedMayToEvenPicard_weak_of_finiteSubdivisionStageTests p fun q j hj =>
    (selfEqRankBarSubdivisionCoreStage_realPi_bijective_iff_of_coreHomotopy p (rank q)
      (comparison q) (homotopy q) (mark p q) j).mpr (range q j hj)

open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.Serre StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

private abbrev rawCore (m : ℕ) := nativeMayRawRankOrdinaryCore (singularLocalTwoSphere p)
  (originalMayStrictLaws p) p m
private abbrev forgetFibre (m : ℕ) := degreeFiberToLocalizationCore p (2*((m+1 : ℕ) : ℤ))

open StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
attribute [local instance] Core.LMap_kanComplex

private abbrev rankPicardVertex (m : ℕ) :=
  (originalPicardCoreDegreeFiberInclusion p (2*((m+1 : ℕ) : ℤ))).app _ (selfEqRankBarCoreVertex p (m+1))

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SimplicialCategory StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
attribute [local instance] symSimplicial

open HomotopicalAlgebra

end StableAdams.EvenPicardSpectrum.MayRectification
