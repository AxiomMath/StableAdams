module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertex
public import StableAdams.AlgebraicTopology.Picard.UnitComponent.UnitOfComponent
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

/-- The actual rank-zero unit vertex is an actual unit mark. -/
theorem unit_mayUnitVertex (p : ℕ) [Fact p.Prime] :
    InvertibleComponents.Unit
      (qP (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p))
      (mayUnitVertex p) :=
  unit_of_component_one _
    (InvertiblePresentation.properties (StableAdams.EvenPicardSpectrum.presentation p)
      (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).1
    (InvertiblePresentation.properties (StableAdams.EvenPicardSpectrum.presentation p)
      (StableAdams.EvenPicardSpectrum.monoidalPresentation p)).2
    (mayUnitVertex p) (mayUnitVertex_component p)

end StableAdams.PLocalStableAdamsConjecture
