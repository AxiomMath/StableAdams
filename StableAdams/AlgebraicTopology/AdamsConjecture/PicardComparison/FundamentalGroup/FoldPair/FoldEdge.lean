module

public import StableAdams.AlgebraicTopology.Picard.PLocal.FamilyEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev F4Core (p : ℕ) := K (Pp p) (hmP p)

private abbrev foldFam (D V : CofSp) := (pushA fold2).obj (pairFam D V)

abbrev foldedFibreEdge (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V) :=
  StableAdams.ConnectiveComplexKTheory.EvenSphere.famEdge p ((pushA fold2).map (pairRightMap D U V f))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
