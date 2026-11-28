module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

abbrev foldPhi (p : ℕ) : h2 (StableAdams.PicardGammaSpace.InvertibleFiberCore.presentationFibre (Pp p)) ⥤ HP p :=
  Φ p

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
