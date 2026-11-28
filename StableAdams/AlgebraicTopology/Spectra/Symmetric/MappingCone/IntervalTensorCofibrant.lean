module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open scoped ZeroObject StableAdams.IntervalObjectMappingCone
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

theorem intervalTensor_cof (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (initial.to (A ⊗ intervalSpectrum)) :=
  isCof_tensor hA (StableAdams.SymmetricMonoidalLocalization.StableMonoid.free_genI_cof 0 Iplus)

end StableAdams.IntervalObjectMappingCone
