module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential suspension as a cone quotient

* `suspension_isPushout`: for a sequential spectrum `A`, the square `A ⟶ cone A`, `A ⟶ 0`,
  `cone A ⟶ Σ A`, `0 ⟶ Σ A` is a pushout: `Σ A` is the cone quotient `cone A / A`
  (`suspensionPushoutIsColimit`).
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CovExact

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.SequentialMappingCone.SequentialCone

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

variable {A B : Spectrum.{0}} (i : A ⟶ B)

/-- `Σ A` is the cone quotient `cone A ⊔_A 0`. -/
theorem suspension_isPushout (A : Spectrum.{0}) :
    IsPushout (inclusion A) (Spectrum.toZero A) (quotient A) (Spectrum.fromZero (suspension A)) :=
  IsPushout.of_isColimit (suspensionPushoutIsColimit A)

end StableAdams.ConnectiveComplexKTheory.CovExact
