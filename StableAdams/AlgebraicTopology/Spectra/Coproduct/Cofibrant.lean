module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.ModelCategory.LocalizedCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Countable coproducts of cofibrant symmetric spectra

* `isCof_of_isCofibrant`: cofibrant objects of the stable model structure `stableModelStructure`
  are projectively cofibrant (`IsCof`);
* `cofSigma`, `cofSigmaι`: the actual coproduct of a countable family in `CofSp`, with its
  injections.
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CWedge.Model

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

attribute [local instance] stableModelStructure

/-- Cofibrant objects of the stable model structure are projectively cofibrant. -/
theorem isCof_of_isCofibrant {X : SymmetricSpectrum} (h : IsCofibrant X) : IsCof X := by
  rw [isCofibrant_iff, cofibration_iff] at h
  exact h

variable (X : ℕ → CofSp)

/-- The actual coproduct of a countable family of cofibrant spectra, as a cofibrant spectrum. -/
def cofSigma : CofSp :=
  ⟨∐ fun i => (X i).obj, isCof_of_isCofibrant (by
    have : ∀ i, IsCofibrant (X i).obj := fun i => isCofibrant_of_isCof (X i).property
    exact isCofibrant_sigma fun i => (X i).obj)⟩

/-- Its actual injections. -/
def cofSigmaι (i : ℕ) : X i ⟶ cofSigma X := ObjectProperty.homMk (Sigma.ι (fun i => (X i).obj) i)

end StableAdams.SectionedFibrationClassification.CWedge.Model
