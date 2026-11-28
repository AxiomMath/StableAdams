module

public import StableAdams.AlgebraicTopology.Spectra.Homology.FundamentalClass
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Biadditive
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fundamental class of a stage sphere in its true stable group

* **`fundT n = Φ0 (fundH n) ∈ T_n(sph n)`**: the true fundamental class of the stage sphere, the
  image of `fundH n` under the identification `Φ0` of the groups of `H` with the true stable groups.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.RatHur

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.MonoidalStableHomotopyCategory

attribute [local instance] stableModelStructure

/-- **The true fundamental class** of the stage sphere. -/
def fundT (n : ℤ) : (trueGroups n).obj (sph n) := Φ0 n (Fs n) (fundH n)

end StableAdams.ConnectiveComplexKTheory.RatHur
