module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fundamental class of a stage sphere

In the monoidal stable homotopy category `H`, with its sphere family `S`, the representability
`repM` and the stage spheres `sph n = F_{n₀(n)} S^{s₀(n)+2}` (`sphIso n : S n ≅ [sph n]`):

* `Fs n`: the stage sphere `sph n` as a cofibrant spectrum;
* **`fundH n`**: the fundamental class `repM (sphIso n).hom ∈ π_n [sph n]`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.RatHur

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableN0 stableS0)

attribute [local instance] stableModelStructure

/-! ### The fundamental class -/

/-- The cofibrant stage sphere of degree `n`. -/
abbrev Fs (n : ℤ) : CofSp := Fc (stableN0 n) (sphK (stableS0 n + 2) (𝟙_ PointedSSet.{0}))

/-- **The fundamental class** of the stage sphere. -/
def fundH (n : ℤ) : piH n (ob (Fs n)) := repM n _ (sphIso n).hom

end StableAdams.ConnectiveComplexKTheory.RatHur
