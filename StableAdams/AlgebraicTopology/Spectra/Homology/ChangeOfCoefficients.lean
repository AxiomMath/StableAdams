module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Change of coefficients

For a map `φ : K ⟶ K'` of symmetric spectra, `cmap φ i E : H_i(E; K) →+ H_i(E; K')` is the
literal `π_i(φ ▷ QE)`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

variable {K K' : SymmetricSpectrum} [MonObj K] [MonObj K'] (φ : K ⟶ K')

omit [MonObj K] [MonObj K'] in
/-- **Change of coefficients** `H_i(E; K) → H_i(E; K')`, the literal `π_i(φ ▷ QE)`. -/
def cmap (i : ℤ) (E : SymmetricSpectrum) : hom K i E →+ hom K' i E := ((trueGroups i).map (φ ▷ cofRep.obj E)).hom

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
