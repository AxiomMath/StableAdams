module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
open SSet MorphismProperty

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

/-- A prescribed compatible part of the coherent action endpoint extends
to the whole raw coherent diagram. -/
theorem nativeCentralAction_relative_lift (p : ℕ) {K : SSet.{1}} (A : K.Subcomplex)
    (raw : K ⟶ hcNerve.{0, 1} NativeCofSpectrum)
    (fixed : (A : SSet.{1}) ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p))
    (compatible : fixed ≫ nativeCentralRawNerve p = A.ι ≫ raw) :
    ∃ action : K ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p),
      A.ι ≫ action = fixed ∧ action ≫ nativeCentralRawNerve p = raw := by
  have := nativeCentralRawNerve_rlp p A.ι (monomorphisms.infer_property A.ι)
  let square : CommSq fixed A.ι (nativeCentralRawNerve p) raw := ⟨compatible⟩
  exact ⟨square.lift, square.fac_left, square.fac_right⟩

private abbrev intervalBoundary := (∂Δ[1] : (Δ[1] : SSet.{1}).Subcomplex)

end StableAdams.EvenPicardSpectrum.MayRectification
