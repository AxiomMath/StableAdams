module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.WeakEquivalenceClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.BraidingUnitors
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The chosen descended tensor after the swap

For a class `W` of maps of symmetric spectra, `PhiP : LL W ⊗ LL W ⟶ LL W` is the descended tensor
`descU (dT_relW W)` precomposed with the swap `swapT`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Limits

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-! ### Cofibrant spectra -/

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

attribute [local irreducible] RelSmash.relMonoidal

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

/-- The chosen descended tensor after `swapT`. -/
abbrev PhiP : LL W ⊗ LL W ⟶ LL W := swapT _ _ ≫ descU (dT_relW W)

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
