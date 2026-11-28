module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectra as objects of the sequential stable model

`SpQ0` is the type of objects of the sequential stable model
(`SequentialStableModelStructure.stableModelCategory`) in universe `0`; `toQ` and `fromQ` regard a
spectrum as an object of it and conversely.
-/

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Rect

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- The sequential stable model. -/
abbrev SpQ0 : Type 1 := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}

/-- A spectrum as an object of the stable model. -/
abbrev toQ (E : Spectrum.{0}) : SpQ0 := E

/-- An object of the stable model as a spectrum. -/
abbrev fromQ (E : SpQ0) : Spectrum.{0} := E

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Rect
