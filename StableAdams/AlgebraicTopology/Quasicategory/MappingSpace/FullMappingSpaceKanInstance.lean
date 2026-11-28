module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full mapping spaces of a quasicategory are Kan complexes

For vertices `x`, `y` of a quasicategory `V`, the full mapping space `FMap x y` is a Kan complex
(`fmap_kan`, an instance of `FMap_kanComplex`).
-/

open CategoryTheory Limits Simplicial Opposite

universe v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace SSet

variable {V : SSet.{v}} [V.Quasicategory]

instance fmap_kan (x y : V _⦋0⦌) : KanComplex (FMap x y) := FMap_kanComplex x y

end StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality
