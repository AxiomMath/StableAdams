module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrism
import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.OneObject
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.GroupCompletionSquare
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.SectionedFibrationClassification.StrPrism

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The component monoid of the original enriched endomorphisms is a group. -/
def EndHomGrouplike : Prop :=
  ∀ f : (Hm Y Y) _⦋0⦌, ∃ g : (Hm Y Y) _⦋0⦌,
    π₀comp (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk (lid 0 Y) ∧
    π₀comp (SSet.π₀.mk g) (SSet.π₀.mk f) = SSet.π₀.mk (lid 0 Y)

private abbrev T := endObj Y
private abbrev B := diag.obj (nerveB (EndCat Y))
private abbrev E := diag.obj (overB (EndCat Y) (T Y))
private abbrev a := basePt (T Y)
private abbrev b := diag.map (projB (EndCat Y) (T Y))
private abbrev i := chi (T Y) (T Y)
private abbrev e := endBarIsoOneObjectDiag Y

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
