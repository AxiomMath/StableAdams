module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HammockEnrichment
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.ULiftWeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe lift of a locally Kan simplicial category is locally Kan

`StableAdams.SectionedFibrationClassification.StrPrism` is stated for objects and hom simplicial sets in one
universe. A Mathlib simplicial category `C : Type (max u v)`, `[Category.{v} C]` (e.g. Kan complexes
or Γ-spaces in `SSet.{v}`, objects in `Type (v + 1)`) is covered through the universe lift
`UniverseGeneralHammockComparison.HamEnrU.ULiftEnr C` (homs `ULift`ed to `SSet.{max u v}`), which is `SSet.{max u v}`-enriched
on `Type (max u v)`, so `StrPrism` applies to it verbatim. Its local Kan-ness follows from that of
`C` by `StableAdams.SectionedFibrationClassification.ULiftW.kan_UL`.

Scope: the conclusions are about `hcNerve (ULiftEnr C)`, not `SimplicialNerve C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  SimplicialCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveUniverseLift

open StableAdams.SectionedFibrationClassification SSet StableAdams.SectionedFibrationClassification.Binerve

 StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

/-- **The universe lift of a locally Kan simplicial category is locally Kan.** -/
theorem ulift_locallyKan {C : Type (max u v)} [Category.{v} C] [SimplicialCategory C]
    (hKan : ∀ a b : C, SSet.KanComplex (sHom a b)) (a b : ULiftEnr C) :
    SSet.KanComplex (EnrichedCategory.Hom (V := SSet.{max u v}) a b) := by
  have := hKan (show C from a) (show C from b)
  exact StableAdams.SectionedFibrationClassification.ULiftW.kan_UL.{v, max u v} (sHom (show C from a) (show C from b))

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveUniverseLift
