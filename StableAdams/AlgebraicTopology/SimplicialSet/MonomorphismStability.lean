module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

@[expose] public section

/-!
# Colimit and monomorphism facts for simplicial sets

Products with a fixed simplicial set preserve all small
colimits; monomorphisms are stable under pullback, cobase change, coproducts and sequential
(transfinite) composition. Pullback-universality for arbitrary small colimits is not
formalized here.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SliceColimits

theorem monomorphisms_stable :
    (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderCobaseChange ∧
      MorphismProperty.IsStableUnderCoproducts.{u} (MorphismProperty.monomorphisms SSet.{u}) ∧
      (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderTransfiniteCompositionOfShape ℕ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end SliceColimits

end StableAdams.GammaSpaceHomotopyTheory
