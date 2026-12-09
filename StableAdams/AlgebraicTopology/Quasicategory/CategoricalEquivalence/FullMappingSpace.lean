module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInversePostcomposition
import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.MappingSpaceFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences are fully faithful on full mapping spaces

**`fmapPost_weak_of_jInverse`**: a map of quasicategories with a `J`-homotopy inverse induces
Kan–Quillen weak equivalences `Map_V(a, b) ⟶ Map_W(fa, fb)` on all full mapping spaces, and so does
its inverse.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.JInverseFullMappingSpace

open StableAdams.SectionedFibrationClassification SSet QCat StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes

/-- **A `J`-inverse pair is weak on all full mapping spaces**, in both directions. -/
theorem fmapPost_weak_of_jInverse {V W : SSet.{w}} [V.Quasicategory] [W.Quasicategory] (f : V ⟶ W)
    (g : W ⟶ V) (A₁ : JHomotopy (f ≫ g) (𝟙 V)) (A₂ : JHomotopy (g ≫ f) (𝟙 W)) :
    (∀ a b : V _⦋0⦌, SSetW.IsWeakEquivalence (fmapPost f a b)) ∧
      (∀ a b : W _⦋0⦌, SSetW.IsWeakEquivalence (fmapPost g a b)) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact JEqv.fmapPost_weak (z := ![a, b]) f
      (JEqv.coreMap_postMap_weak f g A₁ A₂ (Δ[1] : SSet.{w})).1
      (JEqv.coreMap_postMap_weak f g A₁ A₂
        ((MarkedY.V.{w} 1 : (Δ[1] : SSet.{w}).Subcomplex) : SSet.{w})).1
  · exact JEqv.fmapPost_weak (z := ![a, b]) g
      (JEqv.coreMap_postMap_weak f g A₁ A₂ (Δ[1] : SSet.{w})).2
      (JEqv.coreMap_postMap_weak f g A₁ A₂
        ((MarkedY.V.{w} 1 : (Δ[1] : SSet.{w}).Subcomplex) : SSet.{w})).2

variable {N : SSet.{w}}

end StableAdams.GammaSpaceHomotopyTheory.JInverseFullMappingSpace
