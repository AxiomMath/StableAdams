module

public import StableAdams.Topology.Homotopy.MappingCone.Map

import all TauCeti.Topology.Category.TopPair

import all TauCeti.AlgebraicTopology.Singular.Excision
public import StableAdams.Topology.Homotopy.MappingCone.RelativeCohomology
public import TauCeti.Topology.Category.TopPair
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-!
# Naturality of mapping-cone collapse

The map induced on quotient mapping cones by a commuting square collapses
to the suspension map of its source-space component. This holds without any
hypothesis on the target-space component beyond the commuting square.
-/

noncomputable section

universe u₀ v₀ u₁ v₁

open CategoryTheory

namespace StableAdams.SphereKTheory.TopologicalMappingCone.Relative

variable {X₀ Y₀ X₁ Y₁ : Type}
variable [TopologicalSpace X₀] [TopologicalSpace Y₀]
variable [TopologicalSpace X₁] [TopologicalSpace Y₁]

/-- A commuting square of attaching maps induces a map of mapping-cone
pairs, with each cone paired with the image of its base. -/
def conePairMap (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x)) : conePair f₀ ⟶ conePair f₁ :=
  TopPair.ofSubsetMap
    (TopCat.ofHom (StableAdams.SphereKTheory.TopologicalMappingCone.map f₀ f₁ a b h)) (by
      rintro z ⟨y, rfl⟩
      change StableAdams.SphereKTheory.TopologicalMappingCone.map f₀ f₁ a b h
        (StableAdams.SphereKTheory.TopologicalMappingCone.base f₀ y) ∈
          Set.range (StableAdams.SphereKTheory.TopologicalMappingCone.base f₁)
      refine ⟨b y, ?_⟩
      exact (StableAdams.SphereKTheory.TopologicalMappingCone.map_base f₀ f₁ a b h y).symm)

@[simp] theorem conePairMap_fst_apply (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁))
    (a : C(X₀, X₁)) (b : C(Y₀, Y₁))
    (h : ∀ x, b (f₀ x) = f₁ (a x))
    (q : StableAdams.SphereKTheory.TopologicalMappingCone.Space f₀) :
    TopPair.Hom.fst (conePairMap f₀ f₁ a b h) q =
      StableAdams.SphereKTheory.TopologicalMappingCone.map f₀ f₁ a b h q := (rfl)

end StableAdams.SphereKTheory.TopologicalMappingCone.Relative
