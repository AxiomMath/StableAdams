module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductDisk
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.ProductPair
public import StableAdams.Topology.Homotopy.MappingCone.RelativeCohomology

import all TauCeti.Topology.Category.TopPair
public import TauCeti.Topology.Category.TopPair
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The product-disk characteristic map as a map of topological pairs

The source is the literal product pair used for the integral external cup.
The checked boundary formula makes the characteristic map a morphism into
the mapping cone paired with the image of its base.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.ProductDiskCharacteristicPair

open StableAdams.SphereKTheory.ProductDiskCharacteristic

/-- The sphere, viewed as a subset of its closed disk. -/
def sphereInDisk (d : ℕ) : Set (D d) :=
  {x | (x : E d) ∈ S d}

/-- The literal product pair `(D_d×D_d,(S_d×D_d)∪(D_d×S_d))`
used by the relative external cup. -/
def diskProductPair (d : ℕ) : TopPair :=
  StableAdams.SphereKTheory.RelativeExternalCup.productPair
    (X := TopCat.of (D d)) (Y := TopCat.of (D d))
    (sphereInDisk d) (sphereInDisk d)

/-- Membership in the product pair's subspace is exactly membership in the
previously checked product-disk boundary. -/
theorem mem_diskProductPair_boundary_iff (d : ℕ) (p : D d × D d) :
    p ∈ StableAdams.SphereKTheory.RelativeExternalCup.boundary
      (X := TopCat.of (D d)) (Y := TopCat.of (D d))
      (sphereInDisk d) (sphereInDisk d) ↔
    (((p.1 : E d), (p.2 : E d)) : E d × E d) ∈ B d := by
  rw [StableAdams.SphereKTheory.RelativeExternalCup.mem_boundary]
  change ((p.1 : E d) ∈ S d ∨ (p.2 : E d) ∈ S d) ↔
    (((p.1 : E d), (p.2 : E d)) ∈
      (S d ×ˢ D d) ∪ (D d ×ˢ S d))
  simp only [Set.mem_union, Set.mem_prod]
  constructor
  · rintro (hs | hs)
    · exact Or.inl ⟨hs, p.2.property⟩
    · exact Or.inr ⟨p.1.property, hs⟩
  · rintro (⟨hs, _⟩ | ⟨_, hs⟩)
    · exact Or.inl hs
    · exact Or.inr hs

/-- The characteristic product-disk map is a genuine map of topological
pairs into the Hopf mapping cone relative to its base. -/
def characteristicPairMap (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) :
    diskProductPair d ⟶
      StableAdams.SphereKTheory.TopologicalMappingCone.Relative.conePair (joinHopfMap d μ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (characteristicMap d hd μ)) (by
    intro p hp
    have hb : (((p.1 : E d), (p.2 : E d)) : E d × E d) ∈ B d :=
      (mem_diskProductPair_boundary_iff d p).mp hp
    let b : B d := ⟨((p.1 : E d), (p.2 : E d)), hb⟩
    have hemb : boundaryEmbedding d b = p := by
      apply Prod.ext <;> apply Subtype.ext <;> rfl
    change characteristicMap d hd μ p ∈
      Set.range (StableAdams.SphereKTheory.TopologicalMappingCone.base (joinHopfMap d μ))
    refine ⟨StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d hd μ b, ?_⟩
    rw [← hemb]
    exact (characteristicMap_boundary d hd μ b).symm)

@[simp] theorem characteristicPairMap_fst_apply (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) (p : D d × D d) :
    TopPair.Hom.fst (characteristicPairMap d hd μ) p =
      characteristicMap d hd μ p := (rfl)

end StableAdams.SphereKTheory.ProductDiskCharacteristicPair
