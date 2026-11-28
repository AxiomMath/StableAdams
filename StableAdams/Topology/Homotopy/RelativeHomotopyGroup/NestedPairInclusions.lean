module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Map
public import StableAdams.Topology.Constructions.NestedSubtype

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

namespace StableAdams.NestedPairInclusions

open StableAdams.CubicalRelativeHomotopy StableAdams.NestedSubtype

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

def iota : BasedPairMap ({z : A | z.val ∈ B} : Set A) B (nest A B h b) b where
  toContinuousMap := inclusion A
  mapsTo' := fun _ hz ↦ hz
  map_basepoint' := rfl

def q : BasedPairMap B A b ⟨b.val, h b.property⟩ where
  toContinuousMap := ContinuousMap.id X
  mapsTo' := fun _ hx ↦ h hx
  map_basepoint' := rfl

end StableAdams.NestedPairInclusions
