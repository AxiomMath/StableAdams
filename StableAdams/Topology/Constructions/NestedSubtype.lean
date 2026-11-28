module

public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Constructions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v w

namespace StableAdams.NestedSubtype

variable {X : Type u} [TopologicalSpace X]

abbrev Nested (A B : Set X) := {z : A // z.val ∈ B}

def nest (A B : Set X) (h : B ⊆ A) (t : B) : Nested A B :=
  ⟨⟨t.val, h t.property⟩, t.property⟩

def inclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

end StableAdams.NestedSubtype
