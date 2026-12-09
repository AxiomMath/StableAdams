module


import all TauCeti.Topology.Category.TopPair
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.EuclideanPairMap
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Open overlapping bands around the exact suspension hemispheres

The strict time bands overlap around the equator and cover the entire
mapping-cone base. The checked closed hemisphere pair maps factor through
them. Openness is relative to the embedded base, as needed for subdivision
on the base.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfExactHemisphereBands

open StableAdams.SphereKTheory.ProductDiskCharacteristic

private abbrev f (d : ℕ) (hd : 1 < d) (μ : C(S d × S d, S d)) :=
  StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap d hd μ

end StableAdams.SphereKTheory.HopfExactHemisphereBands
