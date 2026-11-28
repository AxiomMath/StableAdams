module


import all TauCeti.Topology.Category.TopPair
public import StableAdams.Topology.Homotopy.MappingCone.CollapseNaturality
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.PairMap
public import StableAdams.Topology.Sphere.Suspension
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Sphere.TopCat
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The product-disk characteristic pair map in exact sphere coordinates

The checked characteristic map first lands in the mapping cone of the join
Hopf map. The checked join and suspension sphere homeomorphisms carry this
to a mapping cone whose source and target are the exact Euclidean spheres
used by the normalized integral Hopf coefficient.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfExactCharacteristicPair

open StableAdams.SphereKTheory.ProductDiskCharacteristic

private abbrev Source (d : ℕ) :=
  Metric.sphere (0 : E (d + d)) 1
private abbrev Target (d : ℕ) :=
  StableAdams.SphereKTheory.SphereCohomology.Sphere d

private def transportSourceHomeomorph {m k : ℕ}
    {X : Type*} [TopologicalSpace X] (h : m = k)
    (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  cases h
  exact e

/-- The genuine quotient join in the `d+d` Euclidean sphere model. -/
def sourceHomeomorph (d : ℕ) (hd : 1 < d) :
    TopologicalJoin (S d) (S d) ≃ₜ Source d :=
  transportSourceHomeomorph (show 2 * d = d + d by omega)
    (TopologicalJoin.euclideanSphereHomeomorph d (by omega : 0 < d))

/-- The genuine suspension in the exact target Euclidean sphere model. -/
def targetHomeomorph (d : ℕ) (hd : 1 < d) :
    Suspension (S d) ≃ₜ Target d :=
  Suspension.euclideanSphereHomeomorph d (by omega)

/-- The continuous Hopf sphere map obtained by transporting both quotient
coordinates. -/
def exactJoinHopfMap (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) : C(Source d, Target d) :=
  (TopologicalJoin.homeomorphMap (targetHomeomorph d hd)).comp
    ((joinHopfMap d μ).comp
      (TopologicalJoin.homeomorphMap (sourceHomeomorph d hd).symm))

/-- The quotient Hopf map and its exact-sphere coordinate expression form
a commuting square of attaching maps. -/
theorem exactJoinHopfMap_square (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (z : TopologicalJoin (S d) (S d)) :
    targetHomeomorph d hd (joinHopfMap d μ z) =
      exactJoinHopfMap d hd μ (sourceHomeomorph d hd z) := by
  change targetHomeomorph d hd (joinHopfMap d μ z) =
    targetHomeomorph d hd
      (joinHopfMap d μ
        ((sourceHomeomorph d hd).symm (sourceHomeomorph d hd z)))
  rw [(sourceHomeomorph d hd).symm_apply_apply]

/-- The homeomorphic source and target coordinate square induces a map of
genuine mapping-cone pairs. -/
def joinToExactConePairMap (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    StableAdams.SphereKTheory.TopologicalMappingCone.Relative.conePair (joinHopfMap d μ) ⟶
      StableAdams.SphereKTheory.TopologicalMappingCone.Relative.conePair
        (exactJoinHopfMap d hd μ) :=
  StableAdams.SphereKTheory.TopologicalMappingCone.Relative.conePairMap
    (joinHopfMap d μ) (exactJoinHopfMap d hd μ)
    (TopologicalJoin.homeomorphMap (sourceHomeomorph d hd))
    (TopologicalJoin.homeomorphMap (targetHomeomorph d hd))
    (exactJoinHopfMap_square d hd μ)

/-- The actual product-disk characteristic map with its Hopf cone written
in exact Euclidean sphere coordinates. -/
def exactCharacteristicPairMap (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    StableAdams.SphereKTheory.ProductDiskCharacteristicPair.diskProductPair d ⟶
      StableAdams.SphereKTheory.TopologicalMappingCone.Relative.conePair
        (exactJoinHopfMap d hd μ) :=
  StableAdams.SphereKTheory.ProductDiskCharacteristicPair.characteristicPairMap d (by omega) μ ≫
    joinToExactConePairMap d hd μ

end StableAdams.SphereKTheory.HopfExactCharacteristicPair
