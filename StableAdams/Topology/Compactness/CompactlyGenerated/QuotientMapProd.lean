module

public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Quotient maps times the interval
-/

open Topology

namespace StableAdams.ArithmeticFractureSquare

variable {E B T Z : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace T]
  [TopologicalSpace Z]

/-- For a quotient map `q` and a locally compact `T`, `q × 1_T` is a quotient map. -/
theorem isQuotientMap_prodMap_id [LocallyCompactSpace T] {q : E → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q id : E × T → B × T) := by
  refine ⟨isCoinducing_iff.mpr fun U => ⟨fun hU => ?_,
    fun hU => hU.preimage (hq.continuous.prodMap continuous_id)⟩,
    hq.surjective.prodMap Function.surjective_id⟩
  rw [isOpen_iff_continuous_mem]
  refine hq.continuous_lift_prod_left (g := fun p => p ∈ U) ?_
  exact (isOpen_iff_continuous_mem).mp hU

/-- Continuous maps on `E × T` constant along `q` descend to continuous maps on `B × T`. -/
theorem continuous_of_prodMap_id [LocallyCompactSpace T] {q : E → B} (hq : IsQuotientMap q)
    (h : B × T → Z) (hh : Continuous fun p : E × T => h (q p.1, p.2)) : Continuous h :=
  hq.continuous_lift_prod_left hh

end StableAdams.ArithmeticFractureSquare
