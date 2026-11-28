module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance for finite projection-family K₀ classes

Over a compact spatial base, the class of each time slice of a continuous
finite projection family is locally constant in time. On a preconnected time
space it is therefore constant. The closed real unit interval is a concrete
case.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace ProjectionFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- K₀ classes of time slices of a finite continuous projection family over a
compact base form a locally constant function of the parameter. -/
theorem locallyConstant_timeSliceKZero [CompactSpace X]
    (P : ProjectionFamily (X × Y) (Fin n)) :
    IsLocallyConstant (fun t : Y => (P.timeSlice t).toKZero) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro t₀
  refine ⟨P.timeGood t₀, P.isOpen_timeGood t₀, P.self_mem_timeGood t₀, ?_⟩
  intro t ht
  exact (P.toKZero_timeSlice_eq_of_mem_timeGood t₀ t ht).symm

/-- Projection-family K₀ classes are invariant along a preconnected parameter
space when the spatial base is compact. -/
theorem toKZero_timeSlice_eq_of_preconnected [CompactSpace X]
    [PreconnectedSpace Y] (P : ProjectionFamily (X × Y) (Fin n)) (t₀ t₁ : Y) :
    (P.timeSlice t₀).toKZero = (P.timeSlice t₁).toKZero :=
  P.locallyConstant_timeSliceKZero.apply_eq_of_preconnectedSpace t₀ t₁

/-- Invariance of a finite projection-family K₀ class under a continuous
homotopy parametrized by the real unit interval. -/
theorem toKZero_timeSlice_zero_eq_one [CompactSpace X]
    (P : ProjectionFamily (X × Set.Icc (0 : ℝ) 1) (Fin n)) :
    (P.timeSlice (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).toKZero =
      (P.timeSlice (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).toKZero := by
  letI : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact P.toKZero_timeSlice_eq_of_preconnected _ _

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
