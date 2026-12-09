module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.InvertibleIntertwiner
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unstabilized isomorphism along a finite projection homotopy

The polar-normalized standard intertwiner gives an actual finite
projection isomorphism between nearby time slices over a compact spatial
base. The set of parameters whose slice is isomorphic to a fixed slice
is clopen, hence all slices over a preconnected parameter space are
isomorphic without changing the finite matrix size.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace ProjectionFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- On the common invertibility neighborhood, two projection-family time
slices are actually isomorphic at the same finite matrix size. -/
def timeSlicePolarIsoOfMemTimeGood
    (P : ProjectionFamily (X × Y) (Fin n)) (t₀ t : Y)
    (ht : t ∈ P.timeGood t₀) :
    ProjectionIso (P.timeSlice t₀) (P.timeSlice t) := by
  let T : X → Matrix (Fin n) (Fin n) ℂ :=
    fun x => projectionIntertwiner (P (x, t₀)) (P (x, t))
  have hT : Continuous T :=
    (P.continuous_timeIntertwiner t₀).comp
      (continuous_id.prodMk continuous_const)
  have hdet (x : X) : IsUnit (T x).det := isUnit_iff_ne_zero.mpr (ht x)
  have hinter (x : X) : T x * (P.timeSlice t₀) x =
      (P.timeSlice t) x * T x :=
    projectionIntertwiner_mul (P (x, t₀)) (P (x, t))
      (P.isStarProjection (x, t₀)) (P.isStarProjection (x, t))
  exact (P.timeSlice t₀).polarIsoOfIntertwiner
    (P.timeSlice t) T hT hdet hinter

/-- All time slices of a continuous finite projection family over a
compact spatial base are actually isomorphic when the parameter space
is preconnected. No stable summand is introduced. -/
theorem timeSliceProjectionIso_of_preconnected [CompactSpace X]
    [PreconnectedSpace Y]
    (P : ProjectionFamily (X × Y) (Fin n)) (t₀ t₁ : Y) :
    Nonempty (ProjectionIso (P.timeSlice t₀) (P.timeSlice t₁)) := by
  let S : Set Y :=
    {t | Nonempty (ProjectionIso (P.timeSlice t₀) (P.timeSlice t))}
  have hopen : IsOpen S := by
    apply isOpen_iff_forall_mem_open.2
    intro t ht
    refine ⟨P.timeGood t, ?_, P.isOpen_timeGood t, P.self_mem_timeGood t⟩
    intro u hu
    obtain ⟨e⟩ := ht
    exact ⟨e.trans (P.timeSlicePolarIsoOfMemTimeGood t u hu)⟩
  have hcompl : IsOpen Sᶜ := by
    apply isOpen_iff_forall_mem_open.2
    intro t ht
    refine ⟨P.timeGood t, ?_, P.isOpen_timeGood t, P.self_mem_timeGood t⟩
    intro u hu hS
    obtain ⟨e⟩ := hS
    exact ht ⟨e.trans (P.timeSlicePolarIsoOfMemTimeGood t u hu).symm⟩
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hcompl, hopen⟩
  have hnonempty : S.Nonempty :=
    ⟨t₀, ⟨ProjectionIso.refl (P.timeSlice t₀)⟩⟩
  have huniv : S = Set.univ := hclopen.eq_univ hnonempty
  have ht₁ : t₁ ∈ S := by rw [huniv]; trivial
  exact ht₁

/-- The unit-interval form of unstabilized homotopy invariance for
finite projection families. -/
theorem timeSliceProjectionIso_zero_one [CompactSpace X]
    (P : ProjectionFamily (X × unitInterval) (Fin n)) :
    Nonempty (ProjectionIso (P.timeSlice 0) (P.timeSlice 1)) := by
  letI : PreconnectedSpace unitInterval :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact P.timeSliceProjectionIso_of_preconnected 0 1

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
