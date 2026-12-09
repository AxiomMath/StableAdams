module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
public import StableAdams.Analysis.Matrix.Projection.Intertwiner
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.TubeLemma
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.InvertibleIntertwiner
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Time slices of a finite projection family

For a family over a product `X × Y`, the standard intertwiner between its
slices at two parameters has nonzero determinant for all spatial points on an
open neighborhood of the first parameter when `X` is compact.  On that
neighborhood the two slice families have the same projection-cycle K₀ class.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix

namespace ProjectionFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The projection family at one parameter of a product family. -/
def timeSlice (P : ProjectionFamily (X × Y) (Fin n)) (t : Y) :
    ProjectionFamily X (Fin n) where
  toFun x := P (x, t)
  continuous_toFun := P.continuous.comp (continuous_id.prodMk continuous_const)
  isProjection x := P.isStarProjection (x, t)

@[simp]
theorem timeSlice_apply (P : ProjectionFamily (X × Y) (Fin n)) (t : Y) (x : X) :
    P.timeSlice t x = P (x, t) := rfl

/-- Continuity of the standard intertwiner between one fixed time slice and
the full family. -/
theorem continuous_timeIntertwiner (P : ProjectionFamily (X × Y) (Fin n)) (t₀ : Y) :
    Continuous (fun z : X × Y => projectionIntertwiner (P (z.1, t₀)) (P z)) := by
  have hbase : Continuous (fun z : X × Y => P (z.1, t₀)) :=
    P.continuous.comp (continuous_fst.prodMk continuous_const)
  dsimp only [projectionIntertwiner]
  exact (P.continuous.matrix_mul hbase).add
    ((continuous_const.sub P.continuous).matrix_mul
      (continuous_const.sub hbase))

/-- Parameters for which the standard intertwiner is invertible at every
spatial point. -/
def timeGood (P : ProjectionFamily (X × Y) (Fin n)) (t₀ : Y) : Set Y :=
  {t | ∀ x : X, (projectionIntertwiner (P (x, t₀)) (P (x, t))).det ≠ 0}

/-- Compactness of the spatial base makes the common determinant condition
open in the time parameter. -/
theorem isOpen_timeGood [CompactSpace X]
    (P : ProjectionFamily (X × Y) (Fin n)) (t₀ : Y) :
    IsOpen (P.timeGood t₀) := by
  have hF : Continuous (fun z : X × Y =>
      (projectionIntertwiner (P (z.1, t₀)) (P z)).det) :=
    (P.continuous_timeIntertwiner t₀).matrix_det
  exact isOpen_forall_ne_zero_of_compact _ hF

/-- Each parameter lies in its own good neighborhood. -/
theorem self_mem_timeGood (P : ProjectionFamily (X × Y) (Fin n)) (t₀ : Y) :
    t₀ ∈ P.timeGood t₀ := by
  intro x
  rw [projectionIntertwiner_self _ (P.isStarProjection (x, t₀)), Matrix.det_one]
  exact one_ne_zero

/-- Time slices at parameters in the common invertibility neighborhood have
equal actual projection-cycle K₀ classes. -/
theorem toKZero_timeSlice_eq_of_mem_timeGood
    (P : ProjectionFamily (X × Y) (Fin n)) (t₀ t : Y)
    (ht : t ∈ P.timeGood t₀) :
    (P.timeSlice t₀).toKZero = (P.timeSlice t).toKZero := by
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
  exact (P.timeSlice t₀).toKZero_eq_of_invertibleIntertwiner
    (P.timeSlice t) T hT hdet hinter

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
