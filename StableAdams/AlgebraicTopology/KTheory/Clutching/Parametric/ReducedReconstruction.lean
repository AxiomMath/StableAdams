module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Reconstruction
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ProjectionRepresentative
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Reduced K₀ class of an arbitrary parametric clutch projection

The complement-stabilized gluing equality cancels the same complementary
slice on both sides. Thus the class of an arbitrary finite product-sphere
projection, relative to its pulled-back slice, equals the class of its
explicit full-loop clutch projection relative to the full trivial family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {n : ℕ}

/-- The chosen projection slice held constant along SphereTwo. -/
def parametricClutchSlicePullback
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ProjectionFamily (X × SphereTwo) (Fin n) :=
  (parametricClutchSlice Q z).pullback
    (ProjectionFamily.parameterFirst (X := X) (Y := SphereTwo))

omit [LocallyCompactSpace X] in
private theorem parametricClutchSliceComplement_eq
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    parametricClutchSliceComplement Q z =
      (parametricClutchSlicePullback Q z).complement := by
  apply ProjectionFamily.ext
  intro p
  rfl

/-- Every finite projection on X times the literal two-sphere has an
explicit full-loop clutch representative after subtracting its constant
parameter slice. This is an equality in the actual projection-cycle K₀ group. -/
theorem parametricClutchReducedKZero_eq_model
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    Q.toKZero -
      KZeroSpace.map
        (ProjectionFamily.parameterFirst (X := X) (Y := SphereTwo))
        (parametricClutchSlice Q z).toKZero =
      (parametricClutchModel Q z f).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero := by
  let S := parametricClutchSlicePullback Q z
  let C := parametricClutchSliceComplement Q z
  have hC : C = S.complement := parametricClutchSliceComplement_eq Q z
  have hR : Q.toKZero + C.toKZero =
      (parametricClutchModel Q z f).toKZero := by
    have h := parametricClutchStabilized_toKZero_eq_model Q z f
    change (Q.blockDirectSum C).toKZero =
      (parametricClutchModel Q z f).toKZero at h
    rw [ProjectionFamily.toKZero_blockDirectSum] at h
    exact h
  have hFull : S.toKZero + C.toKZero =
      (fullFamily (X × SphereTwo) n).toKZero := by
    rw [hC]
    exact ProjectionFamily.toKZero_add_complement_eq_full S
  have hS : S.toKZero =
      KZeroSpace.map
        (ProjectionFamily.parameterFirst (X := X) (Y := SphereTwo))
        (parametricClutchSlice Q z).toKZero :=
    ProjectionFamily.toKZero_pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := SphereTwo))
      (parametricClutchSlice Q z)
  rw [← hS]
  calc
    Q.toKZero - S.toKZero =
        (Q.toKZero + C.toKZero) - (S.toKZero + C.toKZero) := by abel
    _ = (parametricClutchModel Q z f).toKZero -
          (fullFamily (X × SphereTwo) n).toKZero := by rw [hR, hFull]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
