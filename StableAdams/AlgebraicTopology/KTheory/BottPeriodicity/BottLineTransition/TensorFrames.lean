module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchoredLineFrames
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.Tensor
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite parameterized Bott tensor frames

Tensor an arbitrary finite projection family with the explicit Bott line
frames at complex equator coordinate one. This gives actual hemisphere
isomorphisms of the positive projection term in the literal external Bott
product, with the target equal to its common equator slice.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The positive finite projection term in external Bott multiplication. -/
def positiveBottTensorFamily (P : ProjectionFamily X (Fin n)) :
    ProjectionFamily (X × SphereTwo) (Fin (n * 2)) :=
  (P.pullback (first X)).tensor (bottProjection.pullback (second X))

/-- Projection to the upper hemisphere factor. -/
def upperParameterSecond (X : Type*) [TopologicalSpace X] :
    C(X × Upper, Upper) := ⟨Prod.snd, continuous_snd⟩

/-- Projection to the lower hemisphere factor. -/
def lowerParameterSecond (X : Type*) [TopologicalSpace X] :
    C(X × Lower, Lower) := ⟨Prod.snd, continuous_snd⟩

/-- Tensor the identity on P with the anchored upper Bott line frame. -/
def positiveBottTensorUpperIso (P : ProjectionFamily X (Fin n)) :
    ProjectionIso
      ((positiveBottTensorFamily P).pullback (parametricUpperInclusion X))
      (((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) := by
  let R := P.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Upper))
  let S := (bottProjection.pullback upperInclusion).pullback (upperParameterSecond X)
  let T := (bottProjection.pullback (positiveBottAnchorConstant Upper)).pullback
    (upperParameterSecond X)
  let e : ProjectionIso (R.tensor S) (R.tensor T) :=
    (ProjectionIso.refl R).tensorFin
      (positiveBottUpperAnchorIso.pullback (upperParameterSecond X))
  have hsource : R.tensor S =
      (positiveBottTensorFamily P).pullback (parametricUpperInclusion X) := by
    apply ProjectionFamily.ext
    intro p
    rfl
  have htarget : R.tensor T =
      ((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Upper)) := by
    apply ProjectionFamily.ext
    intro p
    rfl
  simpa only [hsource, htarget] using e

/-- The explicit matrix of the upper tensor frame. -/
theorem positiveBottTensorUpperIso_hom (P : ProjectionFamily X (Fin n))
    (p : X × Upper) :
    (positiveBottTensorUpperIso P).hom p =
      tensorMatrix (P p.1) (positiveBottUpperAnchorIso.hom p.2) := by
  rfl

/-- Tensor the identity on P with the anchored lower Bott line frame. -/
def positiveBottTensorLowerIso (P : ProjectionFamily X (Fin n)) :
    ProjectionIso
      ((positiveBottTensorFamily P).pullback (parametricLowerInclusion X))
      (((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) := by
  let R := P.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Lower))
  let S := (bottProjection.pullback lowerInclusion).pullback (lowerParameterSecond X)
  let T := (bottProjection.pullback (positiveBottAnchorConstant Lower)).pullback
    (lowerParameterSecond X)
  let e : ProjectionIso (R.tensor S) (R.tensor T) :=
    (ProjectionIso.refl R).tensorFin
      (positiveBottLowerAnchorIso.pullback (lowerParameterSecond X))
  have hsource : R.tensor S =
      (positiveBottTensorFamily P).pullback (parametricLowerInclusion X) := by
    apply ProjectionFamily.ext
    intro p
    rfl
  have htarget : R.tensor T =
      ((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Lower)) := by
    apply ProjectionFamily.ext
    intro p
    rfl
  simpa only [hsource, htarget] using e

/-- The explicit matrix of the lower tensor frame. -/
theorem positiveBottTensorLowerIso_hom (P : ProjectionFamily X (Fin n))
    (p : X × Lower) :
    (positiveBottTensorLowerIso P).hom p =
      tensorMatrix (P p.1) (positiveBottLowerAnchorIso.hom p.2) := by
  rfl


/-- The upper tensor frame is normalized at the positive Bott anchor. -/
theorem positiveBottTensorUpperIso_basepoint (P : ProjectionFamily X (Fin n))
    (x : X) :
    (positiveBottTensorUpperIso P).hom
        (x, equatorToUpper positiveBottAnchor) =
      ((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)) x := by
  rw [positiveBottTensorUpperIso_hom, positiveBottUpperAnchorIso_basepoint,
    tensorMatrix_eq_kron]
  rfl

/-- The lower tensor frame has the same identity value at the anchor. -/
theorem positiveBottTensorLowerIso_basepoint (P : ProjectionFamily X (Fin n))
    (x : X) :
    (positiveBottTensorLowerIso P).hom
        (x, equatorToLower positiveBottAnchor) =
      ((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)) x := by
  rw [positiveBottTensorLowerIso_hom, positiveBottLowerAnchorIso_basepoint,
    tensorMatrix_eq_kron]
  rfl

/-- Explicit normalized hemisphere frames of the positive external Bott term. -/
def positiveBottTensorFrames (P : ProjectionFamily X (Fin n)) :
    NormalizedParametricFrames (positiveBottTensorFamily P)
      positiveBottAnchor where
  upper := positiveBottTensorUpperIso P
  lower := positiveBottTensorLowerIso P
  upper_basepoint := positiveBottTensorUpperIso_basepoint P
  lower_basepoint := positiveBottTensorLowerIso_basepoint P

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
