module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.FrameTransport
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.Gauge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rectangular relation between transitions of isomorphic projection families

An isomorphism of finite projection families over the literal sphere changes
normalized hemisphere frames by its restriction over the sphere and by its
constant equator-slice restriction. The relative transition is sandwiched by
the latter rectangular partial isometry.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

/-- Restrict a global rectangular projection isomorphism to the equator. -/
def parametricEquatorRestrictionIso (e : ProjectionIso P Q) :
    ProjectionIso (parametricEquatorRestriction P)
      (parametricEquatorRestriction Q) :=
  e.pullback (parametricEquatorInclusion X)

/-- Restrict a global rectangular projection isomorphism to the selected
parameter slice and hold it constant along the equator. -/
def parametricEquatorSliceIso (e : ProjectionIso P Q) (z : Equator) :
    ProjectionIso (parametricEquatorSliceRestriction P z)
      (parametricEquatorSliceRestriction Q z) :=
  (e.pullback (parametricEquatorSlice X z)).pullback
    (ProjectionFamily.parameterFirst (X := X) (Y := Equator))

/-- The transported upper frame is the old frame between the rectangular
equator and slice restrictions. -/
theorem upperEquatorFrame_transport_hom
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (y : X × Equator) :
    (upperEquatorFrame Q z (fP.transport e z).upper).hom y =
      (parametricEquatorSliceIso e z).hom y *
        ((upperEquatorFrame P z fP.upper).hom y *
          ((parametricEquatorRestrictionIso e).hom y)ᴴ) := by
  rfl

/-- The transported lower frame has the same rectangular source and target
factors as the transported upper frame. -/
theorem lowerEquatorFrame_transport_hom
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (y : X × Equator) :
    (lowerEquatorFrame Q z (fP.transport e z).lower).hom y =
      (parametricEquatorSliceIso e z).hom y *
        ((lowerEquatorFrame P z fP.lower).hom y *
          ((parametricEquatorRestrictionIso e).hom y)ᴴ) := by
  rfl

/-- The relative transition of the transported target frames is the
rectangular sandwich of the original transition by the common slice
isomorphism. -/
theorem parametricEquatorTransition_transport_hom
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (y : X × Equator) :
    (parametricEquatorTransition Q z
      (fP.transport e z).upper (fP.transport e z).lower).hom y =
      (parametricEquatorSliceIso e z).hom y *
        (parametricEquatorTransition P z fP.upper fP.lower).hom y *
          ((parametricEquatorSliceIso e z).hom y)ᴴ := by
  let S := (parametricEquatorSliceIso e z).hom y
  let E := (parametricEquatorRestrictionIso e).hom y
  let U := (upperEquatorFrame P z fP.upper).hom y
  let L := (lowerEquatorFrame P z fP.lower).hom y
  have hE : Eᴴ * E = parametricEquatorRestriction P y :=
    (parametricEquatorRestrictionIso e).adjoint_mul y
  have hL : L * parametricEquatorRestriction P y = L :=
    (lowerEquatorFrame P z fP.lower).hom_mul_source y
  change (lowerEquatorFrame Q z (fP.transport e z).lower).hom y *
      ((upperEquatorFrame Q z (fP.transport e z).upper).hom y)ᴴ =
    S * (L * Uᴴ) * Sᴴ
  rw [lowerEquatorFrame_transport_hom, upperEquatorFrame_transport_hom]
  change (S * (L * Eᴴ)) * (S * (U * Eᴴ))ᴴ = S * (L * Uᴴ) * Sᴴ
  calc
    (S * (L * Eᴴ)) * (S * (U * Eᴴ))ᴴ =
        S * (L * (Eᴴ * E)) * Uᴴ * Sᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    _ = S * (L * parametricEquatorRestriction P y) * Uᴴ * Sᴴ := by
      rw [hE]
    _ = S * (L * Uᴴ) * Sᴴ := by
      rw [hL]
      simp only [Matrix.mul_assoc]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
