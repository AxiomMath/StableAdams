module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ComplementStabilization
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.EqualTransition
public import StableAdams.Tactic.Extensions
import all StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames

@[expose] public section

set_option backward.privateInPublic true

/-!
# Complement-stabilized reconstruction from an actual transition

For a finite projection Q on X times the literal two-sphere, normalize its
two hemisphere frames at one equator point. Adjoining the complement of the
common parameter slice turns their change of frame into a full unitary loop.
The parametric loop projection has exactly that same full transition, so the
checked exact-transition gluing theorem identifies their genuine K₀ classes.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {n : ℕ}

/-- The literal parametric clutch projection for the actual full transition
of Q's two normalized hemisphere frames. The input is adjointed to respect
the checked lower-times-upper-adjoint orientation. -/
def parametricClutchModel
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionFamily (X × SphereTwo) (Fin (n + n)) :=
  parametricLoopSphereProjection
    (parametricUnitaryAdjointLoop (parametricClutchFullUnitary Q z f))

private def parametricClutchUpperSliceFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchStabilized Q z).pullback (parametricUpperInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  (parametricClutchUpperFullFrame Q z f).ofEq rfl
    (fullFamily_pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Upper)) n).symm

private def parametricClutchLowerSliceFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchStabilized Q z).pullback (parametricLowerInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  (parametricClutchLowerFullFrame Q z f).ofEq rfl
    (fullFamily_pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Lower)) n).symm

private def parametricClutchModelUpperSliceFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchModel Q z f).pullback (parametricUpperInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  (parametricLoopSphereUpperIso
    (parametricUnitaryAdjointLoop (parametricClutchFullUnitary Q z f))).ofEq
      rfl
      (fullFamily_pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper)) n).symm

private def parametricClutchModelLowerSliceFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchModel Q z f).pullback (parametricLowerInclusion X))
      ((fullFamily X n).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  (parametricLoopSphereLowerIso
    (parametricUnitaryAdjointLoop (parametricClutchFullUnitary Q z f))).ofEq
      rfl
      (fullFamily_pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)) n).symm

/-- The complement-stabilized arbitrary projection and its explicit
parametric clutch model have equal actual transitions on X times the entire
equator, with no spectral-index inference. -/
theorem parametricClutchStabilized_transition_eq_model
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) (p : X × Equator) :
    (parametricClutchLowerSliceFrame Q z f).hom
        (parametricEquatorToLower X p) *
      ((parametricClutchUpperSliceFrame Q z f).hom
        (parametricEquatorToUpper X p))ᴴ =
    (parametricClutchModelLowerSliceFrame Q z f).hom
        (parametricEquatorToLower X p) *
      ((parametricClutchModelUpperSliceFrame Q z f).hom
        (parametricEquatorToUpper X p))ᴴ := by
  change (parametricClutchLowerFullFrame Q z f).hom
        (parametricEquatorToLower X p) *
      ((parametricClutchUpperFullFrame Q z f).hom
        (parametricEquatorToUpper X p))ᴴ =
    (parametricLoopSphereLowerIso
      (parametricUnitaryAdjointLoop (parametricClutchFullUnitary Q z f))).hom
        (parametricEquatorToLower X p) *
      ((parametricLoopSphereUpperIso
        (parametricUnitaryAdjointLoop (parametricClutchFullUnitary Q z f))).hom
          (parametricEquatorToUpper X p))ᴴ
  rcases p with ⟨x, y⟩
  let u := circleEquatorHomeomorph.symm y
  have hy : circleToEquator u = y := circleEquatorHomeomorph.apply_symm_apply y
  rw [← hy]
  calc
    _ = (parametricEquatorTransition Q z f.upper f.lower).fullUnitaryMatrix
          (x, circleToEquator u) :=
      parametricClutchFullFrames_transition Q z f (x, circleToEquator u)
    _ = (parametricClutchFullUnitary Q z f (x, u)).1 := rfl
    _ = _ :=
      (parametricLoopSphereTransition_realizes
        (parametricClutchFullUnitary Q z f) x u).symm

/-- An arbitrary finite projection on `X × SphereTwo`, after adding the
complement of one parameter slice, is K₀-equal to the explicit projection
clutched by its full finite unitary transition. -/
theorem parametricClutchStabilized_toKZero_eq_model
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    (parametricClutchStabilized Q z).toKZero =
      (parametricClutchModel Q z f).toKZero := by
  exact ProjectionIso.toKZero_eq_of_equalParametricTransitions
    (fullFamily X n)
    (parametricClutchUpperSliceFrame Q z f)
    (parametricClutchLowerSliceFrame Q z f)
    (parametricClutchModelUpperSliceFrame Q z f)
    (parametricClutchModelLowerSliceFrame Q z f)
    (parametricClutchStabilized_transition_eq_model Q z f)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
