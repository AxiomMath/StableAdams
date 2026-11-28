module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.TargetComplement
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.ZeroPadded
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Full stabilized transition of an arbitrary parameterized sphere projection

The varying equator slice S becomes a full rank n slice after adding its
orthogonal complement. The explicit frame `[e,1-S]` changes the actual
corner transition into its checked full-unitary extension.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {n : ℕ}

/-- The chosen parameter slice of a finite product-sphere projection. -/
def parametricClutchSlice
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ProjectionFamily X (Fin n) :=
  Q.pullback (parametricEquatorSlice X z)

/-- Pull the orthogonal complement of the chosen slice over the sphere. -/
def parametricClutchSliceComplement
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ProjectionFamily (X × SphereTwo) (Fin n) :=
  (parametricClutchSlice Q z).complement.pullback
    (ProjectionFamily.parameterFirst (X := X) (Y := SphereTwo))

/-- Add that fixed complement to Q in the finite projection-cycle block
convention. -/
def parametricClutchStabilized
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ProjectionFamily (X × SphereTwo) (Fin (n + n)) :=
  Q.blockDirectSum (parametricClutchSliceComplement Q z)

omit [LocallyCompactSpace X] in
private theorem parametricClutchUpper_source_eq
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ((Q.pullback (parametricUpperInclusion X)).blockDirectSum
      (((parametricClutchSlice Q z).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))).complement)) =
      (parametricClutchStabilized Q z).pullback
        (parametricUpperInclusion X) := by
  apply ProjectionFamily.ext
  intro p
  simp [parametricClutchStabilized, parametricClutchSliceComplement,
    ProjectionFamily.blockDirectSum_apply, ProjectionFamily.complement_apply,
    ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
    parametricUpperInclusion]

omit [LocallyCompactSpace X] in
private theorem parametricClutchLower_source_eq
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    ((Q.pullback (parametricLowerInclusion X)).blockDirectSum
      (((parametricClutchSlice Q z).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))).complement)) =
      (parametricClutchStabilized Q z).pullback
        (parametricLowerInclusion X) := by
  apply ProjectionFamily.ext
  intro p
  simp [parametricClutchStabilized, parametricClutchSliceComplement,
    ProjectionFamily.blockDirectSum_apply, ProjectionFamily.complement_apply,
    ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
    parametricLowerInclusion]

/-- The upper normalized frame, after adjoining the chosen slice's
orthogonal complement, lands in a full rank n family. -/
def parametricClutchUpperFullFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchStabilized Q z).pullback
        (parametricUpperInclusion X))
      (fullFamily (X × Upper) n) :=
  (StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.adjoinTargetComplement f.upper).ofEq
    (parametricClutchUpper_source_eq Q z) rfl

/-- The lower normalized frame with the same full rank n target. -/
def parametricClutchLowerFullFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    ProjectionIso
      ((parametricClutchStabilized Q z).pullback
        (parametricLowerInclusion X))
      (fullFamily (X × Lower) n) :=
  (StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionIso.adjoinTargetComplement f.lower).ofEq
    (parametricClutchLower_source_eq Q z) rfl

private theorem parametricClutchUpperFullFrame_hom
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) (p : X × Upper) :
    (parametricClutchUpperFullFrame Q z f).hom p =
      complementFrameMatrix (f.upper.hom p) ((parametricClutchSlice Q z) p.1) := rfl

private theorem parametricClutchLowerFullFrame_hom
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) (p : X × Lower) :
    (parametricClutchLowerFullFrame Q z f).hom p =
      complementFrameMatrix (f.lower.hom p) ((parametricClutchSlice Q z) p.1) := rfl

/-- The checked full-unitary extension of Q's actual corner transition,
viewed as a jointly continuous unitary family on X times the literal
Euclidean equatorial circle. -/
def parametricClutchFullUnitary
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    C(X × CircleOne, UnitaryMatrices n) := by
  let T := (parametricEquatorTransition Q z f.upper f.lower).fullUnitaryMatrix
  refine ⟨fun p => ⟨T (p.1, circleToEquator p.2), ?_⟩, ?_⟩
  · exact (parametricEquatorTransition Q z f.upper f.lower).fullUnitaryMatrix_unitary
      (p.1, circleToEquator p.2)
  · apply Continuous.subtype_mk
    exact T.continuous.comp
      (continuous_fst.prodMk (circleToEquator.continuous.comp continuous_snd))

/-- At every point of the actual parameterized equator, the stabilized
change of the two arbitrary-Q frames is its full-unitary transition. -/
theorem parametricClutchFullFrames_transition
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) (p : X × Equator) :
    (parametricClutchLowerFullFrame Q z f).hom
        (parametricEquatorToLower X p) *
      ((parametricClutchUpperFullFrame Q z f).hom
        (parametricEquatorToUpper X p))ᴴ =
          (parametricEquatorTransition Q z f.upper f.lower).fullUnitaryMatrix p := by
  rw [parametricClutchLowerFullFrame_hom,
    parametricClutchUpperFullFrame_hom]
  change complementFrameMatrix (f.lower.hom (parametricEquatorToLower X p))
      ((parametricClutchSlice Q z) p.1) *
    (complementFrameMatrix (f.upper.hom (parametricEquatorToUpper X p))
      ((parametricClutchSlice Q z) p.1))ᴴ = _
  rw [complementFrameMatrix_mul_adjoint _ _ _
    ((parametricClutchSlice Q z).isStarProjection p.1)]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
