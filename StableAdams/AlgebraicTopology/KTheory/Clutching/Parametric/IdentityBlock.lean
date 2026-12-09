module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjection
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.EqualTransition
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSumFull
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.BlockDirectSum
public import StableAdams.Topology.Sphere.Hemisphere.EquatorCircle
import all StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames

@[expose] public section

set_option backward.privateInPublic true

/-!
# Constant full-block stabilization of a parametric clutch projection

A full-unitary family which is literally a block sum with an identity matrix
has an explicit clutch projection whose K₀ class differs by exactly the
constant full-family class. The comparison uses genuine hemisphere frames.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {m n : ℕ}

private def parametricLoopBlockFullUpperIso
    (U : C(X × CircleOne, UnitaryMatrices m)) (n : ℕ) :
    ProjectionIso
      (((parametricLoopSphereProjection U).blockDirectSum
        (fullFamily (X × SphereTwo) n)).pullback
          (parametricUpperInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  ((parametricLoopSphereUpperIso U).blockFull n).ofEq
    (by simp only [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback])
    (by simp only [fullFamily_pullback])

private def parametricLoopBlockFullLowerIso
    (U : C(X × CircleOne, UnitaryMatrices m)) (n : ℕ) :
    ProjectionIso
      (((parametricLoopSphereProjection U).blockDirectSum
        (fullFamily (X × SphereTwo) n)).pullback
          (parametricLowerInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ((parametricLoopSphereLowerIso U).blockFull n).ofEq
    (by simp only [ProjectionFamily.pullback_blockDirectSum, fullFamily_pullback])
    (by simp only [fullFamily_pullback])

private def parametricLoopUpperFullSliceIso
    (V : C(X × CircleOne, UnitaryMatrices (m + n))) :
    ProjectionIso
      ((parametricLoopSphereProjection V).pullback
        (parametricUpperInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  (parametricLoopSphereUpperIso V).ofEq rfl
    (by simp only [fullFamily_pullback])

private def parametricLoopLowerFullSliceIso
    (V : C(X × CircleOne, UnitaryMatrices (m + n))) :
    ProjectionIso
      ((parametricLoopSphereProjection V).pullback
        (parametricLowerInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  (parametricLoopSphereLowerIso V).ofEq rfl
    (by simp only [fullFamily_pullback])

/-- A full identity block in an actual parametric unitary transition adds
exactly the constant full-family class to the genuine clutch projection. -/
theorem parametricLoopSphereProjection_blockFull_toKZero
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices (m + n)))
    (hV : ∀ p : X × CircleOne,
      (V p).1 = blockSum (U p).1
        (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (parametricLoopSphereProjection V).toKZero =
      (parametricLoopSphereProjection U).toKZero +
        (fullFamily (X × SphereTwo) n).toKZero := by
  have h : ((parametricLoopSphereProjection U).blockDirectSum
      (fullFamily (X × SphereTwo) n)).toKZero =
      (parametricLoopSphereProjection V).toKZero := by
    apply ProjectionIso.toKZero_eq_of_equalParametricTransitions
      (fullFamily X (m + n))
      (parametricLoopBlockFullUpperIso U n)
      (parametricLoopBlockFullLowerIso U n)
      (parametricLoopUpperFullSliceIso V)
      (parametricLoopLowerFullSliceIso V)
    intro y
    change
      ((parametricLoopSphereLowerIso U).blockFull n).hom
          (y.1, equatorToLower y.2) *
        (((parametricLoopSphereUpperIso U).blockFull n).hom
          (y.1, equatorToUpper y.2))ᴴ =
      (parametricLoopSphereLowerIso V).hom (y.1, equatorToLower y.2) *
        ((parametricLoopSphereUpperIso V).hom
          (y.1, equatorToUpper y.2))ᴴ
    let u := circleEquatorHomeomorph.symm y.2
    have hy : circleToEquator u = y.2 :=
      circleEquatorHomeomorph.apply_symm_apply y.2
    rw [← hy]
    change
      ((parametricLoopSphereLowerIso U).blockFull n).hom (y.1, circleToLower u) *
        (((parametricLoopSphereUpperIso U).blockFull n).hom
          (y.1, circleToUpper u))ᴴ =
      (parametricLoopSphereLowerIso V).hom (y.1, circleToLower u) *
        ((parametricLoopSphereUpperIso V).hom (y.1, circleToUpper u))ᴴ
    rw [ProjectionIso.blockFull_hom, ProjectionIso.blockFull_hom,
      ProjectionIso.blockFullMatrix_mul_conjTranspose,
      parametricLoopSphereTransition U y.1 u,
      parametricLoopSphereTransition V y.1 u,
      hV (y.1, u)]
    simpa only [Matrix.star_eq_conjTranspose, star_one] using
      (star_blockSum (U (y.1, u)).1
        (1 : Matrix (Fin n) (Fin n) ℂ)).symm
  rw [ProjectionFamily.toKZero_blockDirectSum] at h
  exact h.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
