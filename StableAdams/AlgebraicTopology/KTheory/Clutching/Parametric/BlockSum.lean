module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.EqualTransition
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.BlockSum
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.IdentityBlock
import all StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames

@[expose] public section

set_option backward.privateInPublic true

/-!
# Block sums of genuine parametric unitary clutch loops

The rotation clutch projection of a block diagonal finite unitary loop has the
sum of the two component projection-cycle K₀ classes.  The proof compares the
actual upper and lower hemisphere frames and their literal equator transitions.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {m n : ℕ}

/-- The actual block diagonal of two continuous finite unitary loops. -/
def parametricUnitaryBlockLoop
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) :
    C(X × CircleOne, UnitaryMatrices (m + n)) := by
  refine ⟨fun p => ⟨blockSum (U p).1 (V p).1, ?_⟩, ?_⟩
  · constructor
    · rw [show (blockSum (U p).1 (V p).1)ᴴ =
        blockSum (U p).1ᴴ (V p).1ᴴ by
          simpa only [Matrix.star_eq_conjTranspose] using
            (star_blockSum (U p).1 (V p).1)]
      rw [blockSum_mul_blockSum, (U p).2.1, (V p).2.1, blockSum_one]
    · rw [show (blockSum (U p).1 (V p).1)ᴴ =
        blockSum (U p).1ᴴ (V p).1ᴴ by
          simpa only [Matrix.star_eq_conjTranspose] using
            (star_blockSum (U p).1 (V p).1)]
      rw [blockSum_mul_blockSum, (U p).2.2, (V p).2.2, blockSum_one]
  · apply Continuous.subtype_mk
    have hU : Continuous (fun p : X × CircleOne => (U p).1) :=
      continuous_subtype_val.comp U.continuous
    have hV : Continuous (fun p : X × CircleOne => (V p).1) :=
      continuous_subtype_val.comp V.continuous
    change Continuous (fun p : X × CircleOne => blockSum (U p).1 (V p).1)
    exact (hU.matrix_fromBlocks continuous_const continuous_const hV).matrix_reindex
      finSumFinEquiv finSumFinEquiv

omit [LocallyCompactSpace X] in
@[simp] theorem parametricUnitaryBlockLoop_apply
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) (p : X × CircleOne) :
    (parametricUnitaryBlockLoop U V p).1 = blockSum (U p).1 (V p).1 := rfl

private def parametricLoopBlockUpperIso
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) :
    ProjectionIso
      (((parametricLoopSphereProjection U).blockDirectSum
        (parametricLoopSphereProjection V)).pullback (parametricUpperInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  ((parametricLoopSphereUpperIso U).blockDirectSum
    (parametricLoopSphereUpperIso V)).ofEq
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
      (by simp only [fullFamily_pullback, fullFamily_blockDirectSum])

private def parametricLoopBlockLowerIso
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) :
    ProjectionIso
      (((parametricLoopSphereProjection U).blockDirectSum
        (parametricLoopSphereProjection V)).pullback (parametricLowerInclusion X))
      ((fullFamily X (m + n)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ((parametricLoopSphereLowerIso U).blockDirectSum
    (parametricLoopSphereLowerIso V)).ofEq
      (by simp only [ProjectionFamily.pullback_blockDirectSum])
      (by simp only [fullFamily_pullback, fullFamily_blockDirectSum])


private theorem blockRectMatrix_mul_conjTranspose
    {r m s n : ℕ} (A B : Matrix (Fin r) (Fin m) ℂ)
    (C D : Matrix (Fin s) (Fin n) ℂ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A 0 0 C) *
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B 0 0 D))ᴴ =
      blockSum (A * Bᴴ) (C * Dᴴ) := by
  simp [blockSum, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]

/-- A literal unitary block sum gives the sum of the two genuine parametric
hemisphere-clutch projection classes. -/
theorem parametricLoopSphereProjection_blockSum_toKZero
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) :
    (parametricLoopSphereProjection (parametricUnitaryBlockLoop U V)).toKZero =
      (parametricLoopSphereProjection U).toKZero +
        (parametricLoopSphereProjection V).toKZero := by
  have h : ((parametricLoopSphereProjection U).blockDirectSum
      (parametricLoopSphereProjection V)).toKZero =
      (parametricLoopSphereProjection (parametricUnitaryBlockLoop U V)).toKZero := by
    apply ProjectionIso.toKZero_eq_of_equalParametricTransitions
      (fullFamily X (m + n))
      (parametricLoopBlockUpperIso U V) (parametricLoopBlockLowerIso U V)
      ((parametricLoopSphereUpperIso (parametricUnitaryBlockLoop U V)).ofEq rfl
        (by simp only [fullFamily_pullback]))
      ((parametricLoopSphereLowerIso (parametricUnitaryBlockLoop U V)).ofEq rfl
        (by simp only [fullFamily_pullback]))
    intro y
    let u := circleEquatorHomeomorph.symm y.2
    have hy : circleToEquator u = y.2 :=
      circleEquatorHomeomorph.apply_symm_apply y.2
    change
      (parametricLoopBlockLowerIso U V).hom (y.1, equatorToLower y.2) *
        ((parametricLoopBlockUpperIso U V).hom (y.1, equatorToUpper y.2))ᴴ =
      ((parametricLoopSphereLowerIso (parametricUnitaryBlockLoop U V)).ofEq rfl
        (by simp only [fullFamily_pullback])).hom (y.1, equatorToLower y.2) *
        (((parametricLoopSphereUpperIso (parametricUnitaryBlockLoop U V)).ofEq rfl
          (by simp only [fullFamily_pullback])).hom (y.1, equatorToUpper y.2))ᴴ
    rw [← hy]
    change
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          ((parametricLoopSphereLowerIso U).hom (y.1, circleToLower u)) 0 0
          ((parametricLoopSphereLowerIso V).hom (y.1, circleToLower u))) *
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks
            ((parametricLoopSphereUpperIso U).hom (y.1, circleToUpper u)) 0 0
            ((parametricLoopSphereUpperIso V).hom (y.1, circleToUpper u))))ᴴ =
      (parametricLoopSphereLowerIso (parametricUnitaryBlockLoop U V)).hom
          (y.1, circleToLower u) *
        ((parametricLoopSphereUpperIso (parametricUnitaryBlockLoop U V)).hom
          (y.1, circleToUpper u))ᴴ
    rw [blockRectMatrix_mul_conjTranspose]
    rw [parametricLoopSphereTransition U y.1 u,
      parametricLoopSphereTransition V y.1 u,
      parametricLoopSphereTransition (parametricUnitaryBlockLoop U V) y.1 u,
      parametricUnitaryBlockLoop_apply]
    simpa only [Matrix.star_eq_conjTranspose] using
      (star_blockSum (U (y.1, u)).1 (V (y.1, u)).1).symm
  rw [ProjectionFamily.toKZero_blockDirectSum] at h
  exact h.symm

/-- Block-sum additivity also holds for the adjointed transition convention
used by the spectral-index comparison. -/
theorem parametricLoopSphereProjection_adjoint_blockSum_toKZero
    (U : C(X × CircleOne, UnitaryMatrices m))
    (V : C(X × CircleOne, UnitaryMatrices n)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (parametricUnitaryBlockLoop U V))).toKZero =
      (parametricLoopSphereProjection (parametricUnitaryAdjointLoop U)).toKZero +
        (parametricLoopSphereProjection (parametricUnitaryAdjointLoop V)).toKZero := by
  have heq : parametricUnitaryAdjointLoop (parametricUnitaryBlockLoop U V) =
      parametricUnitaryBlockLoop (parametricUnitaryAdjointLoop U)
        (parametricUnitaryAdjointLoop V) := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change (blockSum (U p).1 (V p).1)ᴴ =
      blockSum (U p).1ᴴ (V p).1ᴴ
    simpa only [Matrix.star_eq_conjTranspose] using
      (star_blockSum (U p).1 (V p).1)
  rw [heq]
  exact parametricLoopSphereProjection_blockSum_toKZero
    (parametricUnitaryAdjointLoop U) (parametricUnitaryAdjointLoop V)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
