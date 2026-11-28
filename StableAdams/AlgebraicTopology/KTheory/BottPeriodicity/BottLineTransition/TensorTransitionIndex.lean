module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.PositiveLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorTransition
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.K0.Space.TrivialLineClass
import StableAdams.AlgebraicTopology.KTheory.K0.Product.RingLaws
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Spectral index of the actual positive external Bott projection

The explicit tensor frames identify the actual hemisphere transition of
P tensor the literal Bott line with the corrected positive elementary
loop of the equator-slice projection. Its source isomorphism has the
same K₀ class as P. This finite-family comparison is a prerequisite
for Bott inverse laws; no K₀ cycle descent is claimed here.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The transition is exactly the positive elementary Laurent loop of
its genuine common equator-slice projection family. -/
theorem positiveBottTensorFullTransition_eq_positiveProjectionLoop
    (P : ProjectionFamily X (Fin n)) :
    parametricFullTransitionMatrix (positiveBottTensorFamily P)
        positiveBottAnchor (positiveBottTensorUpperIso P)
        (positiveBottTensorLowerIso P) =
      matrixLaurentEval X (positiveProjectionLaurentCoefficients X
        ((positiveBottTensorFamily P).pullback
          (parametricEquatorSlice X positiveBottAnchor))) := by
  let R := (positiveBottTensorFamily P).pullback
    (parametricEquatorSlice X positiveBottAnchor)
  apply ContinuousMap.ext
  intro p
  calc
    _ = (p.2 : ℂ) • R p.1 + (1 - R p.1) :=
      positiveBottTensorFullTransition_apply P p.1 p.2
    _ = matrixLaurentEval X (positiveProjectionLaurentCoefficients X R) p :=
      (positiveProjectionLaurentCoefficients_eval X R p).symm

/-- The slice projection P tensor the fixed Bott anchor line has genuine
projection-cycle class [P]. -/
theorem positiveBottTensorSlice_toKZero
    (P : ProjectionFamily X (Fin n)) :
    ((positiveBottTensorFamily P).pullback
      (parametricEquatorSlice X positiveBottAnchor)).toKZero = P.toKZero := by
  let B := bottProjection.pullback (positiveBottAnchorConstant X)
  have hslice :
      (positiveBottTensorFamily P).pullback
          (parametricEquatorSlice X positiveBottAnchor) = P.tensor B := by
    apply ProjectionFamily.ext
    intro x
    rfl
  have hfull : fullFamily X 1 = ProjectionFamily.trivial X (Fin 1) := by
    apply ProjectionFamily.ext
    intro x
    rw [fullFamily_apply]
    rfl
  have hB : B.toKZero = KZero.unitClass C(X, ℂ) := by
    calc
      B.toKZero = (fullFamily X 1).toKZero :=
        (positiveBottAnchorRowIso X).toKZero_eq
      _ = (ProjectionFamily.trivial X (Fin 1)).toKZero := by rw [hfull]
      _ = KZero.unitClass C(X, ℂ) := trivialLine_toKZero_eq_unit_general X
  calc
    ((positiveBottTensorFamily P).pullback
      (parametricEquatorSlice X positiveBottAnchor)).toKZero =
        (P.tensor B).toKZero := by rw [hslice]
    _ = KZeroSpace.product X P.toKZero B.toKZero :=
      ProjectionFamily.toKZero_tensor P B
    _ = KZeroSpace.product X P.toKZero (KZero.unitClass C(X, ℂ)) := by rw [hB]
    _ = P.toKZero := KZeroSpace.product_unitClass_right X P.toKZero

private theorem matrixLoopSpectralIndex_congr {m : ℕ}
    [T35Space X] [CompactSpace X]
    (F G : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The canonical finite-projection transition index of P tensor the
actual Bott line is the negative of [P]. -/
theorem positiveBottTensor_canonicalIndex_eq_neg
    [T35Space X] [CompactSpace X]
    (P : ProjectionFamily X (Fin n)) :
    canonicalParametricTransitionIndex (positiveBottTensorFamily P)
      positiveBottAnchor = -P.toKZero := by
  let Q := positiveBottTensorFamily P
  let R := Q.pullback (parametricEquatorSlice X positiveBottAnchor)
  let e := positiveBottTensorFrames P
  have hframe :
      canonicalParametricTransitionIndex Q positiveBottAnchor =
        parametricTransitionSpectralIndex Q positiveBottAnchor e.upper e.lower :=
    canonicalParametricTransitionIndex_eq Q positiveBottAnchor e
  have hloop :
      parametricFullTransitionMatrix Q positiveBottAnchor e.upper e.lower =
        matrixLaurentEval X (positiveProjectionLaurentCoefficients X R) :=
    positiveBottTensorFullTransition_eq_positiveProjectionLoop P
  calc
    canonicalParametricTransitionIndex Q positiveBottAnchor =
        parametricTransitionSpectralIndex Q positiveBottAnchor e.upper e.lower := hframe
    _ = matrixLoopSpectralIndex X
          (parametricFullTransitionMatrix Q positiveBottAnchor e.upper e.lower)
          (parametricFullTransitionMatrix_isUnit Q positiveBottAnchor e.upper e.lower) := rfl
    _ = matrixLoopSpectralIndex X
          (matrixLaurentEval X (positiveProjectionLaurentCoefficients X R))
          (positiveProjectionLaurentCoefficients_unit X R) :=
      matrixLoopSpectralIndex_congr
        (parametricFullTransitionMatrix Q positiveBottAnchor e.upper e.lower)
        (matrixLaurentEval X (positiveProjectionLaurentCoefficients X R))
        (parametricFullTransitionMatrix_isUnit Q positiveBottAnchor e.upper e.lower)
        (positiveProjectionLaurentCoefficients_unit X R) hloop
    _ = -R.toKZero := positiveProjectionLoop_spectralIndex X R
    _ = -P.toKZero := by rw [positiveBottTensorSlice_toKZero P]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
