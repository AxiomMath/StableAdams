module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorFrames
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ComplementStabilization
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.ProjectionFormula
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorTransition
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.TensorTransitionIndex
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ReducedReconstruction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive Bott elementary loop has the genuine external-product clutch class

The normalized upper and lower frames of the positive Bott tensor family have
transition `z R + (1 - R)` on its actual anchor slice `R`. The parametric loop
projection uses the adjoint of this unitary to realize that transition with the
checked lower-times-upper-adjoint orientation. The resulting class, relative to
the full trivial family, is precisely multiplication by the reduced Bott class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {n : ℕ}

/-- The actual positive elementary unitary loop from the normalized Bott
hemisphere frames. Its coefficient projection is the genuine anchor slice of
`P` tensored with the literal Bott line. -/
def positiveBottElementaryUnitaryLoop (P : ProjectionFamily X (Fin n)) :
    C(X × CircleOne, UnitaryMatrices (n * 2)) :=
  parametricClutchFullUnitary (positiveBottTensorFamily P)
    positiveBottAnchor (positiveBottTensorFrames P)

omit [LocallyCompactSpace X] in
/-- The unitary loop is pointwise the positive projection loop on the actual
anchor slice, with the complex equator coordinate oriented as in the explicit
Bott frames. -/
theorem positiveBottElementaryUnitaryLoop_apply
    (P : ProjectionFamily X (Fin n)) (x : X) (u : CircleOne) :
    (positiveBottElementaryUnitaryLoop P (x, u)).1 =
      ((complexCircleToCircleOne.symm u : Circle) : ℂ) •
        ((positiveBottTensorFamily P).pullback
          (parametricEquatorSlice X positiveBottAnchor)) x +
      (1 - ((positiveBottTensorFamily P).pullback
        (parametricEquatorSlice X positiveBottAnchor)) x) := by
  let w : Circle := complexCircleToCircleOne.symm u
  have hw : complexCircleToCircleOne w = u :=
    complexCircleToCircleOne.apply_symm_apply u
  have h := positiveBottTensorFullTransition_apply P x w
  simpa [positiveBottElementaryUnitaryLoop, parametricClutchFullUnitary,
    parametricFullTransitionMatrix, parametricComplexCircleToEquator,
    positiveBottTensorFrames, w, hw] using h

/-- The actual finite projection clutched from the positive elementary loop
represents external Bott multiplication after subtracting its full trivial
rank-`2n` family. The subtraction is essential: omitting it changes the rank. -/
theorem positiveBottElementaryLoopClutch_reducedKZero
    (P : ProjectionFamily X (Fin n)) :
    (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (positiveBottElementaryUnitaryLoop P))).toKZero -
      (fullFamily (X × SphereTwo) (n * 2)).toKZero =
    bottExternalTransform X P.toKZero := by
  have h := parametricClutchReducedKZero_eq_model
    (positiveBottTensorFamily P) positiveBottAnchor
      (positiveBottTensorFrames P)
  change (positiveBottTensorFamily P).toKZero -
      KZeroSpace.map (first X)
        (((positiveBottTensorFamily P).pullback
          (parametricEquatorSlice X positiveBottAnchor)).toKZero) =
    (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (positiveBottElementaryUnitaryLoop P))).toKZero -
      (fullFamily (X × SphereTwo) (n * 2)).toKZero at h
  rw [positiveBottTensorSlice_toKZero P] at h
  have hext : bottExternalTransform X P.toKZero =
      (positiveBottTensorFamily P).toKZero -
        KZeroSpace.map (first X) P.toKZero := by
    simpa only [positiveBottTensorFamily,
      ProjectionFamily.toKZero_pullback] using
      (bottExternalTransform_projection X P)
  exact h.symm.trans hext.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
