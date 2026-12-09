module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.LeftInverse
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Reconstruction
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.ClutchSliceClass
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyOfCycle
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ReducedReconstruction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Assemble the reverse Bott composite from an actual clutch K₀ class equation

The full finite-cycle reverse Bott theorem is reduced to one explicit equation
for the normalized clutch of each genuine product-sphere projection. This file
uses the north/equator slice comparison to align that equation with the
already checked candidate inverse. It does not assume the missing equation
has been proved for arbitrary projections.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
  [LocallyCompactSpace X]

/-- A concrete normalized clutch class equation for one genuine finite
projection yields the reverse Bott identity on that projection's K₀ class. -/
theorem bottSplittingForward_inverseCandidate_projection_of_clutch
    {n : ℕ} (Q : ProjectionFamily (X × SphereTwo) (Fin n))
    (f : NormalizedParametricFrames Q positiveBottAnchor)
    (hclutch :
      (parametricClutchModel Q positiveBottAnchor f).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      bottExternalTransform X (signedCanonicalIndexHom Q.toKZero)) :
    bottSplittingForward X (bottSplittingInverseCandidate Q.toKZero) =
      Q.toKZero := by
  have hslice := northSlice_projection_toKZero_eq_clutchSlice
    Q positiveBottAnchor
  have hmodel := parametricClutchReducedKZero_eq_model
    Q positiveBottAnchor f
  change Q.toKZero - KZeroSpace.map (first X)
      (parametricClutchSlice Q positiveBottAnchor).toKZero =
    (parametricClutchModel Q positiveBottAnchor f).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero at hmodel
  change KZeroSpace.map (first X)
      (KZeroSpace.map (northSlice X) Q.toKZero) +
      bottExternalTransform X (signedCanonicalIndexHom Q.toKZero) = Q.toKZero
  rw [hslice, ← hclutch, ← hmodel]
  abel

/-- A family of those exact finite-projection clutch equations suffices for
the right inverse law on the entire virtual projection-cycle K₀ group. The
premise is the still open spectral/clutch calculation, kept explicit. -/
theorem bottSplittingForward_inverseCandidate_eq_id_of_clutch
    (hclutch : ∀ (n : ℕ)
      (Q : ProjectionFamily (X × SphereTwo) (Fin n))
      (f : NormalizedParametricFrames Q positiveBottAnchor),
      (parametricClutchModel Q positiveBottAnchor f).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      bottExternalTransform X (signedCanonicalIndexHom Q.toKZero)) :
    (bottSplittingForward X).comp (bottSplittingInverseCandidate (X := X)) =
      AddMonoidHom.id (KZeroSpace (X × SphereTwo)) := by
  apply KZero.hom_ext
  intro c
  let Q := ProjectionFamily.ofMatrixSection c.proj c.isProj
  have hc : Q.toCycle = c := ProjectionFamily.toCycle_ofMatrixSection c
  rw [← hc]
  exact bottSplittingForward_inverseCandidate_projection_of_clutch
    Q (Classical.choice (nonempty_normalizedParametricFrames Q positiveBottAnchor))
      (hclutch _ Q _)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
