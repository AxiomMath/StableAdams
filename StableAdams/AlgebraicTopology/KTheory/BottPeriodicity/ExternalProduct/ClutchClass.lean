module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.LeftInverse
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Reconstruction
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.SpectralFormula
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.TransitionPolarRecovery
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bott class of every normalized finite product-sphere clutch

For an actual finite projection on `X × SphereTwo`, the normalized hemisphere
frames give a full unitary transition. Its genuine Laurent reduction preserves
both the spectral index and the adjointed clutch K₀ class. The finite Laurent
spectral-clutch formula and the sign in the descended canonical index then
identify the reduced clutch class with the external Bott class.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
  [LocallyCompactSpace X]

/-- The exact Bott equation for the adjointed clutch of every genuine finite
projection family and every normalized frame pair. The full-family rank is
that of the original finite transition. -/
theorem allParametricClutchBottClasses :
    ∀ (n : ℕ)
      (Q : ProjectionFamily (X × SphereTwo) (Fin n))
      (f : NormalizedParametricFrames Q positiveBottAnchor),
      (parametricClutchModel Q positiveBottAnchor f).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      bottExternalTransform X (signedCanonicalIndexHom Q.toKZero) := by
  intro n Q f
  let F := parametricFullTransitionMatrix Q positiveBottAnchor f.upper f.lower
  have hF : ∀ p, IsUnit (F p) :=
    parametricFullTransitionMatrix_isUnit Q positiveBottAnchor f.upper f.lower
  obtain ⟨a, ha, hindex, hclutch⟩ :=
    exists_laurent_polar_clutch_reduction F hF
  have hsigned : signedCanonicalIndexHom Q.toKZero =
      -matrixLaurentSpectralIndex X a ha := by
    change -(canonicalParametricTransitionIndexHom positiveBottAnchor Q.toKZero) = _
    rw [canonicalParametricTransitionIndexHom_projection,
      canonicalParametricTransitionIndex_eq Q positiveBottAnchor f]
    change -(matrixLoopSpectralIndex X F hF) = _
    rw [hindex]
  have hmodel : (parametricClutchModel Q positiveBottAnchor f).toKZero =
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne F hF))).toKZero := by
    rw [parametricClutchModel_eq_transitionPolar Q positiveBottAnchor f]
  calc
    (parametricClutchModel Q positiveBottAnchor f).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (matrixLoopPolarOnCircleOne F hF))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero := by rw [hmodel]
    _ = (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop
          (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero := by rw [hclutch]
    _ = bottExternalTransform X (-matrixLaurentSpectralIndex X a ha) :=
      matrixLaurentAdjointPolarClutch_reducedKZero a ha
    _ = bottExternalTransform X (signedCanonicalIndexHom Q.toKZero) := by
      rw [hsigned]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
