module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Reconstruction
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Topology.Algebra.UnitaryGroup.ProjectionStabilizerPath
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The operator matrix of an actual normalized hemisphere transition

For a projection family on `X × SphereTwo`, the checked normalized hemisphere
frames give a literal unitary clutch loop. Transporting that loop through the
unitary-to-operator bridge gives exactly the matrix loop already used by its
canonical finite spectral index. Thus polar normalization of the indexed loop
recovers the original clutch model with no stable comparison step.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Polar normalization of the matrix loop whose spectral index is used for
`Q` returns the actual frame-based full-unitary transition. -/
theorem parametricFullTransitionMatrix_polar_recovery
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    matrixLoopPolarOnCircleOne
      (parametricFullTransitionMatrix Q z f.upper f.lower)
      (parametricFullTransitionMatrix_isUnit Q z f.upper f.lower) =
        parametricClutchFullUnitary Q z f := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  have hv :
      parametricFullTransitionMatrix Q z f.upper f.lower
        (p.1, complexCircleToCircleOne.symm p.2) =
        (parametricClutchFullUnitary Q z f p).1 := by
    change (parametricEquatorTransition Q z f.upper f.lower).fullUnitaryMatrix
      (p.1, circleToEquator
        (complexCircleToCircleOne (complexCircleToCircleOne.symm p.2))) = _
    rw [complexCircleToCircleOne.apply_symm_apply]
    rfl
  change polarUnitary
    (parametricFullTransitionMatrix Q z f.upper f.lower
      (p.1, complexCircleToCircleOne.symm p.2)) =
      (parametricClutchFullUnitary Q z f p).1
  rw [hv]
  exact StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero.polarUnitary_eq_self_of_unitary
    (parametricClutchFullUnitary Q z f p).1
    (parametricClutchFullUnitary Q z f p).2.1

section
variable [LocallyCompactSpace X]

/-- The explicit full-loop clutch model is exactly the polar clutch of the
same matrix loop used by the normalized transition spectral index. -/
theorem parametricClutchModel_eq_transitionPolar
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (f : NormalizedParametricFrames Q z) :
    parametricClutchModel Q z f =
      parametricLoopSphereProjection (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne
          (parametricFullTransitionMatrix Q z f.upper f.lower)
          (parametricFullTransitionMatrix_isUnit Q z f.upper f.lower))) := by
  rw [parametricFullTransitionMatrix_polar_recovery Q z f]
  rfl

end

variable [T35Space X] [CompactSpace X]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
