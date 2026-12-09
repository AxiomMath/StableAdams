module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.RelativeGauge
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.GaugeTransition
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exact comparison of two normalized hemisphere transition loops

The abstract full unitary change-of-frame formula applies pointwise to
the actual upper and lower equator restrictions of a sphere projection.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The second actual transition is obtained from the first by its
lower and upper relative full unitary gauges. -/
theorem parametricFullTransitionMatrix_change
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) (p : X × Circle) :
    parametricFullTransitionMatrix Q z e₁.upper e₁.lower p =
      lowerGaugeLoop Q z e₀ e₁ p *
        parametricFullTransitionMatrix Q z e₀.upper e₀.lower p *
          (upperGaugeLoop Q z e₀ e₁ p)ᴴ := by
  let y := parametricComplexCircleToEquator X p
  have h := ProjectionIso.relative_transition_fullUnitary_change
    (upperEquatorFrame Q z e₀.upper)
    (upperEquatorFrame Q z e₁.upper)
    (lowerEquatorFrame Q z e₀.lower)
    (lowerEquatorFrame Q z e₁.lower) y
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
