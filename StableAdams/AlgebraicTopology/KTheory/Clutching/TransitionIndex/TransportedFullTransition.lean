module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.TransportedTransition
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full matrix transition under a rectangular finite projection isomorphism

The full target transition is the original full transition sandwiched by the
constant equator-slice partial isometry, with identity on the target
complement. This exact finite matrix formula is the input for the remaining
stable spectral-index comparison.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

/-- The full transition matrix of transported target frames equals a
rectangular sandwich of the source full transition plus identity on the
target slice complement. The rectangular factor depends only on the
parameter, even though the transition is a circle loop. -/
theorem parametricFullTransitionMatrix_transport_apply
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (p : X × Circle) :
    parametricFullTransitionMatrix Q z
      (fP.transport e z).upper (fP.transport e z).lower p =
      (parametricEquatorSliceIso e z).hom
          (parametricComplexCircleToEquator X p) *
        parametricFullTransitionMatrix P z fP.upper fP.lower p *
          ((parametricEquatorSliceIso e z).hom
            (parametricComplexCircleToEquator X p))ᴴ +
        (1 - parametricEquatorSliceRestriction Q z
          (parametricComplexCircleToEquator X p)) := by
  let y := parametricComplexCircleToEquator X p
  let S := parametricEquatorSliceIso e z
  have hsupport : S.hom y * parametricEquatorSliceRestriction P z y = S.hom y :=
    rectangular_mul_sourceProjection (S.hom y)
      (parametricEquatorSliceRestriction P z y)
      ((parametricEquatorSliceRestriction P z).isStarProjection y)
      (S.adjoint_mul y)
  have hcomp : S.hom y * (1 - parametricEquatorSliceRestriction P z y) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hsupport, sub_self]
  change (parametricEquatorTransition Q z
      (fP.transport e z).upper (fP.transport e z).lower).hom y +
        (1 - parametricEquatorSliceRestriction Q z y) =
      S.hom y *
        ((parametricEquatorTransition P z fP.upper fP.lower).hom y +
          (1 - parametricEquatorSliceRestriction P z y)) *
          (S.hom y)ᴴ +
        (1 - parametricEquatorSliceRestriction Q z y)
  rw [parametricEquatorTransition_transport_hom]
  simp only [Matrix.mul_add, hcomp, add_zero]
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
