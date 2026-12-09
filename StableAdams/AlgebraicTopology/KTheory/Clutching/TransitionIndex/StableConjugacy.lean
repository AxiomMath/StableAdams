module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.FrameTransport
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.Continuity
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.TransportedFullTransition
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.Gauge
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.FinConjugation
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Stable conjugacy of actual hemisphere transition loops

An isomorphism of finite projection families over the sphere gives a
parameter-only rectangular isomorphism at a selected equator slice. Its
stable swap conjugates the source full transition, padded by an identity,
to the transported target full transition, padded on the other side.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix Matrix.Norms.Operator

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

/-- The source-to-target rectangular partial isometry over the selected
parameter slice, before holding it constant around the equator. -/
def parametricSliceIso (e : ProjectionIso P Q) (z : Equator) :
    ProjectionIso (P.pullback (parametricEquatorSlice X z))
      (Q.pullback (parametricEquatorSlice X z)) :=
  e.pullback (parametricEquatorSlice X z)

/-- The stable swap of a selected parameter slice is a continuous family
on the canonical sum axis. -/
def parametricSliceStableSwap (e : ProjectionIso P Q) (z : Equator) :
    C(X, Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  ⟨stableSwapFin (parametricSliceIso e z),
    continuous_stableSwapFin (parametricSliceIso e z)⟩

private theorem complement_mul_fullUnitaryMatrix
    {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    {R : ProjectionFamily Y (Fin k)}
    (a : ProjectionIso R R) (y : Y) :
    (1 - R y) * a.fullUnitaryMatrix y = 1 - R y := by
  have hcomp : (1 - R y) * a.hom y = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul,
      ProjectionIso.target_mul_hom a y, sub_self]
  have hidem : (1 - R y) * (1 - R y) = 1 - R y :=
    (R.isStarProjection y).one_sub.isIdempotentElem.eq
  change (1 - R y) * (a.hom y + (1 - R y)) = 1 - R y
  rw [Matrix.mul_add, hcomp, hidem, zero_add]

/-- The parameter-only stable swap conjugates the actual source transition
plus an identity block to the transported target transition plus an identity
block. This identity holds for arbitrary rectangular ambient sizes. -/
theorem parametricFullTransitionMatrix_stable_conjugate
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (t : X × Circle) :
    parametricSliceStableSwap e z t.1 *
      blockSum (parametricFullTransitionMatrix P z fP.upper fP.lower t)
        (1 : Matrix (Fin n) (Fin n) ℂ) *
        parametricSliceStableSwap e z t.1 =
      blockSum (1 : Matrix (Fin m) (Fin m) ℂ)
        (parametricFullTransitionMatrix Q z
          (fP.transport e z).upper (fP.transport e z).lower t) := by
  let y := parametricComplexCircleToEquator X t
  let a := parametricEquatorTransition P z fP.upper fP.lower
  let R := parametricEquatorSliceRestriction P z
  have hFl : (1 - R y) *
      parametricFullTransitionMatrix P z fP.upper fP.lower t = 1 - R y := by
    exact complement_mul_fullUnitaryMatrix a y
  have hFr : parametricFullTransitionMatrix P z fP.upper fP.lower t *
      (1 - R y) = 1 - R y := by
    exact ProjectionIso.fullUnitaryMatrix_mul_complement a y
  have hstable := stableSwapFin_conjugate_full
    (parametricSliceIso e z) t.1
    (parametricFullTransitionMatrix P z fP.upper fP.lower t)
    (by simpa [R, y, parametricEquatorSliceRestriction,
        ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
        parametricComplexCircleToEquator] using hFl)
    (by simpa [R, y, parametricEquatorSliceRestriction,
        ProjectionFamily.pullback_apply, ProjectionFamily.parameterFirst,
        parametricComplexCircleToEquator] using hFr)
  convert hstable using 1
  · rfl
  · rw [parametricFullTransitionMatrix_transport_apply e z fP t]
    rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
