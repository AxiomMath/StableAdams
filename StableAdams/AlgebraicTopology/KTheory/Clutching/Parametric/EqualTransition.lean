module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.HemisphereGluing
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Equal genuine equator transitions glue two finite product-sphere projections

Four actual rectangular hemisphere frames for two families share one
parameter projection. Equality of their corner transition matrices implies
that their upper and lower comparison isomorphisms agree at the equator.
The existing parametric gluing theorem then identifies their K₀ classes.
This compares exact transitions; no spectral index classification is used.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

private theorem rectangular_compare_of_equal_transitions {m n k : ℕ}
    (uP lP : Matrix (Fin k) (Fin m) ℂ)
    (uQ lQ : Matrix (Fin k) (Fin n) ℂ)
    (p : Matrix (Fin m) (Fin m) ℂ)
    (q : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (huP : uPᴴ * uP = p) (hlP : lPᴴ * lP = p)
    (huQ : uQᴴ * uQ = q) (hlQ : lQᴴ * lQ = q)
    (htransition : lP * uPᴴ = lQ * uQᴴ) :
    uQᴴ * uP = lQᴴ * lP := by
  have hlPsupport : lP * p = lP :=
    rectangular_mul_sourceProjection lP p hp hlP
  have huQsupport : q * uQᴴ = uQᴴ :=
    targetProjection_mul_rectangular uQᴴ q hq (by
      simpa only [Matrix.conjTranspose_conjTranspose] using huQ)
  calc
    uQᴴ * uP = q * (uQᴴ * uP) := by
      rw [← Matrix.mul_assoc, huQsupport]
    _ = (lQᴴ * lQ) * (uQᴴ * uP) := by rw [hlQ]
    _ = lQᴴ * (lQ * uQᴴ) * uP := by simp only [Matrix.mul_assoc]
    _ = lQᴴ * (lP * uPᴴ) * uP := by rw [← htransition]
    _ = (lQᴴ * lP) * (uPᴴ * uP) := by simp only [Matrix.mul_assoc]
    _ = (lQᴴ * lP) * p := by rw [huP]
    _ = lQᴴ * (lP * p) := by rw [Matrix.mul_assoc]
    _ = lQᴴ * lP := by rw [hlPsupport]

variable {X : Type} [TopologicalSpace X] {m n k : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

/-- Equal actual corner transitions of four genuine rectangular hemisphere
frames imply equality of the two global projection-cycle classes. -/
theorem ProjectionIso.toKZero_eq_of_equalParametricTransitions
    (S : ProjectionFamily X (Fin k))
    (ePU : ProjectionIso
      (P.pullback (parametricUpperInclusion X))
      (S.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (ePL : ProjectionIso
      (P.pullback (parametricLowerInclusion X))
      (S.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Lower))))
    (eQU : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      (S.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (eQL : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      (S.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Lower))))
    (htransition : ∀ y : X × Equator,
      ePL.hom (parametricEquatorToLower X y) *
          (ePU.hom (parametricEquatorToUpper X y))ᴴ =
        eQL.hom (parametricEquatorToLower X y) *
          (eQU.hom (parametricEquatorToUpper X y))ᴴ) :
    P.toKZero = Q.toKZero := by
  apply ProjectionIso.toKZero_eq_of_glueParametricHemispheres
    (P := P) (Q := Q)
    (ePU.trans eQU.symm) (ePL.trans eQL.symm)
  intro y
  let u : X × Upper := parametricEquatorToUpper X y
  let l : X × Lower := parametricEquatorToLower X y
  let p : Matrix (Fin m) (Fin m) ℂ := P (y.1, y.2.1)
  let q : Matrix (Fin n) (Fin n) ℂ := Q (y.1, y.2.1)
  have hp : IsStarProjection p := P.isStarProjection (y.1, y.2.1)
  have hq : IsStarProjection q := Q.isStarProjection (y.1, y.2.1)
  have huP : (ePU.hom u)ᴴ * ePU.hom u = p := by
    change (ePU.hom u)ᴴ * ePU.hom u =
      (P.pullback (parametricUpperInclusion X)) u
    exact ePU.adjoint_mul u
  have hlP : (ePL.hom l)ᴴ * ePL.hom l = p := by
    change (ePL.hom l)ᴴ * ePL.hom l =
      (P.pullback (parametricLowerInclusion X)) l
    exact ePL.adjoint_mul l
  have huQ : (eQU.hom u)ᴴ * eQU.hom u = q := by
    change (eQU.hom u)ᴴ * eQU.hom u =
      (Q.pullback (parametricUpperInclusion X)) u
    exact eQU.adjoint_mul u
  have hlQ : (eQL.hom l)ᴴ * eQL.hom l = q := by
    change (eQL.hom l)ᴴ * eQL.hom l =
      (Q.pullback (parametricLowerInclusion X)) l
    exact eQL.adjoint_mul l
  change (eQU.hom u)ᴴ * ePU.hom u =
    (eQL.hom l)ᴴ * ePL.hom l
  exact rectangular_compare_of_equal_transitions
    (ePU.hom u) (ePL.hom l) (eQU.hom u) (eQL.hom l)
    p q hp hq huP hlP huQ hlQ (htransition y)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
