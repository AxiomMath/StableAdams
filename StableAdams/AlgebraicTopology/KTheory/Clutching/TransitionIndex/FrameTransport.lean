module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.NormalizedFrames
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.Projection.PartialIsometry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transporting normalized hemisphere frames along finite projection isomorphisms

An arbitrary rectangular projection isomorphism over a product with the
literal two-sphere transports both normalized hemisphere frames to the
isomorphic projection family. The common equator slice is transported by the
same isomorphism, so the new frames remain identity-normalized at the chosen
slice point.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

/-- Transport an upper hemisphere frame through a rectangular finite
projection isomorphism. -/
def transportUpperFrame
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) :
    ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  ((e.pullback (parametricUpperInclusion X)).symm.trans fP.upper).trans
    ((e.pullback (parametricEquatorSlice X z)).pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))

/-- The transported upper frame remains normalized at the common equator
slice. -/
theorem transportUpperFrame_basepoint
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (x : X) :
    (transportUpperFrame e z fP).hom (x, equatorToUpper z) =
      (Q.pullback (parametricEquatorSlice X z)) x := by
  have hsupport : e.hom (x, z.1) * P (x, z.1) = e.hom (x, z.1) :=
    rectangular_mul_sourceProjection (e.hom (x, z.1)) (P (x, z.1))
      (P.isStarProjection (x, z.1)) (e.adjoint_mul (x, z.1))
  change e.hom (x, z.1) *
      (fP.upper.hom (x, equatorToUpper z) * (e.hom (x, z.1))ᴴ) =
    Q (x, z.1)
  rw [fP.upper_basepoint x]
  change e.hom (x, z.1) * (P (x, z.1) * (e.hom (x, z.1))ᴴ) =
    Q (x, z.1)
  rw [← Matrix.mul_assoc, hsupport, e.mul_adjoint]

/-- Transport a lower hemisphere frame through a rectangular finite
projection isomorphism. -/
def transportLowerFrame
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) :
    ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ((e.pullback (parametricLowerInclusion X)).symm.trans fP.lower).trans
    ((e.pullback (parametricEquatorSlice X z)).pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))

/-- The transported lower frame remains normalized at the common equator
slice. -/
theorem transportLowerFrame_basepoint
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) (x : X) :
    (transportLowerFrame e z fP).hom (x, equatorToLower z) =
      (Q.pullback (parametricEquatorSlice X z)) x := by
  have hsupport : e.hom (x, z.1) * P (x, z.1) = e.hom (x, z.1) :=
    rectangular_mul_sourceProjection (e.hom (x, z.1)) (P (x, z.1))
      (P.isStarProjection (x, z.1)) (e.adjoint_mul (x, z.1))
  change e.hom (x, z.1) *
      (fP.lower.hom (x, equatorToLower z) * (e.hom (x, z.1))ᴴ) =
    Q (x, z.1)
  rw [fP.lower_basepoint x]
  change e.hom (x, z.1) * (P (x, z.1) * (e.hom (x, z.1))ᴴ) =
    Q (x, z.1)
  rw [← Matrix.mul_assoc, hsupport, e.mul_adjoint]

/-- A global finite projection isomorphism transports any normalized
hemisphere frame pair to one for the target projection family, even when the
two ambient matrix sizes differ. -/
def NormalizedParametricFrames.transport
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) :
    NormalizedParametricFrames Q z where
  upper := transportUpperFrame e z fP
  lower := transportLowerFrame e z fP
  upper_basepoint := transportUpperFrame_basepoint e z fP
  lower_basepoint := transportLowerFrame_basepoint e z fP

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
