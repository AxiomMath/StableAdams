module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.SpectralProjection
public import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Reindex
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A finite projection cycle from a polynomial block pencil

An invertible polynomial block-pencil boundary determines a continuous
nonnormal Riesz idempotent, then a genuine Hermitian projection family.
Reindexing its finite matrix basis produces a projection-cycle K₀ class.
Dependence on the polynomial representative and the Bott inverse laws are
separate obligations.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix.Norms.Operator
open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable (X : Type*) [TopologicalSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual finite Hermitian spectral projection family attached to an
invertible polynomial block-pencil boundary. -/
def matrixPolynomialBlockPencilSpectralProjectionFamily
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    ProjectionFamily X
      (Fin (matrixPolynomialDegreeBound X b + 1) × ι) :=
  parametricPencilOrthogonalizedProjectionFamily X
    (matrixPolynomialBlockPencilNormalizedCoefficient X b hb)
    (by
      intro p
      change IsUnit (normalizedPencilFamily X
        (matrixPolynomialBlockPencilNormalizedCoefficient X b hb)
        (p.1, (p.2 : ℂ)))
      exact matrixPolynomialBlockPencil_normalized_circle_isUnit X b hb p)

/-- The finite block-matrix basis, renamed by a canonical finite index. -/
def matrixPolynomialBlockPencilSpectralFinFamily
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    ProjectionFamily X
      (Fin (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι))) :=
  StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.ProjectionFamily.reindex
    (matrixPolynomialBlockPencilSpectralProjectionFamily X b hb)
    (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι)).symm

/-- An honest finite projection-cycle class of the invertible polynomial
block pencil. This class has not been shown independent of Laurent
approximation or equal to a Bott inverse yet. -/
def matrixPolynomialBlockPencilSpectralKZero
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialBlockPencilCircle X b p)) :
    KZeroSpace X :=
  (matrixPolynomialBlockPencilSpectralFinFamily X b hb).toKZero

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
