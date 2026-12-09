module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.AffinePencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.Reindex
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Matrix.RieszProjection.NormalizedPencil.Reindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual polynomial companion pencil and its adjointed spectral clutch

The finite block-pencil axes are renamed to one canonical `Fin` type.  Its
circle boundary is the affine loop of the renamed leading and constant
families.  The affine adjointed clutch theorem and finite spectral reindexing
then identify its reduced clutch class with the original block-pencil Riesz
class, at the exact full-family rank of the block matrix.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable (X : Type) [TopologicalSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance companionCoefficientTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

local instance companionFinTopology (n : ℕ) : TopologicalSpace
    (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The leading companion coefficient in the same canonical finite index
used by its genuine spectral projection cycle. -/
def matrixPolynomialCompanionFinLeading
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X, Matrix
      (Fin (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι)))
      (Fin (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι))) ℂ) :=
  reindexedCoefficientFamily X
    (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
    (matrixPolynomialBlockPencilLeading X b)

/-- The parameter-dependent constant companion coefficient in canonical
finite coordinates. -/
def matrixPolynomialCompanionFinConstant
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    C(X, Matrix
      (Fin (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι)))
      (Fin (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι))) ℂ) :=
  reindexedCoefficientFamily X
    (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
    (matrixPolynomialBlockPencilConstant X b)

/-- The affine circle boundary is the actual companion block pencil under
its canonical finite-axis renaming. -/
theorem matrixPolynomialCompanionFinCircle_eq_reindex
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) (p : X × Circle) :
    affinePencilCircleLoop (matrixPolynomialCompanionFinLeading X b)
        (matrixPolynomialCompanionFinConstant X b) p =
      Matrix.reindex
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (matrixPolynomialBlockPencilCircle X b p) := by
  rw [show matrixPolynomialBlockPencilCircle X b p =
    (p.2 : ℂ) • matrixPolynomialBlockPencilLeading X b p.1 +
      matrixPolynomialBlockPencilConstant X b p.1 from
    matrixPolynomialBlockPencilComplex_affine X b (p.1, (p.2 : ℂ))]
  ext i j
  rfl

/-- Polynomial circle invertibility gives pointwise invertibility of the
actual companion boundary in its block axes. -/
theorem matrixPolynomialCompanionBlockCircle_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : X × Circle) :
    IsUnit (matrixPolynomialBlockPencilCircle X b p) :=
  (matrixPolynomialBlockPencilCircle_isUnit_iff X b p).2 (hb p)

/-- The canonically renamed affine companion remains invertible on the
whole circle boundary. -/
theorem matrixPolynomialCompanionFinCircle_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (p : X × Circle) :
    IsUnit (affinePencilCircleLoop (matrixPolynomialCompanionFinLeading X b)
      (matrixPolynomialCompanionFinConstant X b) p) := by
  rw [matrixPolynomialCompanionFinCircle_eq_reindex X b p]
  let e := Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
  simpa only [Matrix.reindex_apply] using
    (Matrix.isUnit_submatrix_equiv
      (A := matrixPolynomialBlockPencilCircle X b p) e.symm e.symm).mpr
      (matrixPolynomialCompanionBlockCircle_isUnit X b hb p)

/-- The affine companion's basepoint value is invertible, with the full
finite block rank retained. -/
theorem matrixPolynomialCompanionFinAtOne_isUnit
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p))
    (x : X) :
    IsUnit (matrixPolynomialCompanionFinLeading X b x +
      matrixPolynomialCompanionFinConstant X b x) := by
  have h := matrixPolynomialCompanionFinCircle_isUnit X b hb (x, (1 : Circle))
  change IsUnit ((1 : ℂ) • matrixPolynomialCompanionFinLeading X b x +
    matrixPolynomialCompanionFinConstant X b x) at h
  simpa using h

/-- The normalized coefficient of the canonically renamed companion is
the finite reindex of the actual nonnormal block-pencil coefficient. -/
theorem matrixPolynomialCompanionFinNormalized_eq_reindex
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    normalizedPencilCoefficientFamily X
      (matrixPolynomialCompanionFinLeading X b)
      (matrixPolynomialCompanionFinConstant X b)
      (matrixPolynomialCompanionFinAtOne_isUnit X b hb) =
    reindexedCoefficientFamily X
      (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
      (matrixPolynomialBlockPencilNormalizedCoefficient X b
        (matrixPolynomialCompanionBlockCircle_isUnit X b hb)) := by
  apply ContinuousMap.ext
  intro x
  change normalizedPencilCoefficient
      (Matrix.reindex
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (matrixPolynomialBlockPencilLeading X b x))
      (Matrix.reindex
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
        (matrixPolynomialBlockPencilConstant X b x)) =
    Matrix.reindex
      (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
      (Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι))
      (normalizedPencilCoefficient
        (matrixPolynomialBlockPencilLeading X b x)
        (matrixPolynomialBlockPencilConstant X b x))
  exact normalizedPencilCoefficient_reindex _ _ _ _

variable [LocallyCompactSpace X] [CompactSpace X]

/-- The reduced adjointed polar clutch of the actual finite companion
pencil is the Bott transform of its genuine block-pencil Riesz K₀ class.
The subtracted full family has exactly the companion's finite matrix rank. -/
theorem matrixPolynomialCompanionFinAdjointPolarClutch_reducedKZero_spectral
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne
          (affinePencilCircleLoop (matrixPolynomialCompanionFinLeading X b)
            (matrixPolynomialCompanionFinConstant X b))
          (matrixPolynomialCompanionFinCircle_isUnit X b hb)))).toKZero -
      (fullFamily (X × SphereTwo)
        (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι))).toKZero =
    bottExternalTransform X
      (matrixPolynomialBlockPencilSpectralKZero X b
        (matrixPolynomialCompanionBlockCircle_isUnit X b hb)) := by
  let e := Fintype.equivFin (Fin (matrixPolynomialDegreeBound X b + 1) × ι)
  let A := matrixPolynomialBlockPencilNormalizedCoefficient X b
    (matrixPolynomialCompanionBlockCircle_isUnit X b hb)
  have hA : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1) := by
    intro p
    change IsUnit (normalizedPencilFamily X A (p.1, (p.2 : ℂ)))
    exact matrixPolynomialBlockPencil_normalized_circle_isUnit X b
      (matrixPolynomialCompanionBlockCircle_isUnit X b hb) p
  have hSpec := parametricPencilSpectralKZero_reindexed X e A hA
  have hNorm := matrixPolynomialCompanionFinNormalized_eq_reindex X b hb
  have hClass : parametricPencilSpectralKZero X
      (normalizedPencilCoefficientFamily X
        (matrixPolynomialCompanionFinLeading X b)
        (matrixPolynomialCompanionFinConstant X b)
        (matrixPolynomialCompanionFinAtOne_isUnit X b hb))
      (normalizedPencilCircleLoop_isUnit
        (matrixPolynomialCompanionFinLeading X b)
        (matrixPolynomialCompanionFinConstant X b)
        (matrixPolynomialCompanionFinAtOne_isUnit X b hb)
        (matrixPolynomialCompanionFinCircle_isUnit X b hb)) =
      matrixPolynomialBlockPencilSpectralKZero X b
        (matrixPolynomialCompanionBlockCircle_isUnit X b hb) := by
    change _ = parametricPencilSpectralKZero X A hA
    simpa only [hNorm] using hSpec
  rw [affinePencilAdjointPolarClutch_reducedKZero
    (matrixPolynomialCompanionFinLeading X b)
    (matrixPolynomialCompanionFinConstant X b)
    (matrixPolynomialCompanionFinAtOne_isUnit X b hb)
    (matrixPolynomialCompanionFinCircle_isUnit X b hb)]
  rw [hClass]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
