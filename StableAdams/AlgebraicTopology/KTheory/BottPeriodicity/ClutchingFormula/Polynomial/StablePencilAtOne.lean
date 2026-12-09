module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.CompanionPencil
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.StablePencilAlignedPath
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Polynomial.CompanionPencilReindex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The aligned stable-pencil time-one endpoint is the companion affine clutch

The canonical stable-pencil path ends at the finified actual polynomial block
pencil.  Its polar unitary endpoint is therefore exactly the polar loop of
the finified affine pencil.  The checked aligned/canonical finite reindexing
then identifies the aligned adjointed clutch class with that loop.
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

variable (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance companionAlignedCoefficientTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

omit [LocallyCompactSpace X] [CompactSpace X] in
/-- The canonical stable-pencil polar time-one loop is literally the
canonically finified polar loop of the actual companion affine pencil. -/
theorem matrixPolynomialStablePencilFinPolar_one_eq_companion
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    parametricUnitaryLoopTimeSlice
      (polarUnitaryMatrixFamily (matrixPolynomialStablePencilFinPath X b)
        (matrixPolynomialStablePencilFinPath_isUnit X b hb))
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
    matrixLoopPolarOnCircleOne
      (affinePencilCircleLoop (matrixPolynomialCompanionFinLeading X b)
        (matrixPolynomialCompanionFinConstant X b))
      (matrixPolynomialCompanionFinCircle_isUnit X b hb) := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change polarUnitary (matrixPolynomialStablePencilFinPath X b
      ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
    polarUnitary (affinePencilCircleLoop
      (matrixPolynomialCompanionFinLeading X b)
      (matrixPolynomialCompanionFinConstant X b)
      (p.1, complexCircleToCircleOne.symm p.2))
  rw [matrixPolynomialStablePencilFinPath_one X b p.1 p.2,
    matrixPolynomialCompanionFinCircle_eq_reindex X b
      (p.1, complexCircleToCircleOne.symm p.2)]
  rfl

omit [CompactSpace X] in
/-- The aligned path's time-one adjointed clutch K₀ class is the actual
companion affine polar clutch class, retaining the actual matrix indices. -/
theorem matrixPolynomialStablePencilAlignedAdjointPolar_one_eq_companion
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero =
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne
          (affinePencilCircleLoop (matrixPolynomialCompanionFinLeading X b)
            (matrixPolynomialCompanionFinConstant X b))
          (matrixPolynomialCompanionFinCircle_isUnit X b hb)))).toKZero := by
  calc
    _ = (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (parametricUnitaryLoopTimeSlice
              (polarUnitaryMatrixFamily (matrixPolynomialStablePencilFinPath X b)
                (matrixPolynomialStablePencilFinPath_isUnit X b hb))
              (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero :=
        matrixPolynomialStablePencilAlignedAdjointPolar_one_toKZero X b hb
    _ = _ := by rw [matrixPolynomialStablePencilFinPolar_one_eq_companion X b hb]

omit [LocallyCompactSpace X] [CompactSpace X] in
/-- The exact cardinality of the companion block matrix equals the aligned
leading-plus-recurrence matrix rank. -/
theorem matrixPolynomialCompanionFullRank_eq_aligned
    (b : ℕ →₀ C(X, Matrix ι ι ℂ)) :
    Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι) =
      Fintype.card ι + matrixPolynomialDegreeBound X b * Fintype.card ι := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- The aligned time-one adjointed clutch, with its exact full-family rank
subtracted, is the Bott transform of the genuine companion Riesz class. -/
theorem matrixPolynomialStablePencilAlignedAdjointPolar_one_reducedKZero_spectral
    (b : ℕ →₀ C(X, Matrix ι ι ℂ))
    (hb : ∀ p : X × Circle, IsUnit (matrixPolynomialCircleEval X b p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricUnitaryLoopTimeSlice
          (polarUnitaryMatrixFamily (matrixPolynomialStablePencilAlignedPath X b)
            (matrixPolynomialStablePencilAlignedPath_isUnit X b hb))
          (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)))).toKZero -
      (fullFamily (X × SphereTwo)
        (Fintype.card (Fin (matrixPolynomialDegreeBound X b + 1) × ι))).toKZero =
    bottExternalTransform X
      (matrixPolynomialBlockPencilSpectralKZero X b
        (matrixPolynomialCompanionBlockCircle_isUnit X b hb)) := by
  rw [matrixPolynomialStablePencilAlignedAdjointPolar_one_eq_companion X b hb]
  exact matrixPolynomialCompanionFinAdjointPolarClutch_reducedKZero_spectral X b hb

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
