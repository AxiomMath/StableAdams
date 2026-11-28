module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.ProjectionUnitaryLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.ElementaryLoopClutch
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorTensorBlock
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorTensorUnitary
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorLoopBlock
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.BlockSum
public import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointIdentityBlock
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.ConstantEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Actual N-to-2N positive Bott anchor clutch comparison

The pointwise matrix block identity is promoted to the genuine parametric
clutch class. A fixed rectangular biunitary combines the completed Bott
anchor row with the finite factor shuffle. The remaining identity block has
its exact full-family K₀ contribution.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable {n : ℕ}

/-- The ordinary positive projection loop with one full identity block. -/
def positiveProjectionBlockUnitaryLoop
    (P : ProjectionFamily X (Fin n)) :
    C(X × CircleOne, UnitaryMatrices (n + n)) := by
  let U := positiveProjectionUnitaryLoop P
  refine ⟨fun p => ⟨blockSum (U p).1
    (1 : Matrix (Fin n) (Fin n) ℂ), ?_⟩, ?_⟩
  · constructor
    · have hstar : (blockSum (U p).1
          (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
          blockSum (U p).1ᴴ (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simpa only [Matrix.star_eq_conjTranspose, star_one] using
          star_blockSum (U p).1 (1 : Matrix (Fin n) (Fin n) ℂ)
      rw [hstar, blockSum_mul_blockSum, (U p).2.1, mul_one]
      exact blockSum_one
    · have hstar : (blockSum (U p).1
          (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
          blockSum (U p).1ᴴ (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simpa only [Matrix.star_eq_conjTranspose, star_one] using
          star_blockSum (U p).1 (1 : Matrix (Fin n) (Fin n) ℂ)
      rw [hstar, blockSum_mul_blockSum, (U p).2.2, mul_one]
      exact blockSum_one
  · apply Continuous.subtype_mk
    exact (StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent.continuous_blockSum_operator
      (m := n) (n := n)).comp
        ((continuous_subtype_val.comp U.continuous).prodMk continuous_const)

omit [LocallyCompactSpace X] in
@[simp] theorem positiveProjectionBlockUnitaryLoop_apply
    (P : ProjectionFamily X (Fin n)) (p : X × CircleOne) :
    (positiveProjectionBlockUnitaryLoop P p).1 =
      blockSum (positiveProjectionUnitaryLoop P p).1
        (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

private theorem submatrix_conjugate {k m : ℕ}
    (W A : Matrix (Fin k) (Fin k) ℂ)
    (e : Fin m ≃ Fin k) :
    (W.submatrix e (Equiv.refl _)) * A *
        (W.submatrix e (Equiv.refl _))ᴴ =
      (W * A * Wᴴ).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix]
  have h₁ : W.submatrix e (Equiv.refl _) * A =
      (W * A).submatrix e (Equiv.refl _) := by
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv W A e (Equiv.refl _) (Equiv.refl _))
  rw [h₁, Matrix.submatrix_mul_equiv]

/-- The fixed anchor unitary followed by the Fin product-to-block shuffle,
as a rectangular biunitary between the two ambient index presentations. -/
def positiveBottAnchorBlockMatrix (n : ℕ) :
    Matrix (Fin (n + n)) (Fin (n * 2)) ℂ :=
  (positiveBottAnchorTensorUnitary n).1.submatrix
    (positiveBottAnchorBlockEquiv n) (Equiv.refl _)

private theorem positiveBottAnchorBlockMatrix_adjoint_mul (n : ℕ) :
    (positiveBottAnchorBlockMatrix n)ᴴ *
      positiveBottAnchorBlockMatrix n = 1 := by
  let W := (positiveBottAnchorTensorUnitary n).1
  let e := positiveBottAnchorBlockEquiv n
  change (W.submatrix e (Equiv.refl _))ᴴ *
    (W.submatrix e (Equiv.refl _)) = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
    (positiveBottAnchorTensorUnitary n).2.1

private theorem positiveBottAnchorBlockMatrix_mul_adjoint (n : ℕ) :
    positiveBottAnchorBlockMatrix n *
      (positiveBottAnchorBlockMatrix n)ᴴ = 1 := by
  let W := (positiveBottAnchorTensorUnitary n).1
  let e := positiveBottAnchorBlockEquiv n
  change (W.submatrix e (Equiv.refl _)) *
    (W.submatrix e (Equiv.refl _))ᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    (positiveBottAnchorTensorUnitary n).2.2]
  exact Matrix.submatrix_one_equiv e

omit [LocallyCompactSpace X] in
/-- The actual positive Bott tensor transition is a fixed biunitary image of
the ordinary positive projection transition plus a full identity block. -/
theorem positiveBottElementaryUnitaryLoop_block_equivalence
    (P : ProjectionFamily X (Fin n)) (p : X × CircleOne) :
    (positiveProjectionBlockUnitaryLoop P p).1 =
      positiveBottAnchorBlockMatrix n *
        (positiveBottElementaryUnitaryLoop P p).1 *
        (positiveBottAnchorBlockMatrix n)ᴴ := by
  rcases p with ⟨x, u⟩
  let z : ℂ := ((complexCircleToCircleOne.symm u : Circle) : ℂ)
  have hslice :
      ((positiveBottTensorFamily P).pullback
          (parametricEquatorSlice X positiveBottAnchor)) x =
        tensorMatrix (P x) (bottProjection positiveBottAnchor.1) := rfl
  rw [positiveProjectionBlockUnitaryLoop_apply,
    positiveProjectionUnitaryLoop_apply,
    positiveBottElementaryUnitaryLoop_apply,
    hslice]
  change blockSum (z • P x + (1 - P x))
      (1 : Matrix (Fin n) (Fin n) ℂ) =
    positiveBottAnchorBlockMatrix n *
      (z • tensorMatrix (P x) (bottProjection positiveBottAnchor.1) +
        (1 - tensorMatrix (P x) (bottProjection positiveBottAnchor.1))) *
      (positiveBottAnchorBlockMatrix n)ᴴ
  rw [positiveBottAnchorBlockMatrix,
    submatrix_conjugate]
  exact (positiveBottAnchorLoop_block n (P x) z).symm

/-- The genuine adjointed clutch class of the anchored positive Bott tensor
loop is the ordinary positive loop class plus the rank-n full family. -/
theorem positiveBottElementaryLoopClutch_blockFull_toKZero
    (P : ProjectionFamily X (Fin n)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (positiveBottElementaryUnitaryLoop P))).toKZero =
      (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (positiveProjectionUnitaryLoop P))).toKZero +
        (fullFamily (X × SphereTwo) n).toKZero := by
  have hconj :=
    parametricLoopSphereProjection_adjoint_constantEquivalence_toKZero
      (positiveBottElementaryUnitaryLoop P)
      (positiveProjectionBlockUnitaryLoop P)
      (positiveBottAnchorBlockMatrix n)
      (positiveBottAnchorBlockMatrix_adjoint_mul n)
      (positiveBottAnchorBlockMatrix_mul_adjoint n)
      (positiveBottElementaryUnitaryLoop_block_equivalence P)
  rw [hconj]
  exact parametricLoopSphereProjection_adjoint_blockFull_toKZero
    (positiveProjectionUnitaryLoop P)
    (positiveProjectionBlockUnitaryLoop P)
    (positiveProjectionBlockUnitaryLoop_apply P)

/-- The reduced clutch class of the ordinary positive projection loop is
exactly external multiplication by the genuine reduced Bott projection. -/
theorem positiveProjectionUnitaryLoop_reducedKZero
    (P : ProjectionFamily X (Fin n)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (positiveProjectionUnitaryLoop P))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      bottExternalTransform X P.toKZero := by
  have hfull : (fullFamily (X × SphereTwo) (n * 2)).toKZero =
      (fullFamily (X × SphereTwo) n).toKZero +
        (fullFamily (X × SphereTwo) n).toKZero := by
    have h := ProjectionFamily.toKZero_blockDirectSum
      (fullFamily (X × SphereTwo) n) (fullFamily (X × SphereTwo) n)
    rw [fullFamily_blockDirectSum] at h
    rw [show n * 2 = n + n by omega]
    exact h
  have hbig := positiveBottElementaryLoopClutch_reducedKZero P
  rw [positiveBottElementaryLoopClutch_blockFull_toKZero P, hfull] at hbig
  calc
    (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (positiveProjectionUnitaryLoop P))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      ((parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop (positiveProjectionUnitaryLoop P))).toKZero +
        (fullFamily (X × SphereTwo) n).toKZero) -
          ((fullFamily (X × SphereTwo) n).toKZero +
            (fullFamily (X × SphereTwo) n).toKZero) := by abel
    _ = bottExternalTransform X P.toKZero := hbig

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
