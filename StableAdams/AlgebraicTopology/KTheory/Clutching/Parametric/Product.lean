module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.InvolutionPhasePath
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Topology.Algebra.UnitaryGroup.ProjectionStabilizerPath
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointIdentityBlock
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointHomotopy
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.BlockSum
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.FinConjugation
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Products of parametric clutch transitions

A finite stable-swap phase joins `diag(UV,1)` to `diag(U,V)` through genuinely
invertible matrices. Polar normalization and actual hemisphere-clutch
homotopy then show that the reduced adjointed clutch class of a product is the
sum of the reduced classes.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {n : ℕ}

/-- Pointwise matrix multiplication of genuine continuous unitary loops. -/
def parametricUnitaryProductLoop
    (U V : C(X × CircleOne, UnitaryMatrices n)) :
    C(X × CircleOne, UnitaryMatrices n) := by
  refine ⟨fun p => ⟨(U p).1 * (V p).1, ?_⟩, ?_⟩
  · constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, (U p).2.1, Matrix.one_mul, (V p).2.1]
    · calc
        (U p).1 * (V p).1 * ((U p).1 * (V p).1)ᴴ =
          (U p).1 * ((V p).1 * (V p).1ᴴ) * (U p).1ᴴ := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(V p).2.2]; simp [(U p).2.2]
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp U.continuous).mul
      (continuous_subtype_val.comp V.continuous)

omit [LocallyCompactSpace X] in
@[simp] theorem parametricUnitaryProductLoop_apply
    (U V : C(X × CircleOne, UnitaryMatrices n)) (p : X × CircleOne) :
    (parametricUnitaryProductLoop U V p).1 = (U p).1 * (V p).1 := rfl

/-- The literal constant identity loop. -/
def parametricUnitaryOneLoop : C(X × CircleOne, UnitaryMatrices n) :=
  ⟨fun _ => ⟨1, by constructor <;> simp⟩, continuous_const⟩

omit [LocallyCompactSpace X] in
@[simp] theorem parametricUnitaryOneLoop_apply (p : X × CircleOne) :
    (parametricUnitaryOneLoop (X := X) (n := n) p).1 = 1 := rfl

private def fullSwapIso : ProjectionIso
    (fullFamily (X × CircleOne) n) (fullFamily (X × CircleOne) n) :=
  ProjectionIso.refl (fullFamily (X × CircleOne) n)

private def fullSwap (p : X × CircleOne) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  stableSwapFin (fullSwapIso (X := X) (n := n)) p

omit [LocallyCompactSpace X] in
private theorem fullSwap_conjugate (p : X × CircleOne)
    (F : Matrix (Fin n) (Fin n) ℂ) :
    fullSwap (n := n) p * blockSum F 1 * fullSwap (n := n) p =
      blockSum (1 : Matrix (Fin n) (Fin n) ℂ) F := by
  have h := stableSwapFin_conjugate_full
    (fullSwapIso (X := X) (n := n)) p F
    (by simp [fullFamily_apply]) (by simp [fullFamily_apply])
  simpa [fullSwap, fullSwapIso, ProjectionIso.refl, fullFamily_apply] using h

private def productBlockHomotopy
    (U V : C(X × CircleOne, UnitaryMatrices n)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin (n + n)) (Fin (n + n)) ℂ) := by
  let e := fullSwapIso (X := X) (n := n)
  let q : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, X × CircleOne) :=
    ⟨fun p => (p.1.1, p.2), (continuous_fst.comp continuous_fst).prodMk continuous_snd⟩
  let U' := parametricUnitaryBlockLoop U (parametricUnitaryOneLoop (X := X) (n := n))
  let V' := parametricUnitaryBlockLoop V (parametricUnitaryOneLoop (X := X) (n := n))
  refine ⟨fun p => (U' (q p)).1 *
    (involutionPhase (stableSwapFin e (q p)) p.1.2 * (V' (q p)).1 *
      involutionPhaseInverse (stableSwapFin e (q p)) p.1.2), ?_⟩
  have hU : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      (U' (q p)).1) :=
    (continuous_subtype_val.comp U'.continuous).comp q.continuous
  have hV : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      (V' (q p)).1) :=
    (continuous_subtype_val.comp V'.continuous).comp q.continuous
  have hW : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      stableSwapFin e (q p)) :=
    (continuous_stableSwapFin e).comp q.continuous
  have hc : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      rotationCos p.1.2) :=
    continuous_rotationCos.comp (continuous_snd.comp continuous_fst)
  have hs : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      Complex.I * rotationSin p.1.2) :=
    continuous_const.mul
      (continuous_rotationSin.comp (continuous_snd.comp continuous_fst))
  have hphase : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      involutionPhase (stableSwapFin e (q p)) p.1.2) := by
    change Continuous (fun p => rotationCos p.1.2 •
      (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) +
        (Complex.I * rotationSin p.1.2) • stableSwapFin e (q p))
    exact (hc.smul continuous_const).add (hs.smul hW)
  have hphaseInv : Continuous (fun p : (X × Set.Icc (0 : ℝ) 1) × CircleOne =>
      involutionPhaseInverse (stableSwapFin e (q p)) p.1.2) := by
    change Continuous (fun p => rotationCos p.1.2 •
      (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) -
        (Complex.I * rotationSin p.1.2) • stableSwapFin e (q p))
    exact (hc.smul continuous_const).sub (hs.smul hW)
  exact hU.mul ((hphase.mul hV).mul hphaseInv)

omit [LocallyCompactSpace X] in
private theorem productBlockHomotopy_isUnit
    (U V : C(X × CircleOne, UnitaryMatrices n))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (productBlockHomotopy U V p) := by
  let e := fullSwapIso (X := X) (n := n)
  let q : X × CircleOne := (p.1.1, p.2)
  let U' := parametricUnitaryBlockLoop U (parametricUnitaryOneLoop (X := X) (n := n))
  let V' := parametricUnitaryBlockLoop V (parametricUnitaryOneLoop (X := X) (n := n))
  change IsUnit ((U' q).1 *
    (involutionPhase (stableSwapFin e q) p.1.2 * (V' q).1 *
      involutionPhaseInverse (stableSwapFin e q) p.1.2))
  have hU : IsUnit (U' q).1 :=
    isUnit_iff_exists_inv.mpr ⟨(U' q).1ᴴ, (U' q).2.2⟩
  have hV : IsUnit (V' q).1 :=
    isUnit_iff_exists_inv.mpr ⟨(V' q).1ᴴ, (V' q).2.2⟩
  have hP : IsUnit (involutionPhase (stableSwapFin e q) p.1.2) :=
    involutionPhase_isUnit _ (stableSwapFin_mul_self e q) _
  have hPinv : IsUnit (involutionPhaseInverse (stableSwapFin e q) p.1.2) :=
    isUnit_iff_exists_inv.mpr
      ⟨involutionPhase (stableSwapFin e q) p.1.2,
        involutionPhase_inverse_mul _ (stableSwapFin_mul_self e q) _⟩
  exact hU.mul ((hP.mul hV).mul hPinv)

omit [LocallyCompactSpace X] in
private theorem productBlockHomotopy_zero
    (U V : C(X × CircleOne, UnitaryMatrices n)) (p : X × CircleOne) :
    productBlockHomotopy U V
      ((p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2) =
      (parametricUnitaryBlockLoop (parametricUnitaryProductLoop U V)
        (parametricUnitaryOneLoop (X := X) (n := n)) p).1 := by
  change blockSum (U p).1 1 *
    (involutionPhase (fullSwap (n := n) p) 0 * blockSum (V p).1 1 *
      involutionPhaseInverse (fullSwap (n := n) p) 0) =
    blockSum ((U p).1 * (V p).1) 1
  simp only [involutionPhase_zero, involutionPhaseInverse_zero,
    Matrix.one_mul, Matrix.mul_one, blockSum_mul_blockSum]

omit [LocallyCompactSpace X] in
private theorem productBlockHomotopy_one
    (U V : C(X × CircleOne, UnitaryMatrices n)) (p : X × CircleOne) :
    productBlockHomotopy U V
      ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2) =
      (parametricUnitaryBlockLoop U V p).1 := by
  change blockSum (U p).1 1 *
    (involutionPhase (fullSwap (n := n) p) 1 * blockSum (V p).1 1 *
      involutionPhaseInverse (fullSwap (n := n) p) 1) =
    blockSum (U p).1 (V p).1
  rw [involutionPhase_conjugation_one,
    fullSwap_conjugate, blockSum_mul_blockSum,
    Matrix.mul_one, Matrix.one_mul]

variable [CompactSpace X]

/-- The reduced K₀ class of a pointwise product of genuine unitary
parametric loops is the sum of their reduced clutch classes. -/
theorem parametricLoopSphereProjection_adjoint_product_reducedKZero
    (U V : C(X × CircleOne, UnitaryMatrices n)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop (parametricUnitaryProductLoop U V))).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero =
      ((parametricLoopSphereProjection (parametricUnitaryAdjointLoop U)).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero) +
      ((parametricLoopSphereProjection (parametricUnitaryAdjointLoop V)).toKZero -
        (fullFamily (X × SphereTwo) n).toKZero) := by
  let H := productBlockHomotopy U V
  have hH : ∀ p, IsUnit (H p) := productBlockHomotopy_isUnit U V
  have hpolar := invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy H hH
  let U0 := parametricUnitaryBlockLoop (parametricUnitaryProductLoop U V)
    (parametricUnitaryOneLoop (X := X) (n := n))
  let U1 := parametricUnitaryBlockLoop U V
  have hzero : parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = U0 := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change polarUnitary
      (H ((p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      (U0 p).1
    rw [productBlockHomotopy_zero U V p]
    exact StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero.polarUnitary_eq_self_of_unitary (U0 p).1 (U0 p).2.1
  have hone : parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = U1 := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change polarUnitary
      (H ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      (U1 p).1
    rw [productBlockHomotopy_one U V p]
    exact StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero.polarUnitary_eq_self_of_unitary (U1 p).1 (U1 p).2.1
  rw [hzero, hone] at hpolar
  have hblock0 := parametricLoopSphereProjection_adjoint_blockFull_toKZero
    (parametricUnitaryProductLoop U V) U0 (by intro p; rfl)
  have hblock1 := parametricLoopSphereProjection_adjoint_blockSum_toKZero U V
  rw [hblock0, hblock1] at hpolar
  calc
    (parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (parametricUnitaryProductLoop U V))).toKZero -
          (fullFamily (X × SphereTwo) n).toKZero =
      ((parametricLoopSphereProjection
        (parametricUnitaryAdjointLoop (parametricUnitaryProductLoop U V))).toKZero +
          (fullFamily (X × SphereTwo) n).toKZero) -
        ((fullFamily (X × SphereTwo) n).toKZero +
          (fullFamily (X × SphereTwo) n).toKZero) := by abel
    _ = _ := by rw [hpolar]; abel

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
