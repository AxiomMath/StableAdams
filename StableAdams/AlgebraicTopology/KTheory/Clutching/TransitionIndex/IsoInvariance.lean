module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.FrameTransport
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.InvolutionConjugation
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.IdentityLoop
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Additivity
import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.StableConjugacy
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Canonical parametric transition index is invariant under projection isomorphism

The stable rectangular swap identifies the two actual transition loops
after adding constant identity blocks. Its complex phase homotopy preserves
the spectral index. Diagonal additivity and identity normalization remove
the added blocks.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]
variable {m n : ℕ}
variable {P : ProjectionFamily (X × SphereTwo) (Fin m)}
variable {Q : ProjectionFamily (X × SphereTwo) (Fin n)}

local instance isoIndexMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

private theorem matrixLoopSpectralIndex_congr {k : ℕ}
    (F G : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The full transition loops of isomorphic finite projection families
have equal genuine spectral indices for any transported normalized frames. -/
theorem parametricTransitionSpectralIndex_transport
    (e : ProjectionIso P Q) (z : Equator)
    (fP : NormalizedParametricFrames P z) :
    parametricTransitionSpectralIndex Q z
      (fP.transport e z).upper (fP.transport e z).lower =
      parametricTransitionSpectralIndex P z fP.upper fP.lower := by
  let FP := parametricFullTransitionMatrix P z fP.upper fP.lower
  let FQ := parametricFullTransitionMatrix Q z
    (fP.transport e z).upper (fP.transport e z).lower
  let W := parametricSliceStableSwap e z
  let IM := identityMatrixLoop X m
  let IN := identityMatrixLoop X n
  let SW := matrixLoopDiagonal X FP IN
  let TW := matrixLoopDiagonal X IM FQ
  have hFP : ∀ p, IsUnit (FP p) :=
    parametricFullTransitionMatrix_isUnit P z fP.upper fP.lower
  have hFQ : ∀ p, IsUnit (FQ p) :=
    parametricFullTransitionMatrix_isUnit Q z
      (fP.transport e z).upper (fP.transport e z).lower
  have hIM : ∀ p, IsUnit (IM p) := identityMatrixLoop_unit X m
  have hIN : ∀ p, IsUnit (IN p) := identityMatrixLoop_unit X n
  have hSW : ∀ p, IsUnit (SW p) :=
    matrixLoopDiagonal_isUnit X FP IN hFP hIN
  have hTW : ∀ p, IsUnit (TW p) :=
    matrixLoopDiagonal_isUnit X IM FQ hIM hFQ
  have hW : ∀ x, W x * W x = 1 := by
    intro x
    exact stableSwapFin_mul_self (parametricSliceIso e z) x
  have hconj : matrixLoopConjugateInvolution W SW = TW := by
    apply ContinuousMap.ext
    intro p
    exact parametricFullTransitionMatrix_stable_conjugate e z fP p
  have hCW : ∀ p, IsUnit (matrixLoopConjugateInvolution W SW p) := by
    intro p
    have hWu : IsUnit (W p.1) :=
      isUnit_iff_exists_inv.mpr ⟨W p.1, hW p.1⟩
    exact (hWu.mul (hSW p)).mul hWu
  change matrixLoopSpectralIndex X FQ hFQ =
    matrixLoopSpectralIndex X FP hFP
  calc
    matrixLoopSpectralIndex X FQ hFQ =
        matrixLoopSpectralIndex X TW hTW := by
      rw [matrixLoopSpectralIndex_diagonal X IM FQ hIM hFQ,
        matrixLoopSpectralIndex_identity_zero X m]
      simp
    _ = matrixLoopSpectralIndex X
          (matrixLoopConjugateInvolution W SW) hCW :=
      matrixLoopSpectralIndex_congr TW _ hTW hCW hconj.symm
    _ = matrixLoopSpectralIndex X SW hSW :=
      matrixLoopSpectralIndex_conjugate_involution W hW SW hSW
    _ = matrixLoopSpectralIndex X FP hFP := by
      rw [matrixLoopSpectralIndex_diagonal X FP IN hFP hIN,
        matrixLoopSpectralIndex_identity_zero X n]
      simp

/-- The frame-independent transition index is invariant under an arbitrary
rectangular projection isomorphism, including a change of ambient size. -/
theorem canonicalParametricTransitionIndex_iso
    (e : ProjectionIso P Q) (z : Equator) :
    canonicalParametricTransitionIndex Q z =
      canonicalParametricTransitionIndex P z := by
  let fP := Classical.choice (nonempty_normalizedParametricFrames P z)
  let fQ := fP.transport e z
  calc
    canonicalParametricTransitionIndex Q z =
        parametricTransitionSpectralIndex Q z fQ.upper fQ.lower :=
      canonicalParametricTransitionIndex_eq Q z fQ
    _ = parametricTransitionSpectralIndex P z fP.upper fP.lower :=
      parametricTransitionSpectralIndex_transport e z fP
    _ = canonicalParametricTransitionIndex P z :=
      (canonicalParametricTransitionIndex_eq P z fP).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
