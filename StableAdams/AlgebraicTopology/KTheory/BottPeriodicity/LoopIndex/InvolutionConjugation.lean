module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.StableSwap.InvolutionPhasePath
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Involution conjugation preserves the matrix-loop spectral index

A continuous parameter-only matrix involution is connected to the identity
through invertible complex phases. Conjugating an arbitrary invertible loop
along that path gives an explicit invertible loop homotopy.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open scoped Matrix Matrix.Norms.Operator unitInterval

variable {X : Type} [TopologicalSpace X] {k : ℕ}

local instance involutionConjugationMatrixTopology :
    TopologicalSpace (Matrix (Fin k) (Fin k) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin k) (Fin k) ℂ)).toUniformSpace.toTopologicalSpace

/-- Conjugation of a matrix loop by a parameter-only matrix involution. -/
def matrixLoopConjugateInvolution
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    C(X × Circle, Matrix (Fin k) (Fin k) ℂ) :=
  ⟨fun p => W p.1 * F p * W p.1, by
    have hW : Continuous (fun p : X × Circle => W p.1) :=
      W.continuous.comp continuous_fst
    exact (hW.mul F.continuous).mul hW⟩

/-- The complex phase conjugation, before currying into a loop homotopy. -/
def matrixLoopInvolutionConjugationRaw
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    C(I × (X × Circle), Matrix (Fin k) (Fin k) ℂ) :=
  ⟨fun tp => involutionPhase (W tp.2.1) tp.1 * F tp.2 *
      involutionPhaseInverse (W tp.2.1) tp.1, by
    have hW : Continuous (fun tp : I × (X × Circle) => W tp.2.1) :=
      W.continuous.comp (continuous_fst.comp continuous_snd)
    have hc : Continuous (fun tp : I × (X × Circle) =>
        rotationCos tp.1) :=
      continuous_rotationCos.comp continuous_fst
    have hs : Continuous (fun tp : I × (X × Circle) =>
        Complex.I * rotationSin tp.1) :=
      continuous_const.mul (continuous_rotationSin.comp continuous_fst)
    have hU : Continuous (fun tp : I × (X × Circle) =>
        involutionPhase (W tp.2.1) tp.1) :=
      (hc.smul continuous_const).add (hs.smul hW)
    have hV : Continuous (fun tp : I × (X × Circle) =>
        involutionPhaseInverse (W tp.2.1) tp.1) :=
      (hc.smul continuous_const).sub (hs.smul hW)
    exact (hU.mul (F.continuous.comp continuous_snd)).mul hV⟩

/-- A continuous family of matrix loops from `F` to its conjugate. -/
def matrixLoopInvolutionConjugation
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    C(I, C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :=
  (matrixLoopInvolutionConjugationRaw W F).curry

/-- The first loop of the phase conjugation is the original loop. -/
theorem matrixLoopInvolutionConjugation_zero
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    matrixLoopInvolutionConjugation W F 0 = F := by
  apply ContinuousMap.ext
  intro p
  change involutionPhase (W p.1) 0 * F p *
    involutionPhaseInverse (W p.1) 0 = F p
  simp

/-- The last loop is conjugation by the involution itself. -/
theorem matrixLoopInvolutionConjugation_one
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ)) :
    matrixLoopInvolutionConjugation W F 1 =
      matrixLoopConjugateInvolution W F := by
  apply ContinuousMap.ext
  intro p
  change involutionPhase (W p.1) 1 * F p *
    involutionPhaseInverse (W p.1) 1 = W p.1 * F p * W p.1
  exact involutionPhase_conjugation_one (W p.1) (F p)

/-- Every intermediate loop stays invertible. -/
theorem matrixLoopInvolutionConjugation_isUnit
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (hW : ∀ x, W x * W x = 1)
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p))
    (t : I) (p : X × Circle) :
    IsUnit (matrixLoopInvolutionConjugation W F t p) := by
  change IsUnit (involutionPhase (W p.1) t * F p *
    involutionPhaseInverse (W p.1) t)
  have hV : IsUnit (involutionPhaseInverse (W p.1) t) :=
    isUnit_iff_exists_inv.mpr
      ⟨involutionPhase (W p.1) t,
        involutionPhase_inverse_mul (W p.1) (hW p.1) t⟩
  exact ((involutionPhase_isUnit (W p.1) (hW p.1) t).mul (hF p)).mul hV

variable [T35Space X] [CompactSpace X]

private theorem matrixLoopSpectralIndex_congr
    (F G : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- Conjugation by any parameter-only continuous matrix involution preserves
the genuine representative-independent matrix-loop spectral index. -/
theorem matrixLoopSpectralIndex_conjugate_involution
    (W : C(X, Matrix (Fin k) (Fin k) ℂ))
    (hW : ∀ x, W x * W x = 1)
    (F : C(X × Circle, Matrix (Fin k) (Fin k) ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    matrixLoopSpectralIndex X
      (matrixLoopConjugateInvolution W F)
      (by
        intro p
        have hWu : IsUnit (W p.1) :=
          isUnit_iff_exists_inv.mpr ⟨W p.1, hW p.1⟩
        exact (hWu.mul (hF p)).mul hWu) =
    matrixLoopSpectralIndex X F hF := by
  let H := matrixLoopInvolutionConjugation W F
  have hH : ∀ t : I, ∀ p, IsUnit (H t p) :=
    matrixLoopInvolutionConjugation_isUnit W hW F hF
  calc
    matrixLoopSpectralIndex X
        (matrixLoopConjugateInvolution W F) _ =
      matrixLoopSpectralIndex X (H 1) (hH 1) :=
        matrixLoopSpectralIndex_congr _ _ _ _
          (matrixLoopInvolutionConjugation_one W F).symm
    _ = matrixLoopSpectralIndex X (H 0) (hH 0) :=
      (matrixLoopSpectralIndex_eq_of_homotopy X H hH).symm
    _ = matrixLoopSpectralIndex X F hF :=
      matrixLoopSpectralIndex_congr _ _ _ _
        (matrixLoopInvolutionConjugation_zero W F)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
