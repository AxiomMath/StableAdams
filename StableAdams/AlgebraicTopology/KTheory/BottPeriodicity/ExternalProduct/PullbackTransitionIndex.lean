module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.IdentityLoop
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Zero transition index for a first-factor pullback

A projection family pulled back from X to X × SphereTwo has the same
projection matrix on both hemispheres. Its two explicit normalized frames
are the projection itself, so their full transition is the identity matrix
loop and its checked spectral index is zero.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The first-factor projection has an identity frame on the upper hemisphere. -/
def firstPullbackUpperIso (P : ProjectionFamily X (Fin n)) (z : Equator) :
    ProjectionIso
      (((P.pullback (BottExternal.first X)).pullback (parametricUpperInclusion X)))
      ((((P.pullback (BottExternal.first X)).pullback
        (parametricEquatorSlice X z)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))) where
  hom p := P p.1
  continuous_hom := P.continuous.comp continuous_fst
  adjoint_mul p := by
    change (P p.1)ᴴ * P p.1 = P p.1
    rw [P.conjTranspose_eq p.1]
    exact P.mul_self p.1
  mul_adjoint p := by
    change P p.1 * (P p.1)ᴴ = P p.1
    rw [P.conjTranspose_eq p.1]
    exact P.mul_self p.1

/-- The first-factor projection has the same identity frame below. -/
def firstPullbackLowerIso (P : ProjectionFamily X (Fin n)) (z : Equator) :
    ProjectionIso
      (((P.pullback (BottExternal.first X)).pullback (parametricLowerInclusion X)))
      ((((P.pullback (BottExternal.first X)).pullback
        (parametricEquatorSlice X z)).pullback
          (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) where
  hom p := P p.1
  continuous_hom := P.continuous.comp continuous_fst
  adjoint_mul p := by
    change (P p.1)ᴴ * P p.1 = P p.1
    rw [P.conjTranspose_eq p.1]
    exact P.mul_self p.1
  mul_adjoint p := by
    change P p.1 * (P p.1)ᴴ = P p.1
    rw [P.conjTranspose_eq p.1]
    exact P.mul_self p.1

/-- Both constant-pullback frames equal the common projection at the anchor. -/
def firstPullbackFrames (P : ProjectionFamily X (Fin n)) (z : Equator) :
    NormalizedParametricFrames (P.pullback (BottExternal.first X)) z where
  upper := firstPullbackUpperIso P z
  lower := firstPullbackLowerIso P z
  upper_basepoint _ := rfl
  lower_basepoint _ := rfl

/-- The actual full transition of a first-factor pullback is the identity loop. -/
theorem firstPullbackFullTransition_eq_identity
    (P : ProjectionFamily X (Fin n)) (z : Equator) :
    parametricFullTransitionMatrix (P.pullback (BottExternal.first X)) z
        (firstPullbackUpperIso P z) (firstPullbackLowerIso P z) =
      identityMatrixLoop X n := by
  apply ContinuousMap.ext
  intro p
  change P p.1 * (P p.1)ᴴ + (1 - P p.1) = 1
  rw [P.conjTranspose_eq p.1, P.mul_self p.1]
  abel

private theorem matrixLoopSpectralIndex_congr {m : ℕ}
    [T35Space X] [CompactSpace X]
    (F G : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The canonical transition index vanishes on every first-factor pullback. -/
theorem firstPullback_canonicalIndex_zero
    [T35Space X] [CompactSpace X]
    (P : ProjectionFamily X (Fin n)) (z : Equator) :
    canonicalParametricTransitionIndex (P.pullback (BottExternal.first X)) z = 0 := by
  let Q := P.pullback (BottExternal.first X)
  let e := firstPullbackFrames P z
  have hframe :
      canonicalParametricTransitionIndex Q z =
        parametricTransitionSpectralIndex Q z e.upper e.lower :=
    canonicalParametricTransitionIndex_eq Q z e
  have hloop :
      parametricFullTransitionMatrix Q z e.upper e.lower = identityMatrixLoop X n :=
    firstPullbackFullTransition_eq_identity P z
  calc
    canonicalParametricTransitionIndex Q z =
        parametricTransitionSpectralIndex Q z e.upper e.lower := hframe
    _ = matrixLoopSpectralIndex X
          (parametricFullTransitionMatrix Q z e.upper e.lower)
          (parametricFullTransitionMatrix_isUnit Q z e.upper e.lower) := rfl
    _ = matrixLoopSpectralIndex X (identityMatrixLoop X n)
          (identityMatrixLoop_unit X n) :=
      matrixLoopSpectralIndex_congr
        (parametricFullTransitionMatrix Q z e.upper e.lower)
        (identityMatrixLoop X n)
        (parametricFullTransitionMatrix_isUnit Q z e.upper e.lower)
        (identityMatrixLoop_unit X n) hloop
    _ = 0 := matrixLoopSpectralIndex_identity_zero X n

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
