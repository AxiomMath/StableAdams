module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.OfFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.RelativeGauge
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.HomotopyInvariance
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.ChangeOfFrames
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Independence of normalized hemisphere frames

The upper and lower relative gauges each contract through full unitary
matrix loops to the identity. Multiplying a transition by these two
homotopies gives an explicit invertible homotopy between the actual
transitions. The genuine finite Laurent spectral index is therefore
independent of the chosen normalized frames.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open scoped Matrix Matrix.Norms.Operator unitInterval

variable {X : Type} [TopologicalSpace X] {n : ℕ}

local instance : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The continuous matrix-valued product of the two gauge contractions
and the original actual hemisphere transition. -/
def parametricTransitionGaugeHomotopyRaw
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    C(I × (X × Circle), Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun tp =>
      lowerGaugeHomotopy Q z e₀ e₁ tp *
        parametricFullTransitionMatrix Q z e₀.upper e₀.lower tp.2 *
          (upperGaugeHomotopy Q z e₀ e₁ tp)ᴴ,
    (((lowerGaugeHomotopy Q z e₀ e₁).continuous_toFun.matrix_mul
      ((parametricFullTransitionMatrix Q z e₀.upper e₀.lower).continuous.comp
        continuous_snd)).matrix_mul
        (upperGaugeHomotopy Q z e₀ e₁).continuous_toFun.matrix_conjTranspose)⟩

/-- A continuous family of genuine matrix loops joining the second
transition to the first. -/
def parametricTransitionGaugeHomotopy
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    C(I, C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) :=
  (parametricTransitionGaugeHomotopyRaw Q z e₀ e₁).curry

/-- The initial loop is the transition of the second frame pair. -/
theorem parametricTransitionGaugeHomotopy_zero
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    parametricTransitionGaugeHomotopy Q z e₀ e₁ 0 =
      parametricFullTransitionMatrix Q z e₁.upper e₁.lower := by
  apply ContinuousMap.ext
  intro p
  change lowerGaugeHomotopy Q z e₀ e₁ (0, p) *
    parametricFullTransitionMatrix Q z e₀.upper e₀.lower p *
      (upperGaugeHomotopy Q z e₀ e₁ (0, p))ᴴ =
        parametricFullTransitionMatrix Q z e₁.upper e₁.lower p
  rw [(lowerGaugeHomotopy Q z e₀ e₁).apply_zero p,
    (upperGaugeHomotopy Q z e₀ e₁).apply_zero p]
  exact (parametricFullTransitionMatrix_change Q z e₀ e₁ p).symm

/-- The final loop is the transition of the first frame pair. -/
theorem parametricTransitionGaugeHomotopy_one
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    parametricTransitionGaugeHomotopy Q z e₀ e₁ 1 =
      parametricFullTransitionMatrix Q z e₀.upper e₀.lower := by
  apply ContinuousMap.ext
  intro p
  change lowerGaugeHomotopy Q z e₀ e₁ (1, p) *
    parametricFullTransitionMatrix Q z e₀.upper e₀.lower p *
      (upperGaugeHomotopy Q z e₀ e₁ (1, p))ᴴ =
        parametricFullTransitionMatrix Q z e₀.upper e₀.lower p
  rw [(lowerGaugeHomotopy Q z e₀ e₁).apply_one p,
    (upperGaugeHomotopy Q z e₀ e₁).apply_one p]
  simp

/-- Every intermediate loop is pointwise invertible. -/
theorem parametricTransitionGaugeHomotopy_isUnit
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z)
    (t : I) (p : X × Circle) :
    IsUnit (parametricTransitionGaugeHomotopy Q z e₀ e₁ t p) := by
  change IsUnit (lowerGaugeHomotopy Q z e₀ e₁ (t, p) *
    parametricFullTransitionMatrix Q z e₀.upper e₀.lower p *
      (upperGaugeHomotopy Q z e₀ e₁ (t, p))ᴴ)
  exact ((lowerGaugeHomotopy_isUnit Q z e₀ e₁ t p).mul
    (parametricFullTransitionMatrix_isUnit Q z e₀.upper e₀.lower p)).mul
      ((Matrix.isUnit_conjTranspose
        (upperGaugeHomotopy Q z e₀ e₁ (t, p))).mpr
          (upperGaugeHomotopy_isUnit Q z e₀ e₁ t p))

variable [T35Space X] [CompactSpace X]

private theorem matrixLoopSpectralIndex_congr
    (F G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The genuine parameterized hemisphere transition spectral index is
independent of the two normalized frame choices. -/
theorem parametricTransitionSpectralIndex_eq_of_normalized_frames
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e₀ e₁ : NormalizedParametricFrames Q z) :
    parametricTransitionSpectralIndex Q z e₀.upper e₀.lower =
      parametricTransitionSpectralIndex Q z e₁.upper e₁.lower := by
  let H := parametricTransitionGaugeHomotopy Q z e₀ e₁
  have hH : ∀ t : I, ∀ p, IsUnit (H t p) :=
    parametricTransitionGaugeHomotopy_isUnit Q z e₀ e₁
  calc
    parametricTransitionSpectralIndex Q z e₀.upper e₀.lower =
        matrixLoopSpectralIndex X (H 1) (hH 1) :=
      matrixLoopSpectralIndex_congr
        (parametricFullTransitionMatrix Q z e₀.upper e₀.lower) (H 1)
        (parametricFullTransitionMatrix_isUnit Q z e₀.upper e₀.lower)
        (hH 1) (parametricTransitionGaugeHomotopy_one Q z e₀ e₁).symm
    _ = matrixLoopSpectralIndex X (H 0) (hH 0) :=
      (matrixLoopSpectralIndex_eq_of_homotopy X H hH).symm
    _ = parametricTransitionSpectralIndex Q z e₁.upper e₁.lower :=
      matrixLoopSpectralIndex_congr (H 0)
        (parametricFullTransitionMatrix Q z e₁.upper e₁.lower)
        (hH 0) (parametricFullTransitionMatrix_isUnit Q z e₁.upper e₁.lower)
        (parametricTransitionGaugeHomotopy_zero Q z e₀ e₁)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
