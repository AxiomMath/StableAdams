module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.LoopProjectionFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.PolarNormalization
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.ContinuousMap.Units
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.LaurentRepresentative
import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.AdjointHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From a genuine matrix loop to the adjointed polar clutch

The representative-independent spectral index is defined on loops over the
complex unit circle. The actual parametric sphere clutch is defined on the
literal Euclidean one-sphere. These maps fix the exact coordinate change and
prepare an invertible straight-line homotopy to a finite Laurent loop.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

local instance : TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- Change the loop coordinate from the literal Euclidean circle to the
complex unit circle, retaining the external parameter. -/
def matrixLoopCircleOneToComplex : C(X × CircleOne, X × Circle) :=
  ⟨fun p => (p.1, complexCircleToCircleOne.symm p.2),
    continuous_fst.prodMk
      (complexCircleToCircleOne.symm.continuous.comp continuous_snd)⟩

/-- Transport a continuous matrix loop to the literal circle used by the
sphere clutch projection. -/
def matrixLoopOnCircleOne
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) :
    C(X × CircleOne, Matrix (Fin n) (Fin n) ℂ) :=
  F.comp matrixLoopCircleOneToComplex

@[simp] theorem matrixLoopOnCircleOne_apply
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (p : X × CircleOne) :
    matrixLoopOnCircleOne F p =
      F (p.1, complexCircleToCircleOne.symm p.2) := rfl

/-- Pointwise invertibility survives the exact circle coordinate change. -/
theorem matrixLoopOnCircleOne_isUnit
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (p : X × CircleOne) :
    IsUnit (matrixLoopOnCircleOne F p) :=
  hF (p.1, complexCircleToCircleOne.symm p.2)

/-- The polar-normalized unitary loop of an invertible complex-circle matrix
family, in the literal clutch-circle coordinate. -/
def matrixLoopPolarOnCircleOne
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    C(X × CircleOne, UnitaryMatrices n) :=
  polarUnitaryMatrixFamily (matrixLoopOnCircleOne F)
    (matrixLoopOnCircleOne_isUnit F hF)

/-- The straight line from a complex-circle matrix loop to a finite
Laurent evaluation, transported to the literal clutch circle. -/
def matrixLoopLaurentStraightLineOnCircleOne
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) :
    C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin n) (Fin n) ℂ) := by
  let q : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, X × Circle) :=
    ⟨fun p => (p.1.1, complexCircleToCircleOne.symm p.2),
      (continuous_fst.comp continuous_fst).prodMk
        (complexCircleToCircleOne.symm.continuous.comp continuous_snd)⟩
  let hF : C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin n) (Fin n) ℂ) := F.comp q
  let hA : C((X × Set.Icc (0 : ℝ) 1) × CircleOne,
      Matrix (Fin n) (Fin n) ℂ) := (matrixLaurentEval X a).comp q
  let t : C((X × Set.Icc (0 : ℝ) 1) × CircleOne, ℝ) :=
    ⟨fun p => (p.1.2 : ℝ),
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)⟩
  exact hF + t • (hA - hF)

@[simp] theorem matrixLoopLaurentStraightLineOnCircleOne_apply
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    matrixLoopLaurentStraightLineOnCircleOne F a p =
      F (p.1.1, complexCircleToCircleOne.symm p.2) +
        (p.1.2 : ℝ) •
          (matrixLaurentEval X a (p.1.1, complexCircleToCircleOne.symm p.2) -
            F (p.1.1, complexCircleToCircleOne.symm p.2)) := rfl

@[simp] theorem matrixLoopLaurentStraightLineOnCircleOne_zero
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (x : X) (u : CircleOne) :
    matrixLoopLaurentStraightLineOnCircleOne F a
      ((x, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), u) =
      matrixLoopOnCircleOne F (x, u) := by
  simp [matrixLoopLaurentStraightLineOnCircleOne_apply]

@[simp] theorem matrixLoopLaurentStraightLineOnCircleOne_one
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (x : X) (u : CircleOne) :
    matrixLoopLaurentStraightLineOnCircleOne F a
      ((x, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), u) =
      matrixLoopOnCircleOne (matrixLaurentEval X a) (x, u) := by
  simp [matrixLoopLaurentStraightLineOnCircleOne_apply]

/-- An invertible complex-circle straight line remains invertible after
transport to the literal circle. -/
theorem matrixLoopLaurentStraightLineOnCircleOne_isUnit
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      IsUnit (F + t • (matrixLaurentEval X a - F)))
    (p : (X × Set.Icc (0 : ℝ) 1) × CircleOne) :
    IsUnit (matrixLoopLaurentStraightLineOnCircleOne F a p) := by
  have ht := h (p.1.2 : ℝ) p.1.2.property
  have hp := (ContinuousMap.isUnit_iff_forall_isUnit _).mp ht
    (p.1.1, complexCircleToCircleOne.symm p.2)
  simpa only [matrixLoopLaurentStraightLineOnCircleOne_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply] using hp

variable [T35Space X] [CompactSpace X] [LocallyCompactSpace X]

/-- Any invertible matrix loop has a finite Laurent representative with
both the same canonical spectral index and the same genuine adjointed polar
clutch class. The finite Laurent clutch calculation remains a separate step. -/
theorem exists_laurent_polar_clutch_reduction
    (F : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) :
    ∃ a : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ),
      ∃ ha : ∀ p, IsUnit (matrixLaurentEval X a p),
        matrixLoopSpectralIndex X F hF =
          matrixLaurentSpectralIndex X a ha ∧
        (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (matrixLoopPolarOnCircleOne F hF))).toKZero =
        (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha))).toKZero := by
  obtain ⟨a, ha, hline, hindex⟩ :=
    exists_laurent_homotopy_computing_matrixLoopSpectralIndex X F hF
  refine ⟨a, ha, hindex, ?_⟩
  let H := matrixLoopLaurentStraightLineOnCircleOne F a
  have hH : ∀ p, IsUnit (H p) :=
    matrixLoopLaurentStraightLineOnCircleOne_isUnit F a hline
  have hc :=
    invertibleMatrixLoopSphereProjection_adjoint_toKZero_homotopy H hH
  have hzero :
      parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
        (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        matrixLoopPolarOnCircleOne F hF := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
      (H ((p.1, (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary (matrixLoopOnCircleOne F p)
    rw [matrixLoopLaurentStraightLineOnCircleOne_zero]
  have hone :
      parametricUnitaryLoopTimeSlice (polarUnitaryMatrixFamily H hH)
        (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
        matrixLoopPolarOnCircleOne (matrixLaurentEval X a) ha := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
      (H ((p.1, (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)), p.2)) =
      StableAdams.SphereKTheory.ComplexTopologicalKTheory.polarUnitary
        (matrixLoopOnCircleOne (matrixLaurentEval X a) p)
    rw [matrixLoopLaurentStraightLineOnCircleOne_one]
  simpa only [hzero, hone] using hc

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
