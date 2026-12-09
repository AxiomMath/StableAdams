module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.Density
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the family matrix-loop spectral index

The finite spectral index is constant inside an open convex neighborhood of
invertible loops. It therefore stays constant in every continuous family of
invertible loops over a preconnected parameter space. This concerns homotopies
of a specified loop; descent across different clutching presentations remains
separate.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator unitInterval

variable (X : Type*) [TopologicalSpace X] [T35Space X] [CompactSpace X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance loopIndexHomotopyMatrixTopology : TopologicalSpace (Matrix ι ι ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing (Matrix ι ι ℂ)).toUniformSpace.toTopologicalSpace

/-- Two loops inside one convex neighborhood consisting of units have the
same genuine `KZeroSpace` spectral index. -/
theorem matrixLoopSpectralIndex_eq_of_mem_convex_unit
    (U : Set C(X × Circle, Matrix ι ι ℂ))
    (hUopen : IsOpen U) (hUconvex : Convex ℝ U)
    (hUunit : ∀ H ∈ U, IsUnit H)
    (F G : C(X × Circle, Matrix ι ι ℂ))
    (hFU : F ∈ U) (hGU : G ∈ U)
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p)) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  obtain ⟨a, ha⟩ := exists_matrixLaurentEval_mem_open X F U hUopen hFU
  let PF : MatrixLaurentIndexPresentation X F := {
    U := U
    openU := hUopen
    convexU := hUconvex
    F_mem := hFU
    unitU := hUunit
    a := a
    a_mem := ha
  }
  let PG : MatrixLaurentIndexPresentation X G := {
    U := U
    openU := hUopen
    convexU := hUconvex
    F_mem := hGU
    unitU := hUunit
    a := a
    a_mem := ha
  }
  calc
    matrixLoopSpectralIndex X F hF = PF.value :=
      matrixLoopSpectralIndex_eq_presentation X F hF PF
    _ = PG.value := rfl
    _ = matrixLoopSpectralIndex X G hG :=
      (matrixLoopSpectralIndex_eq_presentation X G hG PG).symm

/-- The matrix-loop spectral index is constant in any continuous family of
invertible matrix loops over a preconnected parameter space. -/
theorem matrixLoopSpectralIndex_eq_of_preconnected_family
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (F : C(Y, C(X × Circle, Matrix ι ι ℂ)))
    (hF : ∀ y : Y, ∀ p, IsUnit (F y p))
    (y₀ y₁ : Y) :
    matrixLoopSpectralIndex X (F y₀) (hF y₀) =
      matrixLoopSpectralIndex X (F y₁) (hF y₁) := by
  let J : Y → KZeroSpace X := fun y => matrixLoopSpectralIndex X (F y) (hF y)
  have hJ : IsLocallyConstant J :=
    (IsLocallyConstant.iff_exists_open J).2 (by
      intro y
      obtain ⟨U, hUopen, hUconvex, hFU, hUunit⟩ :=
        exists_matrixLoop_convex_unit_neighborhood X (F y) (hF y)
      refine ⟨F ⁻¹' U, hUopen.preimage F.continuous, hFU, ?_⟩
      intro y' hy'
      exact matrixLoopSpectralIndex_eq_of_mem_convex_unit X U hUopen hUconvex
        hUunit (F y') (F y) hy' hFU (hF y') (hF y))
  exact hJ.apply_eq_of_preconnectedSpace y₀ y₁

/-- In particular, the genuine spectral index is invariant under a
continuous invertible homotopy of matrix loops. -/
theorem matrixLoopSpectralIndex_eq_of_homotopy
    (F : C(I, C(X × Circle, Matrix ι ι ℂ)))
    (hF : ∀ t : I, ∀ p, IsUnit (F t p)) :
    matrixLoopSpectralIndex X (F 0) (hF 0) =
      matrixLoopSpectralIndex X (F 1) (hF 1) :=
  matrixLoopSpectralIndex_eq_of_preconnected_family X F hF 0 1

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
