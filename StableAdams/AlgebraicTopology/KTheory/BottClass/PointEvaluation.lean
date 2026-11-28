module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
public import StableAdams.Topology.Sphere.Hemisphere.HopfCoordinates
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.NoSection
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Point evaluation of the Bott class

At the north pole selected by the Hopf coordinate vector `(1,0)`, the Bott
matrix is the elementary rank-one projection. Consequently its point-evaluation
K₀ class is the scalar unit class. This identifies the constant part removed
by the pointed reduced Bott class; it does not prove that reduced class nonzero.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open scoped Matrix
open KTheory

private def northVector : Fin 2 → ℂ := ![1, 0]

private theorem northVector_ne_zero : northVector ≠ 0 := by
  intro h
  have h0 : (1 : ℂ) = 0 := by
    simpa [northVector] using congrFun h (0 : Fin 2)
  norm_num at h0

private def northPunctured : PuncturedComplexTwo :=
  ⟨northVector, northVector_ne_zero⟩

/-- The exact two-sphere point obtained from the first standard Hopf vector. -/
noncomputable def bottNorth : SphereTwo := hopfSphere northPunctured

/-- The Bott projection at the chosen north pole is diagonal of rank one. -/
theorem bottMatrix_north :
    bottMatrix bottNorth = !![(1 : ℂ), 0; 0, 0] := by
  rw [bottNorth, bottMatrix_hopfSphere]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [northPunctured, northVector, hopfOuter, hopfRadSq]

/-- At the north pole, the Bott projection cycle has scalar class `[1]`. -/
theorem pointEval_bottKZero_north :
    KZeroSpace.pointEval bottNorth bottKZero = KZero.unitClass ℂ := by
  change KZero.map (pointEvalCoeffHom bottNorth)
      (KZero.mk bottProjection.toCycle) = KZero.mk Cycle.one
  rw [KZero.map_mk]
  apply KZero.mk_eq_mk_of_rel
  apply Cycle.rel_of_rectMvN
  let v : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j => if j = 0 then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · have heval :
        (bottProjection.toCycle.map (pointEvalCoeffHom bottNorth)).proj =
          bottMatrix bottNorth := by
      ext i j
      rfl
    rw [heval, bottMatrix_north]
    change (vᴴ * v : Matrix (Fin 2) (Fin 2) ℂ) = !![(1 : ℂ), 0; 0, 0]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [v, Matrix.conjTranspose_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
  · change v * vᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ext i j
    fin_cases i
    fin_cases j
    simp [v, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- The scalar unit class becomes the constant rank-one projection on `S²`. -/
theorem constant_unitClass_eq_trivialLine :
    KZeroSpace.constant SphereTwo (KZero.unitClass ℂ) =
      (ProjectionFamily.trivial SphereTwo (Fin 1)).toKZero := by
  change KZero.map (constantCoeffHom SphereTwo) (KZero.mk Cycle.one) =
    KZero.mk (ProjectionFamily.trivial SphereTwo (Fin 1)).toCycle
  rw [KZero.map_mk, Cycle.map_one (constantCoeffHom SphereTwo) (by ext; rfl)]
  congr 1
  apply Cycle.eq_of_proj_eq
  ext i j x
  fin_cases i
  fin_cases j
  change (1 : ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
