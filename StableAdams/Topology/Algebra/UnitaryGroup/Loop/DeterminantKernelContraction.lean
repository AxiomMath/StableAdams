module

public import StableAdams.Topology.Algebra.UnitaryGroup.Loop.Factorization
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional determinant-one kernel loop contraction in U(N), N≥2

The checked homeomorphism between the local determinant-one matrix subtype
and Mathlib SU(N) transports the finite-SU circle contraction to the
literal clutching-loop kernel used by the S² development.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryKernelLoop

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopAllRanks

/-- The actual SU loop corresponding to a unitary loop's determinant-one
remainder. -/
def specialKernelLoop (n : ℕ)
    (U : C(CircleOne, UnitaryMatrices (1+n))) :
    C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
  (⟨determinantOneUnitaryHomeomorph (1+n),
    (determinantOneUnitaryHomeomorph (1+n)).continuous⟩ :
    C(DeterminantOneUnitaryMatrices (1+n),
      Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)).comp
    (unitaryLoopDeterminantKernel n U)

/-- Every such SU loop contracts when the matrix size is at least two. -/
theorem specialKernelLoop_homotopic_one (n : ℕ) (hn : 1 ≤ n)
    (U : C(CircleOne, UnitaryMatrices (1+n))) :
    (specialKernelLoop n U).Homotopic
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) :=
  su_circleLoop_homotopic_one_of_two_le (1+n) (by omega)
    (specialKernelLoop n U)

/-- The literal determinant-one factor of any finite unitary circle loop
of size at least two contracts to its identity element. -/
theorem unitaryLoopDeterminantKernel_homotopic_one (n : ℕ)
    (hn : 1 ≤ n) (U : C(CircleOne, UnitaryMatrices (1+n))) :
    (unitaryLoopDeterminantKernel n U).Homotopic
      (ContinuousMap.const CircleOne (unitaryKernelOne n)) := by
  let e := determinantOneUnitaryHomeomorph (1+n)
  have h := (ContinuousMap.Homotopic.refl (⟨e.symm, e.symm.continuous⟩ :
      C(Matrix.specialUnitaryGroup (Fin (1+n)) ℂ,
        DeterminantOneUnitaryMatrices (1+n)))).comp
    (specialKernelLoop_homotopic_one n hn U)
  have hleft : (⟨e.symm, e.symm.continuous⟩ :
      C(Matrix.specialUnitaryGroup (Fin (1+n)) ℂ,
        DeterminantOneUnitaryMatrices (1+n))).comp (specialKernelLoop n U) =
      unitaryLoopDeterminantKernel n U := by
    apply ContinuousMap.ext
    intro z
    exact e.symm_apply_apply (unitaryLoopDeterminantKernel n U z)
  have hright : (⟨e.symm, e.symm.continuous⟩ :
      C(Matrix.specialUnitaryGroup (Fin (1+n)) ℂ,
        DeterminantOneUnitaryMatrices (1+n))).comp
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) =
      ContinuousMap.const CircleOne (unitaryKernelOne n) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    rfl
  rw [hleft, hright] at h
  exact h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryKernelLoop
