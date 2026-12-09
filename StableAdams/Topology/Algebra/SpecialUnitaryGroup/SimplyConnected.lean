module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Circle.EuclideanSimplyConnectedTarget
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.SU2Sphere
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.LoopContractionInduction
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.PathConnectedInduction
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# All finite SU groups of size at least two are path connected and circle-loop trivial

The two induction steps are paired: path connectedness moves the constant
value of a freely contracted circle loop to the identity, and the circle
step supplies the next-rank nullhomotopy after fixed-column factorization.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopAllRanks

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SU2Sphere
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopFiberInduction
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUPathConnectedStep

private def ConnectedAndLoops (m : ℕ) : Prop :=
  PathConnectedSpace (Matrix.specialUnitaryGroup (Fin m) ℂ) ∧
    ∀ A : C(CircleOne, Matrix.specialUnitaryGroup (Fin m) ℂ),
      A.Homotopic (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin m) ℂ))

private theorem connectedAndLoops_succ (n : ℕ) (hn : 1 ≤ n)
    (h : ConnectedAndLoops n) : ConnectedAndLoops (1+n) := by
  rcases h with ⟨hpc, hloop⟩
  letI : PathConnectedSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := hpc
  have hpcBig : PathConnectedSpace
      (Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    pathConnectedSpace_succ_of_tail n hn
  refine ⟨hpcBig, ?_⟩
  intro A
  have hbase := circleLoop_homotopic_basepoint_of_tail n hn hloop A
  letI : PathConnectedSpace (Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    hpcBig
  have j : Joined (A (complexCircleToCircleOne 1))
      (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    PathConnectedSpace.joined _ _
  have hc : (ContinuousMap.const CircleOne (A (complexCircleToCircleOne 1))).Homotopic
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) :=
    ⟨j.somePath.toHomotopyConst⟩
  exact hbase.trans hc

/-- The paired induction at every finite rank at least two. -/
theorem connectedAndLoops_two_add (k : ℕ) : ConnectedAndLoops (2+k) := by
  induction k with
  | zero =>
      letI : SimplyConnectedSpace
          (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
        simplyConnectedSpace_su2
      refine ⟨inferInstance, ?_⟩
      intro A
      exact circleOneMap_homotopic_anyConst_of_simplyConnected A 1
  | succ k ih =>
      have h := connectedAndLoops_succ (2+k) (by omega) ih
      have heq : 2 + Nat.succ k = 1 + (2+k) := by omega
      exact heq.symm ▸ h

/-- Both conclusions for every finite rank at least two, independent of a
particular arithmetic presentation of the matrix size. -/
theorem connectedAndLoops_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    ConnectedAndLoops m := by
  let k := m - 2
  have hsize : 2 + k = m := by omega
  exact hsize ▸ connectedAndLoops_two_add k

/-- Every literal Euclidean-circle loop in SU(m), `m≥2`, contracts to the
identity loop. -/
theorem su_circleLoop_homotopic_one_of_two_le (m : ℕ) (hm : 2 ≤ m)
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin m) ℂ)) :
    A.Homotopic (ContinuousMap.const CircleOne
      (1 : Matrix.specialUnitaryGroup (Fin m) ℂ)) :=
  (connectedAndLoops_of_two_le m hm).2 A

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopAllRanks
