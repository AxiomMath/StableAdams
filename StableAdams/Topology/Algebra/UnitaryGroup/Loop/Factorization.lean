module

public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSplitting
public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Circle.WindingNumber
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Homotopy.Product
import StableAdams.Topology.Circle.WindingHomotopyInvariance
import StableAdams.Topology.Circle.EuclideanSimplyConnectedTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unitary loops split into determinant and determinant-one factors

The diagonal determinant section produces an exact factorization of every
finite unitary matrix. If the corresponding special unitary group is simply
connected, its loop factor contracts and the determinant loop determines
the matrix-loop homotopy class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

/-- Assemble a circle entry and determinant-one finite unitary matrix. -/
def unitaryAssemble (n : ℕ) :
    C(Circle × DeterminantOneUnitaryMatrices (1 + n),
      UnitaryMatrices (1 + n)) := by
  refine ⟨fun zk => UnitaryMatrices.mul (unitaryDiagonal n zk.1) zk.2.1, ?_⟩
  apply Continuous.subtype_mk
  change Continuous (fun zk : Circle × DeterminantOneUnitaryMatrices (1 + n) =>
    (unitaryDiagonal n zk.1).1 * zk.2.1.1)
  have hd : Continuous (fun zk : Circle × DeterminantOneUnitaryMatrices (1 + n) =>
      (unitaryDiagonal n zk.1).1) :=
    ((continuous_unitaryDiagonal n).comp continuous_fst).subtype_val
  have hk : Continuous (fun zk : Circle × DeterminantOneUnitaryMatrices (1 + n) =>
      (zk.2.1.1 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ)) := by
    fun_prop
  exact hd.matrix_mul hk

/-- The determinant-one kernel and its diagonal determinant reconstruct
the original unitary matrix exactly. -/
theorem unitaryAssemble_kernel (n : ℕ) (U : UnitaryMatrices (1 + n)) :
    unitaryAssemble n (U.detCircle, unitaryDeterminantKernel n U) = U := by
  apply Subtype.ext
  change (unitaryDiagonal n U.detCircle).1 *
    ((unitaryDiagonal n U.detCircle).1ᴴ * U.1) = U.1
  rw [← Matrix.mul_assoc, (unitaryDiagonal n U.detCircle).2.2, Matrix.one_mul]

/-- The identity is a determinant-one finite unitary matrix. -/
def unitaryKernelOne (n : ℕ) :
    DeterminantOneUnitaryMatrices (1 + n) := by
  refine ⟨UnitaryMatrices.one (1 + n), ?_⟩
  apply Circle.ext
  change (1 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ).det = 1
  simp

/-- Assembling with a trivial kernel gives precisely the diagonal section. -/
theorem unitaryAssemble_kernelOne (n : ℕ) (z : Circle) :
    unitaryAssemble n (z, unitaryKernelOne n) = unitaryDiagonal n z := by
  apply Subtype.ext
  change (unitaryDiagonal n z).1 *
    (1 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ) = _
  simp

/-- If the special-unitary factor is simply connected, a unitary loop is
homotopic to the diagonal loop of its determinant in exactly the same
matrix size. -/
theorem unitaryLoop_homotopic_diagonal_of_suSimplyConnected (n : ℕ)
    [SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)]
    (U : C(CircleOne, UnitaryMatrices (1 + n))) :
    U.Homotopic
      (unitaryDiagonalLoop n (unitaryLoopDeterminant U)) := by
  letI : SimplyConnectedSpace (DeterminantOneUnitaryMatrices (1 + n)) :=
    (determinantOneUnitaryHomeomorph (1 + n)).toHomotopyEquiv.simplyConnectedSpace
  let d : C(CircleOne, Circle) := unitaryLoopDeterminant U
  let k : C(CircleOne, DeterminantOneUnitaryMatrices (1 + n)) :=
    unitaryLoopDeterminantKernel n U
  have hk : k.Homotopic (ContinuousMap.const CircleOne (unitaryKernelOne n)) :=
    circleOneMap_homotopic_anyConst_of_simplyConnected k (unitaryKernelOne n)
  have hp : (d.prodMk k).Homotopic
      (d.prodMk (ContinuousMap.const CircleOne (unitaryKernelOne n))) := by
    obtain ⟨Hk⟩ := hk
    exact ⟨(ContinuousMap.Homotopy.refl d).prod Hk⟩
  have ha : ((unitaryAssemble n).comp (d.prodMk k)).Homotopic
      ((unitaryAssemble n).comp
        (d.prodMk (ContinuousMap.const CircleOne (unitaryKernelOne n)))) := by
    obtain ⟨Hp⟩ := hp
    exact ⟨(ContinuousMap.Homotopy.refl (unitaryAssemble n)).comp Hp⟩
  have hleft : (unitaryAssemble n).comp (d.prodMk k) = U := by
    apply ContinuousMap.ext
    intro z
    exact unitaryAssemble_kernel n (U z)
  have hright : (unitaryAssemble n).comp
      (d.prodMk (ContinuousMap.const CircleOne (unitaryKernelOne n))) =
        unitaryDiagonalLoop n d := by
    apply ContinuousMap.ext
    intro z
    exact unitaryAssemble_kernelOne n (d z)
  rw [hleft, hright] at ha
  exact ha

/-- Under simple connectivity of the special-unitary factor, homotopic
determinant loops give homotopic equal-size finite-unitary loops. -/
theorem unitaryLoops_homotopic_of_determinants_homotopic
    (n : ℕ)
    [SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)]
    (U V : C(CircleOne, UnitaryMatrices (1 + n)))
    (h : (unitaryLoopDeterminant U).Homotopic
      (unitaryLoopDeterminant V)) :
    U.Homotopic V := by
  have hdiag : (unitaryDiagonalLoop n (unitaryLoopDeterminant U)).Homotopic
      (unitaryDiagonalLoop n (unitaryLoopDeterminant V)) :=
    (ContinuousMap.Homotopic.refl (unitaryDiagonalSection n)).comp h
  exact (unitaryLoop_homotopic_diagonal_of_suSimplyConnected n U).trans
    (hdiag.trans (unitaryLoop_homotopic_diagonal_of_suSimplyConnected n V).symm)

/-- Under simple connectivity of the special-unitary factor, equality of
scalar determinant winding yields an equal-size unitary-loop homotopy. -/
theorem unitaryLoops_homotopic_of_determinant_winding_eq
    (n : ℕ)
    [SimplyConnectedSpace (Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)]
    (U V : C(CircleOne, UnitaryMatrices (1 + n)))
    (h : ScalarWinding.winding
      (circleOneLoopToComplexCircle (unitaryLoopDeterminant U)) =
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant V))) :
    U.Homotopic V := by
  let f := circleOneLoopToComplexCircle (unitaryLoopDeterminant U)
  let g := circleOneLoopToComplexCircle (unitaryLoopDeterminant V)
  have hf : f.Homotopic (ScalarWinding.powerLoop (ScalarWinding.winding f)) :=
    (ScalarWinding.homotopic_powerLoop_iff f (ScalarWinding.winding f)).2 rfl
  have hg : g.Homotopic (ScalarWinding.powerLoop (ScalarWinding.winding f)) :=
    (ScalarWinding.homotopic_powerLoop_iff g (ScalarWinding.winding f)).2 h.symm
  have hdet : (unitaryLoopDeterminant U).Homotopic
      (unitaryLoopDeterminant V) :=
    circleOneMaps_homotopic_of_complexPullbacks (hf.trans hg.symm)
  exact unitaryLoops_homotopic_of_determinants_homotopic n U V hdet

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
