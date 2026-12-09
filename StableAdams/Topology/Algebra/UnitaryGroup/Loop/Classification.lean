module

public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Circle.WindingNumber
public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSection
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Homotopy.Product
import StableAdams.Topology.Circle.WindingHomotopyInvariance
import StableAdams.Topology.Circle.EuclideanSimplyConnectedTarget
import StableAdams.Topology.Algebra.UnitaryGroup.Loop.DeterminantKernelContraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional determinant winding classification in unitary sizes at least two

The finite SU circle-loop contraction removes the simple-connectivity
assumption from the exact equal-size unitary loop classification for
matrix sizes `1+n`, `1≤n`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryLoopClassification

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryKernelLoop

/-- A unitary loop is homotopic to the diagonal loop of its determinant
without an external SU simply-connectedness assumption, for size at least two. -/
theorem unitaryLoop_homotopic_diagonal (n : ℕ) (hn : 1 ≤ n)
    (U : C(CircleOne, UnitaryMatrices (1+n))) :
    U.Homotopic (unitaryDiagonalLoop n (unitaryLoopDeterminant U)) := by
  let d : C(CircleOne, Circle) := unitaryLoopDeterminant U
  let k : C(CircleOne, DeterminantOneUnitaryMatrices (1+n)) :=
    unitaryLoopDeterminantKernel n U
  have hk : k.Homotopic
      (ContinuousMap.const CircleOne (unitaryKernelOne n)) :=
    unitaryLoopDeterminantKernel_homotopic_one n hn U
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

/-- Homotopic determinant loops give homotopic unitary loops in every
matrix size at least two. -/
theorem unitaryLoops_homotopic_of_determinants_homotopic
    (n : ℕ) (hn : 1 ≤ n)
    (U V : C(CircleOne, UnitaryMatrices (1+n)))
    (h : (unitaryLoopDeterminant U).Homotopic
      (unitaryLoopDeterminant V)) : U.Homotopic V := by
  have hdiag : (unitaryDiagonalLoop n (unitaryLoopDeterminant U)).Homotopic
      (unitaryDiagonalLoop n (unitaryLoopDeterminant V)) :=
    (ContinuousMap.Homotopic.refl (unitaryDiagonalSection n)).comp h
  exact (unitaryLoop_homotopic_diagonal n hn U).trans
    (hdiag.trans (unitaryLoop_homotopic_diagonal n hn V).symm)

/-- Equal determinant winding classifies equal-size unitary circle loops
for every matrix size at least two. -/
theorem unitaryLoops_homotopic_iff_determinant_winding_eq
    (n : ℕ) (hn : 1 ≤ n)
    (U V : C(CircleOne, UnitaryMatrices (1+n))) :
    U.Homotopic V ↔
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant U)) =
      ScalarWinding.winding
        (circleOneLoopToComplexCircle (unitaryLoopDeterminant V)) := by
  constructor
  · intro h
    have hd : (unitaryLoopDeterminant U).Homotopic
        (unitaryLoopDeterminant V) :=
      (ContinuousMap.Homotopic.refl (unitaryDeterminant (1+n))).comp h
    have hc := hd.comp
      (ContinuousMap.Homotopic.refl
        (⟨complexCircleToCircleOne, complexCircleToCircleOne.continuous⟩ :
          C(Circle, CircleOne)))
    exact ScalarWinding.winding_eq_of_homotopic hc
  · intro h
    let f := circleOneLoopToComplexCircle (unitaryLoopDeterminant U)
    let g := circleOneLoopToComplexCircle (unitaryLoopDeterminant V)
    have hf : f.Homotopic
        (ScalarWinding.powerLoop (ScalarWinding.winding f)) :=
      (ScalarWinding.homotopic_powerLoop_iff f
        (ScalarWinding.winding f)).2 rfl
    have hg : g.Homotopic
        (ScalarWinding.powerLoop (ScalarWinding.winding f)) :=
      (ScalarWinding.homotopic_powerLoop_iff g
        (ScalarWinding.winding f)).2 h.symm
    have hdet : (unitaryLoopDeterminant U).Homotopic
        (unitaryLoopDeterminant V) :=
      circleOneMaps_homotopic_of_complexPullbacks (hf.trans hg.symm)
    exact unitaryLoops_homotopic_of_determinants_homotopic n hn U V hdet

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitaryLoopClassification
