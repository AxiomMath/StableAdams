module

public import StableAdams.Topology.Circle.EuclideanSphere
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Homotopy.Product
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.DiskBoundaryHomotopy
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnFiberLoop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Induction step for free circle-loop contraction in finite SU

The checked SU disk factorization splits a loop into a disk boundary and a
fixed-column fiber loop. If all loops in the smaller SU(n) are homotopic to
identity, the original loop is homotopic to the constant at its chosen
boundary basepoint. Path connectedness is a separate obligation before
this becomes simple connectivity.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopFiberInduction

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnDiskFactorization
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUContractibleBoundaryHomotopy
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

/-- The first-column disk factorization and a smaller-rank loop
contraction produce a free nullhomotopy at the original loop basepoint. -/
theorem circleLoop_homotopic_basepoint_of_tail (n : ℕ) (hn : 1 ≤ n)
    (hsmall : ∀ f : C(CircleOne,
      Matrix.specialUnitaryGroup (Fin n) ℂ),
      f.Homotopic (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin n) ℂ)))
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) :
    A.Homotopic (ContinuousMap.const CircleOne
      (A (complexCircleToCircleOne 1))) := by
  let z₀ : CircleOne := complexCircleToCircleOne 1
  obtain ⟨V, D, hDfiber, hfactor, hV₀, _⟩ :=
    exists_diskSUFactorization n hn A
  let B : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    V.comp circleToDiskMap
  have hD : D.Homotopic (ContinuousMap.const CircleOne
      (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) :=
    fixedLoop_homotopic_one_of_tail n D hDfiber
      (hsmall (fixedLoopTail n D hDfiber))
  let m : C(Matrix.specialUnitaryGroup (Fin (1+n)) ℂ ×
      Matrix.specialUnitaryGroup (Fin (1+n)) ℂ,
      Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    ⟨fun p => p.1 * p.2, continuous_mul⟩
  have hpair : (B.prodMk D).Homotopic
      (B.prodMk (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))) := by
    obtain ⟨H⟩ := hD
    exact ⟨(ContinuousMap.Homotopy.refl B).prod H⟩
  have hmul := (ContinuousMap.Homotopic.refl m).comp hpair
  have hleft : m.comp (B.prodMk D) = A := by
    apply ContinuousMap.ext
    intro z
    exact hfactor z
  have hright : m.comp
      (B.prodMk (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ))) = B := by
    apply ContinuousMap.ext
    intro z
    exact mul_one (B z)
  rw [hleft, hright] at hmul
  have hB : B.Homotopic (ContinuousMap.const CircleOne (A z₀)) := by
    have h := suDiskBoundary_homotopic_at_circlePoint n V z₀
    change B.Homotopic
      (ContinuousMap.const CircleOne (V (circleToDisk z₀))) at h
    rw [hV₀] at h
    exact h
  exact hmul.trans hB

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUCircleLoopFiberInduction
