module

public import StableAdams.Topology.Circle.DiskExtension
public import StableAdams.Topology.Circle.EuclideanSphere
public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnFiber
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnBoundaryReduction
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnTransportNormalization
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnDiskFilling
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Factor an SU circle loop into a disk boundary and a smaller-rank loop

The actual first-column disk filling and unitary transport are corrected
to a special-unitary disk family. On the boundary, its quotient with the
original loop fixes the first standard column, so it belongs to the
checked SU(n) fiber of SU(1+n).
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnDiskFactorization

open Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFirstColumnDiskFilling
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnNormalizedTransportSucc
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnBoundaryReductionSucc
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc

/-- The exact circle inclusion as a bundled continuous map. -/
def circleToDiskMap : C(CircleOne, DiskTwo) :=
  ⟨circleToDisk, continuous_circleToDisk⟩

/-- Every circle loop in SU(1+n), n≥1, is the boundary of an SU disk
family multiplied by a circle loop in the checked SU(n) first-column fiber.
The SU disk family agrees with the original loop at the chosen boundary
basepoint. -/
theorem exists_diskSUFactorization (n : ℕ) (hn : 1 ≤ n)
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) :
    ∃ V : C(DiskTwo, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ),
    ∃ D : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ),
      (∀ z, FixesFirstColumn n (D z)) ∧
      (∀ z, V (circleToDisk z) * D z = A z) ∧
      V (circleToDisk (complexCircleToCircleOne 1)) =
        A (complexCircleToCircleOne 1) ∧
      D (complexCircleToCircleOne 1) = 1 := by
  let z₀ : CircleOne := complexCircleToCircleOne 1
  let x₀ : DiskTwo := circleToDisk z₀
  obtain ⟨F, hF, hboundary, T, hT⟩ :=
    exists_firstColumnUnitaryDiskTransport n hn A
  let N : C(DiskTwo, Matrix.unitaryGroup (Fin (1+n)) ℂ) :=
    normalizeTransport n T x₀
  have hN : ∀ x, (N x).1 *ᵥ F x₀ = F x :=
    normalizeTransport_mulVec n F T x₀ hT
  let g₀ := A z₀
  have hF₀ : F x₀ = fun i => g₀.1 i 0 := hboundary z₀
  have hN' : ∀ x, (N x).1 *ᵥ (fun i => g₀.1 i 0) = F x := by
    intro x
    rw [← hF₀]
    exact hN x
  let V : C(DiskTwo, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    anchoredSpecialLift n hn N g₀
  have hV : ∀ x i, (V x).1 i 0 = F x i :=
    anchoredSpecialLift_firstColumn n hn N g₀ F hN'
  have hVboundary : ∀ z i,
      (V (circleToDisk z)).1 i 0 = (A z).1 i 0 := by
    intro z i
    rw [hV, hboundary]
  let D : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    boundaryDifference n circleToDiskMap V A
  have hD : ∀ z, FixesFirstColumn n (D z) := by
    intro z
    exact boundaryDifference_fixesFirstColumn n circleToDiskMap V A
      hVboundary z
  have hfactor : ∀ z, V (circleToDisk z) * D z = A z := by
    intro z
    exact boundaryLift_mul_difference n circleToDiskMap V A z
  have hV₀ : V x₀ = g₀ := by
    have hN₀ : N x₀ = 1 := normalizeTransport_at_anchor n T x₀
    change correctDet n hn (anchorUnitary n N g₀ x₀) = g₀
    have hanchor : anchorUnitary n N g₀ x₀ = specialToUnitary n g₀ := by
      change N x₀ * specialToUnitary n g₀ = specialToUnitary n g₀
      rw [hN₀, one_mul]
    rw [hanchor]
    exact correctDet_special n hn g₀
  have hD₀ : D z₀ = 1 := by
    change (V x₀)⁻¹ * A z₀ = 1
    rw [hV₀]
    exact inv_mul_cancel g₀
  exact ⟨V, D, hD, hfactor, hV₀, hD₀⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnDiskFactorization
