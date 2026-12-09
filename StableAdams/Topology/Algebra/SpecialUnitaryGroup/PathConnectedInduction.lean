module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnBoundaryReduction
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnFamilyLift
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnTransportNormalization
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.FirstColumnDiskFilling
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Path connectedness induction for finite special unitary groups

A path in the unit-column sphere moves the first column of a given SU
matrix to the standard first column. The checked complement frame gives a
unitary lift of this column path over the interval. Normalization and
determinant correction make it an SU path starting at the given matrix.
Its endpoint belongs to the checked smaller-rank SU fiber.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUPathConnectedStep

open Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitColumnSphere
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFirstColumnDiskFilling
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnAssembly
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnNormalizedTransportSucc
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnBoundaryReductionSucc
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUDeterminantCorrectionSucc

/-- If SU(n) is path connected and n≥1, every SU(1+n) matrix can be
joined to identity by a path. -/
theorem joined_one_of_tailPathConnected (n : ℕ) (hn : 1 ≤ n)
    [PathConnectedSpace (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    (g : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :
    Joined g 1 := by
  letI : SimplyConnectedSpace (UnitColumns n) :=
    simplyConnectedSpace_unitColumns n hn
  let z₀ : CircleOne := complexCircleToCircleOne 1
  let v : UnitColumns n :=
    specialUnitaryFirstColumnLoop n (ContinuousMap.const CircleOne g) z₀
  let e : UnitColumns n :=
    specialUnitaryFirstColumnLoop n
      (ContinuousMap.const CircleOne
        (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ)) z₀
  let p : Path v e := PathConnectedSpace.somePath v e
  let F : C(unitInterval, Fin (1+n) → ℂ) :=
    ⟨fun t => (p t).1, continuous_subtype_val.comp p.continuous⟩
  have hF : ∀ t, star (F t) ⬝ᵥ F t = 1 := fun t => (p t).2
  have hF₀ : F 0 = fun i => g.1 i 0 := by
    change (p 0).1 = _
    rw [p.source]
    rfl
  have hF₁ : F 1 = fun i =>
      (1 : Matrix (Fin (1+n)) (Fin (1+n)) ℂ) i 0 := by
    change (p 1).1 = _
    rw [p.target]
    rfl
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨T, hT⟩ := exists_unitaryTransport n F hF 0
  let N : C(unitInterval, Matrix.unitaryGroup (Fin (1+n)) ℂ) :=
    normalizeTransport n T 0
  have hN : ∀ t, (N t).1 *ᵥ F 0 = F t :=
    normalizeTransport_mulVec n F T 0 hT
  have hN' : ∀ t, (N t).1 *ᵥ (fun i => g.1 i 0) = F t := by
    intro t
    rw [← hF₀]
    exact hN t
  let V : C(unitInterval, Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) :=
    anchoredSpecialLift n hn N g
  have hV : ∀ t i, (V t).1 i 0 = F t i :=
    anchoredSpecialLift_firstColumn n hn N g F hN'
  have hV₀ : V 0 = g := by
    have hN₀ : N 0 = 1 := normalizeTransport_at_anchor n T 0
    change correctDet n hn (anchorUnitary n N g 0) = g
    have hanchor : anchorUnitary n N g 0 = specialToUnitary n g := by
      change N 0 * specialToUnitary n g = specialToUnitary n g
      rw [hN₀, one_mul]
    rw [hanchor]
    exact correctDet_special n hn g
  have hfix : FixesFirstColumn n (V 1) := by
    intro i
    rw [hV, hF₁]
  let f : FirstColumnFiber n := ⟨V 1, hfix⟩
  have jtail : Joined (fiberTail n f)
      (1 : Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    PathConnectedSpace.joined _ _
  have jh : Joined (V 1)
      (1 : Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) := by
    have j := jtail.map (continuous_tailEmbed n)
    change Joined (tailEmbed n (fiberTail n f)) (tailEmbed n 1) at j
    rw [tailEmbed_fiberTail_eq n f, tailEmbed_one n] at j
    exact j
  have jg : Joined g (V 1) := ⟨⟨V, hV₀, rfl⟩⟩
  exact jg.trans jh

/-- The path-connectedness instance at the next rank. -/
theorem pathConnectedSpace_succ_of_tail (n : ℕ) (hn : 1 ≤ n)
    [PathConnectedSpace (Matrix.specialUnitaryGroup (Fin n) ℂ)] :
    PathConnectedSpace (Matrix.specialUnitaryGroup (Fin (1+n)) ℂ) := by
  refine ⟨⟨1⟩, ?_⟩
  intro g h
  exact (joined_one_of_tailPathConnected n hn g).trans
    (joined_one_of_tailPathConnected n hn h).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUPathConnectedStep
