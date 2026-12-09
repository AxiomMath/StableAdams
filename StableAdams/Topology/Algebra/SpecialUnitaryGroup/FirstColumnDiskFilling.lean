module

public import StableAdams.Topology.Algebra.SpecialUnitaryGroup.UnitColumnSphere
import all TauCeti.Topology.Algebra.UnitaryGroup
public import StableAdams.Topology.Circle.DiskExtension
public import StableAdams.Topology.Circle.EuclideanSphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnFamilyLift
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Fill the first column of an SU circle loop over the literal disk

A finite special-unitary circle loop has a unit first column. In complex
dimension at least two, its column loop extends over the closed real
two-disk, and the checked complement frame lifts that filled column
to a continuous unitary matrix family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFirstColumnDiskFilling

open Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitColumnSphere
open scoped Matrix

private theorem specialUnitary_firstColumn_unit (n : ℕ)
    (g : Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ) :
    star (fun i : Fin (1 + n) => g.1 i 0) ⬝ᵥ
      (fun i : Fin (1 + n) => g.1 i 0) = 1 := by
  have hg : star g.1 * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have h00 := congrArg
    (fun M : Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ => M 0 0) hg
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, dotProduct] using h00

/-- The actual first-column loop, bundled in the Hermitian unit-column
sphere rather than an arbitrary vector space. -/
def specialUnitaryFirstColumnLoop (n : ℕ)
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)) :
    C(CircleOne, UnitColumns n) where
  toFun z := ⟨fun i => (A z).1 i 0,
    specialUnitary_firstColumn_unit n (A z)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (A.continuous.subtype_val).matrix_elem i 0

/-- For `n ≥ 1`, the actual first column of an SU(1+n) circle loop
has a unit-column filling over the literal closed two-disk, with exact
boundary values. -/
theorem exists_firstColumnDiskFilling (n : ℕ) (hn : 1 ≤ n)
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)) :
    ∃ F : C(DiskTwo, Fin (1 + n) → ℂ),
      (∀ x, star (F x) ⬝ᵥ F x = 1) ∧
      (∀ z : CircleOne, F (circleToDisk z) = fun i => (A z).1 i 0) := by
  letI : SimplyConnectedSpace (UnitColumns n) :=
    simplyConnectedSpace_unitColumns n hn
  let f := specialUnitaryFirstColumnLoop n A
  obtain ⟨G, hG⟩ :=
    exists_diskExtension_of_simplyConnected f
      (f (complexCircleToCircleOne 1))
  refine ⟨⟨fun x => (G x).1, G.continuous.subtype_val⟩, ?_, ?_⟩
  · intro x
    exact (G x).2
  · intro z
    exact congrArg Subtype.val (hG z)

/-- The filled first column also admits a continuous full unitary
disk transport anchored at the boundary point corresponding to `1`. -/
theorem exists_firstColumnUnitaryDiskTransport (n : ℕ) (hn : 1 ≤ n)
    (A : C(CircleOne, Matrix.specialUnitaryGroup (Fin (1 + n)) ℂ)) :
    ∃ F : C(DiskTwo, Fin (1 + n) → ℂ),
      (∀ x, star (F x) ⬝ᵥ F x = 1) ∧
      (∀ z : CircleOne, F (circleToDisk z) = fun i => (A z).1 i 0) ∧
      ∃ U : C(DiskTwo, Matrix.unitaryGroup (Fin (1 + n)) ℂ),
        ∀ x, (U x).1 *ᵥ F (circleToDisk (complexCircleToCircleOne 1)) = F x := by
  letI : ContractibleSpace DiskTwo :=
    Metric.contractibleSpace_closedBall (by norm_num)
  obtain ⟨F, hF, hboundary⟩ := exists_firstColumnDiskFilling n hn A
  obtain ⟨U, hU⟩ :=
    SUColumnAssembly.exists_unitaryTransport n F hF
      (circleToDisk (complexCircleToCircleOne 1))
  exact ⟨F, hF, hboundary, U, hU⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFirstColumnDiskFilling
