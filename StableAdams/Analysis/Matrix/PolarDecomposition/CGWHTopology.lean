module

public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopologyDefs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Star.Unitary
import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
universe u v w
namespace StableAdams.PolarDeformationRetraction

open Topology TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

/-- A sequential Hausdorff space satisfies the compact-generation and weak-Hausdorff witness. -/
theorem cgwhWitness_of_sequential_t2 (X : Type u) [TopologicalSpace X] [SequentialSpace X]
    [T2Space X] : CGWHWitness.{u, w} X where
  compactly_generated := inferInstance
  weak_hausdorff _ _ _ _ _ hf := (isCompact_range hf).isClosed
  kification_eq := eq_compactlyGenerated

theorem matrix_l2_topology_eq (n : ℕ) :
    (Matrix.instL2OpMetricSpace (m := Fin n) (n := Fin n) (𝕜 := ℂ)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Fin n → Fin n → ℂ)) := rfl

instance (n : ℕ) : MetrizableSpace (MatrixUnits n) :=
  Units.isOpenEmbedding_val.isEmbedding.metrizableSpace

theorem polarTopology (n : ℕ) : PolarTopology.{w} n where
  matrix_l2_topology := matrix_l2_topology_eq n
  units_open_embedding := Units.isOpenEmbedding_val
  unitary_embedding := IsEmbedding.subtypeVal
  units_metrizable := inferInstance
  unitary_metrizable := inferInstance
  homotopy_domain_metrizable := inferInstance
  units_first_countable := inferInstance
  units_hausdorff := inferInstance
  unitary_first_countable := inferInstance
  unitary_hausdorff := inferInstance
  units_cgwh := cgwhWitness_of_sequential_t2 _
  unitary_cgwh := cgwhWitness_of_sequential_t2 _
  interval_cgwh := cgwhWitness_of_sequential_t2 _
  homotopy_domain_cgwh := cgwhWitness_of_sequential_t2 _
  units_topological_group := inferInstance
  unitary_topological_group := inferInstance

theorem continuous_compactlyGenerated {X Y : Type} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] (hX : CGWHWitness.{0, w} X) (hY : CGWHWitness.{0, w} Y)
    {f : X → Y} (hf : Continuous f) :
    Continuous[TopologicalSpace.compactlyGenerated.{0} X,
      TopologicalSpace.compactlyGenerated.{0} Y] f := by
  rw [← hX.kification_eq, ← hY.kification_eq]
  exact hf

theorem wholePolarDeformation_exists (n : ℕ) : Nonempty (WholePolarDeformation.{w} n) := by
  obtain ⟨D⟩ := polarDeformation_exists n
  have T := polarTopology.{w} n
  exact ⟨{
    deformation := D
    topology := T
    inclusion_cgwh_continuous :=
      continuous_compactlyGenerated T.unitary_cgwh T.units_cgwh D.inclusion_continuous
    retraction_cgwh_continuous :=
      continuous_compactlyGenerated T.units_cgwh T.unitary_cgwh D.retraction.continuous
    homotopy_cgwh_continuous :=
      continuous_compactlyGenerated T.homotopy_domain_cgwh T.units_cgwh D.homotopy.continuous }⟩

end StableAdams.PolarDeformationRetraction
