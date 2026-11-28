module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

universe u v w

namespace StableAdams.PolarDeformationRetraction

open Topology TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

structure CGWHWitness (X : Type u) [t : TopologicalSpace X] : Prop where
  compactly_generated : UCompactlyGeneratedSpace.{0} X
  weak_hausdorff : ∀ (K : Type w) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : K → X), Continuous f → IsClosed (Set.range f)
  kification_eq : t = TopologicalSpace.compactlyGenerated.{0} X

structure PolarTopology (n : ℕ) : Prop where
  matrix_l2_topology :
    (Matrix.instL2OpMetricSpace (m := Fin n) (n := Fin n) (𝕜 := ℂ)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Fin n → Fin n → ℂ))
  units_open_embedding : IsOpenEmbedding (Units.val : MatrixUnits n → Mat n)
  unitary_embedding : IsEmbedding (Subtype.val : U n → Mat n)
  units_metrizable : MetrizableSpace (MatrixUnits n)
  unitary_metrizable : MetrizableSpace (U n)
  homotopy_domain_metrizable : MetrizableSpace (I × MatrixUnits n)
  units_first_countable : FirstCountableTopology (MatrixUnits n)
  units_hausdorff : T2Space (MatrixUnits n)
  unitary_first_countable : FirstCountableTopology (U n)
  unitary_hausdorff : T2Space (U n)
  units_cgwh : CGWHWitness.{0, w} (MatrixUnits n)
  unitary_cgwh : CGWHWitness.{0, w} (U n)
  interval_cgwh : CGWHWitness.{0, w} I
  homotopy_domain_cgwh : CGWHWitness.{0, w} (I × MatrixUnits n)
  units_topological_group : IsTopologicalGroup (MatrixUnits n)
  unitary_topological_group : IsTopologicalGroup (U n)

structure WholePolarDeformation (n : ℕ) where
  deformation : PolarDeformation n
  topology : PolarTopology.{w} n
  inclusion_cgwh_continuous :
    Continuous[TopologicalSpace.compactlyGenerated.{0} (U n),
      TopologicalSpace.compactlyGenerated.{0} (MatrixUnits n)]
      (Unitary.toUnits : U n → MatrixUnits n)
  retraction_cgwh_continuous :
    Continuous[TopologicalSpace.compactlyGenerated.{0} (MatrixUnits n),
      TopologicalSpace.compactlyGenerated.{0} (U n)] deformation.retraction
  homotopy_cgwh_continuous :
    Continuous[TopologicalSpace.compactlyGenerated.{0} (I × MatrixUnits n),
      TopologicalSpace.compactlyGenerated.{0} (MatrixUnits n)] deformation.homotopy

end StableAdams.PolarDeformationRetraction
