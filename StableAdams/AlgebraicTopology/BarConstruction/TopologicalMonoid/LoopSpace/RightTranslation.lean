module

public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.MappingSpace.PathComponents
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open scoped unitInterval Topology
open Topology ContinuousMap StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable {G : Type u} [TopologicalSpace G] [Monoid G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def rightMultiply (g : G) : C(KSpace G,KSpace G) :=
  ⟨fun x => (show G from x) * g,
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace G) G _).1
      (hmul.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace G) (G × G) _).1
        (continuous_kspace_val.prodMk continuous_const)))⟩

def rightMultiplyHomotopy (g h : G) (p : Path (g * h) 1) :
    ((rightMultiply hmul h).comp (rightMultiply hmul g)).Homotopy (ContinuousMap.id _) where
  toFun tx := (show G from tx.2) * p tx.1
  continuous_toFun := by
    letI : IsGeneratedBy tests.{u} (KSpace G) := isGeneratedBy_of_uCompactlyGeneratedSpace _
    letI := isGeneratedBy_unitInterval_prod.{u} (KSpace G)
    apply (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
      (unitInterval × KSpace G) G _).1
    have hc : Continuous (fun tx : unitInterval × KSpace G =>
        (show KSpace (G × G) from ((show G from tx.2),p tx.1))) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
        (unitInterval × KSpace G) (G × G) _).1
        ((continuous_kspace_val.comp continuous_snd).prodMk (p.continuous.comp continuous_fst))
    exact hmul.comp hc
  map_zero_left x := by
    change (show G from x) * p 0 = ((show G from x) * g) * h
    rw [p.source,mul_assoc]
  map_one_left x := by
    change (show G from x) * p 1 = (show G from x)
    rw [p.target,mul_one]

def rightMultiplyEquiv (g h : G) (p : Path (g * h) 1) (q : Path (h * g) 1) :
    ContinuousMap.HomotopyEquiv (KSpace G) (KSpace G) where
  toFun := rightMultiply hmul g
  invFun := rightMultiply hmul h
  left_inv := ⟨rightMultiplyHomotopy hmul g h p⟩
  right_inv := ⟨rightMultiplyHomotopy hmul h g q⟩

theorem rightMultiply_weak (g h : G) (p : Path (g * h) 1) (q : Path (h * g) 1) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (rightMultiply hmul g) :=
  StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (rightMultiplyEquiv hmul g h p q)

end StableAdams.LocalizedTwoSphere.PositiveBar
