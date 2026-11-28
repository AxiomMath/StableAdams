module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.LinearAlgebra.Matrix.Unique
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
import StableAdams.Topology.Homotopy.HomotopyGroup.InducedMap
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.KTheory.BU.FrameFibrationConnectingMap
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi2
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.MatrixBarComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.PolarDeformationRetraction StableAdams.ArithmeticFractureSquare
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
local instance : FirstCountableTopology ℂˣ := BorelGroups.polarHomeomorph.isEmbedding.firstCountableTopology

private def matrixLineUnits : MatrixUnits 1 ≃* ℂˣ :=
  Units.mapEquiv (Matrix.uniqueRingEquiv : Mat 1 ≃+* ℂ).toMulEquiv

private def lineMatrixBarIso : singBar ℂˣ ≅ singBar (MatrixUnits 1) := by
  let e : Mat 1 ≃+* ℂ := Matrix.uniqueRingEquiv
  have h : Continuous e := (continuous_apply _).comp (continuous_apply _)
  have h' : Continuous e.symm := continuous_pi fun _ => continuous_pi fun _ => continuous_id
  exact (singBarIsoOfMulEquiv matrixLineUnits
    (Units.continuous_iff.mpr ⟨h.comp Units.continuous_val, h.comp Units.continuous_coe_inv⟩)
    (Units.continuous_iff.mpr ⟨h'.comp Units.continuous_val, h'.comp Units.continuous_coe_inv⟩)).symm

private theorem lineGrassmannian_piHigher (k : ℕ) (b : Ginf 1) :
    Subsingleton (HomotopyGroup (Fin (k+3)) (Ginf 1) b) := by
  obtain ⟨V, rfl⟩ := qInf_surjective (n := 1) b
  have h := subsingleton_pi_U1 k 1
  let e := PontryaginThomDegree.SpherePi.homotopyGroupMulEquiv (N := Fin (k+2))
    (x := (1 : UG (Fin 1))) (orbitHomeo V) rfl
  let _ := e.symm.injective.subsingleton
  exact (bijective_fibBoundary_qInf 1 (k+2) (orbitHomeo V 1)).injective.subsingleton

/-- In degrees three and above the realized analytic line bar has trivial
homotopy at every point. -/
theorem singBarUnitsPiHigher_subsingleton (k : ℕ) (x : SSet.toTop.obj (singBar ℂˣ)) :
    Subsingleton (HomotopyGroup (Fin (k+3)) _ x) := by
  let e := (TopCat.homeoOfIso (SSet.toTop.mapIso lineMatrixBarIso)).toHomotopyEquiv.trans
    (placMatrixBarToGrassmannian 1)
  let y := e.toFun x
  let ε := (sSetTopAdj.counit.app (TopCat.of (Ginf 1))).hom
  let h := (SingularCounitTriad.isCubicalWeakEquivalence_counit (TopCat.of (Ginf 1))).2.2 (k+3) y
  let t := Serre.homotopyEquivHomotopyGroupMulEquiv e x (k+3)
  exact ⟨fun a b => t.injective (h.injective ((lineGrassmannian_piHigher k (ε y)).elim _ _))⟩

end StableAdams.PLocalStableAdamsConjecture
