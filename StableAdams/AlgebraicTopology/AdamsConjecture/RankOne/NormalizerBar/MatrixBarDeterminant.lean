module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.RankOneFiberDegree

/-- The determinant on the actual finite-rank general linear group. -/
def matrixDetUnits (m : ℕ) : MatrixUnits m →* ℂˣ :=
  Units.map Matrix.detMonoidHom

theorem continuous_matrixDetUnits (m : ℕ) : Continuous (matrixDetUnits m) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩

private def diagEntries (m : ℕ) (z : ℂˣ) (i : Fin (m + 1)) : ℂˣ :=
  if i = 0 then z else 1

/-- The section inserts a unit in the first diagonal place. -/
def matrixDetSectionUnits (m : ℕ) : ℂˣ →* MatrixUnits (m + 1) where
  toFun z := diagUnit (diagEntries m z)
  map_one' := by
    apply Units.ext
    change Matrix.diagonal (fun i => (diagEntries m 1 i : ℂ)) = 1
    simp [diagEntries, Matrix.diagonal_one]
  map_mul' z w := by
    apply Units.ext
    change Matrix.diagonal (fun i => (diagEntries m (z * w) i : ℂ)) =
      Matrix.diagonal (fun i => (diagEntries m z i : ℂ)) *
      Matrix.diagonal (fun i => (diagEntries m w i : ℂ))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [diagEntries, hi]

theorem continuous_matrixDetSectionUnits (m : ℕ) : Continuous (matrixDetSectionUnits m) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · change Continuous (fun z : ℂˣ => Matrix.diagonal (fun i => (diagEntries m z i : ℂ)))
    refine continuous_matrix fun i j => ?_
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · simpa [diagEntries, hi] using (Units.continuous_val (M := ℂ))
      · simp [diagEntries, hi, continuous_const]
    · simpa [Matrix.diagonal_apply_ne _ hij] using (continuous_const (y := (0 : ℂ)))
  · change Continuous (fun z : ℂˣ => Matrix.diagonal (fun i =>
      (↑((diagEntries m z i)⁻¹) : ℂ)))
    refine continuous_matrix fun i j => ?_
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · simpa [diagEntries, hi] using (Units.continuous_coe_inv (M := ℂ))
      · simp [diagEntries, hi, continuous_const]
    · simpa [Matrix.diagonal_apply_ne _ hij] using (continuous_const (y := (0 : ℂ)))

theorem matrixDetUnits_section (m : ℕ) :
    (matrixDetUnits (m + 1)).comp (matrixDetSectionUnits m) = MonoidHom.id ℂˣ := by
  ext z
  change Matrix.det (Matrix.diagonal (fun i => (diagEntries m z i : ℂ))) = (z : ℂ)
  rw [Matrix.det_diagonal]
  have entry (i : Fin (m + 1)) : (diagEntries m z i : ℂ) = if i = 0 then (z : ℂ) else 1 := by
    by_cases hi : i = 0 <;> simp [diagEntries, hi]
  simp only [entry]
  simp [Finset.prod_ite_eq']

local instance : FirstCountableTopology ℂˣ :=
  StableAdams.ArithmeticFractureSquare.BorelGroups.polarHomeomorph.isEmbedding.firstCountableTopology

local instance (m : ℕ) : FirstCountableTopology (MatrixUnits m) :=
  TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology

/-- The determinant of the literal singular bar of matrix units. -/
def matrixBarDet (m : ℕ) : singBar (MatrixUnits (m + 1)) ⟶ singBar ℂˣ :=
  singBarMap (matrixDetUnits (m + 1)) (continuous_matrixDetUnits (m + 1))

/-- The diagonal section of the determinant bar. -/
def matrixBarDetSection (m : ℕ) : singBar ℂˣ ⟶ singBar (MatrixUnits (m + 1)) :=
  singBarMap (matrixDetSectionUnits m) (continuous_matrixDetSectionUnits m)

theorem matrixBarDet_section (m : ℕ) : matrixBarDetSection m ≫ matrixBarDet m = 𝟙 _ := by
  unfold matrixBarDetSection matrixBarDet
  rw [← singBarMap_comp]
  exact (singBarMap_congr (matrixDetUnits_section m) _ continuous_id).trans singBarMap_id

private theorem matrixDetUnits_rankOne_inverse :
    (matrixDetSectionUnits 0).comp (matrixDetUnits 1) = MonoidHom.id (MatrixUnits 1) := by
  apply MonoidHom.ext
  intro A
  apply Units.ext
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst i
  subst j
  change Matrix.diagonal (fun i => (diagEntries 0 (matrixDetUnits 1 A) i : ℂ)) 0 0 =
    (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0
  rw [Matrix.diagonal_apply_eq]
  simp [diagEntries, matrixDetUnits]

/-- In rank one the determinant and its diagonal section are inverse bar maps. -/
def matrixBarDet_rankOneIso : singBar (MatrixUnits 1) ≅ singBar ℂˣ where
  hom := matrixBarDet 0
  inv := matrixBarDetSection 0
  hom_inv_id := by
    unfold matrixBarDetSection matrixBarDet
    rw [← singBarMap_comp]
    exact (singBarMap_congr matrixDetUnits_rankOne_inverse _ continuous_id).trans singBarMap_id
  inv_hom_id := matrixBarDet_section 0

end StableAdams.RankOneFiberDegree
