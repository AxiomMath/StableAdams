module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Separation.CompletelyRegular
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Continuous block sums of matrix loops

The finite matrix block sum is a continuous complex-linear map in the
operator matrix topologies used by the Laurent loop index.  It therefore
assembles two continuous matrix loops, continuously in both loop inputs.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X] {m n : ℕ}

local instance loopDiagonalMatrixTopologyN :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

local instance loopDiagonalMatrixTopologyMN :
    TopologicalSpace (Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin (m + n)) (Fin (m + n)) ℂ)).toUniformSpace.toTopologicalSpace

/-- The finite matrix block sum as a complex-linear map from the product
of its two blocks. -/
private def blockSumLinear :
    (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
      Matrix (Fin (m + n)) (Fin (m + n)) ℂ where
  toFun p := blockSum p.1 p.2
  map_add' p q := by
    change blockSum (p.1 + q.1) (p.2 + q.2) =
      blockSum p.1 p.2 + blockSum q.1 q.2
    exact blockSum_add p.1 q.1 p.2 q.2
  map_smul' z p := by
    change blockSum (z • p.1) (z • p.2) = z • blockSum p.1 p.2
    exact blockSum_smul z p.1 p.2

/-- Finite matrix block sum is continuous in both blocks for the operator
matrix topologies used by the Laurent spectral index. -/
theorem continuous_blockSum_operator :
    Continuous (fun p : Matrix (Fin m) (Fin m) ℂ ×
        Matrix (Fin n) (Fin n) ℂ => blockSum p.1 p.2) := by
  exact (blockSumLinear (m := m) (n := n)).continuous_of_finiteDimensional

/-- The pointwise diagonal sum of two continuous matrix loops over a base. -/
def matrixLoopDiagonal
    (F : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) :
    C(X × Circle, Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  ⟨fun p => blockSum (F p) (G p),
    (continuous_blockSum_operator (m := m) (n := n)).comp
      (F.continuous.prodMk G.continuous)⟩

@[simp] theorem matrixLoopDiagonal_apply
    (F : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (p : X × Circle) :
    matrixLoopDiagonal X F G p = blockSum (F p) (G p) := rfl

/-- A pointwise diagonal matrix loop is invertible when its two component
matrix loops are pointwise invertible. -/
theorem matrixLoopDiagonal_isUnit
    (F : C(X × Circle, Matrix (Fin m) (Fin m) ℂ))
    (G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (p : X × Circle) :
    IsUnit (matrixLoopDiagonal X F G p) := by
  rw [matrixLoopDiagonal_apply]
  exact (blockSum_isUnit_iff _ _).mpr ⟨hF p, hG p⟩

/-- Block summing two loops depends continuously on the two loops in the
compact-open topology. -/
theorem continuous_matrixLoopDiagonal [T35Space X] [CompactSpace X] :
    Continuous (fun fg :
      C(X × Circle, Matrix (Fin m) (Fin m) ℂ) ×
        C(X × Circle, Matrix (Fin n) (Fin n) ℂ) =>
      matrixLoopDiagonal X fg.1 fg.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hleft : Continuous (fun v :
      (C(X × Circle, Matrix (Fin m) (Fin m) ℂ) ×
        C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) × (X × Circle) =>
      v.1.1 v.2) :=
    continuous_eval.comp (continuous_fst.prodMap continuous_id)
  have hright : Continuous (fun v :
      (C(X × Circle, Matrix (Fin m) (Fin m) ℂ) ×
        C(X × Circle, Matrix (Fin n) (Fin n) ℂ)) × (X × Circle) =>
      v.1.2 v.2) :=
    continuous_eval.comp (continuous_snd.prodMap continuous_id)
  exact (continuous_blockSum_operator (m := m) (n := n)).comp
    (hleft.prodMk hright)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
