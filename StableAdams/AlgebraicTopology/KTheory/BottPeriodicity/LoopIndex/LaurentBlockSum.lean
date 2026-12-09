module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LaurentApproximation.MatrixCoefficients
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.BlockSum
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.RieszProjection.BlockSum.Resolvent
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Diagonal sums of finite Laurent matrix families

Coefficient-wise diagonal assembly is finitely supported and evaluates to
the pointwise diagonal sum of the two actual Laurent matrix loops.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix Matrix.Norms.Operator

variable (X : Type*) [TopologicalSpace X]
variable {m n : ℕ}

/-- The finite operator matrix topology used by Laurent evaluation agrees
with the ordinary entrywise matrix topology. -/
private theorem matrixOperatorTopology_eq_entrywise (k : ℕ) :
    (laurentCoefficientMatrixTopology :
      TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) =
    (instTopologicalSpaceMatrix :
      TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) := by
  have hop : (laurentCoefficientMatrixTopology :
      TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) =
      moduleTopology ℂ (Matrix (Fin k) (Fin k) ℂ) :=
    @eq_moduleTopology ℂ _ (Matrix (Fin k) (Fin k) ℂ) _ _
      laurentCoefficientMatrixTopology
      (@isModuleTopologyOfFiniteDimensional ℂ _
        (Matrix (Fin k) (Fin k) ℂ) _ _
        laurentCoefficientMatrixTopology
        (by infer_instance) (by infer_instance) (by infer_instance)
        (by infer_instance) (by infer_instance))
  have hentry : (instTopologicalSpaceMatrix :
      TopologicalSpace (Matrix (Fin k) (Fin k) ℂ)) =
      moduleTopology ℂ (Matrix (Fin k) (Fin k) ℂ) :=
    @eq_moduleTopology ℂ _ (Matrix (Fin k) (Fin k) ℂ) _ _
      instTopologicalSpaceMatrix
      (@isModuleTopologyOfFiniteDimensional ℂ _
        (Matrix (Fin k) (Fin k) ℂ) _ _
        instTopologicalSpaceMatrix
        (by infer_instance) (by infer_instance) (by infer_instance)
        (by infer_instance) (by infer_instance))
  exact hop.trans hentry.symm

private theorem diagonalCoefficientFamily_zero :
    diagonalCoefficientFamily X
      (0 : C(X, Matrix (Fin m) (Fin m) ℂ))
      (0 : C(X, Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  apply ContinuousMap.ext
  intro x
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [diagonalCoefficientFamily, blockSum, Matrix.reindex_apply,
      Matrix.fromBlocks]

/-- The coefficient-wise diagonal sum of two finite Laurent matrix families. -/
def matrixLaurentDiagonalCoefficients
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) :
    ℤ →₀ C(X, Matrix (Fin (m + n)) (Fin (m + n)) ℂ) :=
  Finsupp.onFinset (a.support ∪ b.support)
    (fun k => diagonalCoefficientFamily X (a k) (b k))
    (by
      intro k hk
      by_contra hnot
      have ha : a k = 0 := Finsupp.notMem_support_iff.mp
        (fun h => hnot (Finset.mem_union_left _ h))
      have hb : b k = 0 := Finsupp.notMem_support_iff.mp
        (fun h => hnot (Finset.mem_union_right _ h))
      exact hk (by simpa [ha, hb] using
        (diagonalCoefficientFamily_zero (m := m) (n := n) X)))

@[simp] theorem matrixLaurentDiagonalCoefficients_apply
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ)) (k : ℤ) :
    matrixLaurentDiagonalCoefficients X a b k =
      diagonalCoefficientFamily X (a k) (b k) :=
  Finsupp.onFinset_apply

/-- A finite sum of diagonal matrices is the diagonal sum of the two
finite matrix sums. -/
private theorem blockSum_finset_sum {κ : Type*} [DecidableEq κ]
    (S : Finset κ)
    (A : κ → Matrix (Fin m) (Fin m) ℂ)
    (B : κ → Matrix (Fin n) (Fin n) ℂ) :
    (∑ k ∈ S, blockSum (A k) (B k)) =
      blockSum (∑ k ∈ S, A k) (∑ k ∈ S, B k) := by
  ext i j
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
  cases u <;> cases v <;>
    simp [blockSum, Matrix.reindex_apply, Matrix.fromBlocks,
      Matrix.sum_apply]

/-- A finite Laurent sum of entrywise diagonal coefficients splits into
the diagonal sum of the two finite Laurent matrix sums. -/
theorem matrixLaurentDiagonalCoefficients_sum
    (a : ℤ →₀ C(X, Matrix (Fin m) (Fin m) ℂ))
    (b : ℤ →₀ C(X, Matrix (Fin n) (Fin n) ℂ))
    (p : X × Circle) :
    (matrixLaurentDiagonalCoefficients X a b).sum
      (fun k A => (p.2 : ℂ) ^ k • A p.1) =
    blockSum (a.sum (fun k A => (p.2 : ℂ) ^ k • A p.1))
      (b.sum (fun k B => (p.2 : ℂ) ^ k • B p.1)) := by
  let S := a.support ∪ b.support
  have hca : (matrixLaurentDiagonalCoefficients X a b).support ⊆ S :=
    Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hca,
    Finsupp.sum_of_support_subset _ (Finset.subset_union_left),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right)]
  · simp only [matrixLaurentDiagonalCoefficients_apply]
    change (∑ k ∈ S, (p.2 : ℂ) ^ k •
      blockSum (a k p.1) (b k p.1)) =
      blockSum (∑ k ∈ S, (p.2 : ℂ) ^ k • a k p.1)
        (∑ k ∈ S, (p.2 : ℂ) ^ k • b k p.1)
    calc
      (∑ k ∈ S, (p.2 : ℂ) ^ k •
          blockSum (a k p.1) (b k p.1)) =
          ∑ k ∈ S, blockSum ((p.2 : ℂ) ^ k • a k p.1)
            ((p.2 : ℂ) ^ k • b k p.1) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (blockSum_smul ((p.2 : ℂ) ^ k) (a k p.1) (b k p.1)).symm
      _ = _ := blockSum_finset_sum S _ _
  · intro k hk
    simp
  · intro k hk
    simp
  · intro k hk
    simp

/-- Continuous matrix families with the operator norm topology used in
the Laurent evaluation construction. -/
private abbrev OperatorMatrixFamily (k : ℕ) :=
  @ContinuousMap X (Matrix (Fin k) (Fin k) ℂ) ‹TopologicalSpace X›
    laurentCoefficientMatrixTopology

private abbrev OperatorMatrixCoefficients (k : ℕ) :=
  ℤ →₀ OperatorMatrixFamily X k

/-- View an operator continuous matrix family as entrywise continuous. -/
private def operatorToEntrywiseFamily (k : ℕ)
    (A : OperatorMatrixFamily X k) :
    C(X, Matrix (Fin k) (Fin k) ℂ) := by
  refine ⟨fun x => A x, ?_⟩
  have hc := A.continuous
  rwa [← matrixOperatorTopology_eq_entrywise k]

/-- View an entrywise continuous finite matrix family as operator
continuous. -/
private def entrywiseToOperatorFamily (k : ℕ)
    (A : C(X, Matrix (Fin k) (Fin k) ℂ)) :
    OperatorMatrixFamily X k := by
  refine ⟨fun x => A x, ?_⟩
  have hc := A.continuous
  rwa [matrixOperatorTopology_eq_entrywise k]

private theorem operatorToEntrywiseFamily_zero (k : ℕ) :
    operatorToEntrywiseFamily X k 0 = 0 := by
  apply ContinuousMap.ext
  intro x
  rfl

private theorem entrywiseToOperatorFamily_zero (k : ℕ) :
    entrywiseToOperatorFamily X k 0 = 0 := by
  apply ContinuousMap.ext
  intro x
  rfl

private def operatorToEntrywiseCoefficients (k : ℕ)
    (a : OperatorMatrixCoefficients X k) :
    ℤ →₀ C(X, Matrix (Fin k) (Fin k) ℂ) :=
  Finsupp.mapRange (operatorToEntrywiseFamily X k)
    (operatorToEntrywiseFamily_zero X k) a

private def entrywiseToOperatorCoefficients (k : ℕ)
    (a : ℤ →₀ C(X, Matrix (Fin k) (Fin k) ℂ)) :
    OperatorMatrixCoefficients X k :=
  Finsupp.mapRange (entrywiseToOperatorFamily X k)
    (entrywiseToOperatorFamily_zero X k) a

/-- The coefficient-wise Laurent diagonal sum in the operator topology
required by Laurent evaluation. -/
def matrixLaurentDiagonalCoefficientsOp
    (a : OperatorMatrixCoefficients X m)
    (b : OperatorMatrixCoefficients X n) :
    OperatorMatrixCoefficients X (m + n) :=
  entrywiseToOperatorCoefficients X (m + n)
    (matrixLaurentDiagonalCoefficients X
      (operatorToEntrywiseCoefficients X m a)
      (operatorToEntrywiseCoefficients X n b))

/-- The genuine Laurent evaluation of the operator-topology coefficientwise
diagonal sum is the pointwise block sum of the two matrix loops. -/
theorem matrixLaurentEval_diagonal_apply
    (a : OperatorMatrixCoefficients X m)
    (b : OperatorMatrixCoefficients X n) (p : X × Circle) :
    matrixLaurentEval X (matrixLaurentDiagonalCoefficientsOp X a b) p =
      blockSum (matrixLaurentEval X a p) (matrixLaurentEval X b p) := by
  simp only [matrixLaurentEval_apply]
  let aa := operatorToEntrywiseCoefficients X m a
  let bb := operatorToEntrywiseCoefficients X n b
  let cc := matrixLaurentDiagonalCoefficients X aa bb
  change (entrywiseToOperatorCoefficients X (m + n) cc).sum
      (fun r A => (p.2 : ℂ) ^ r • A p.1) =
    blockSum (a.sum (fun r A => (p.2 : ℂ) ^ r • A p.1))
      (b.sum (fun r B => (p.2 : ℂ) ^ r • B p.1))
  calc
    (entrywiseToOperatorCoefficients X (m + n) cc).sum
        (fun r A => (p.2 : ℂ) ^ r • A p.1) =
      cc.sum (fun r A => (p.2 : ℂ) ^ r • A p.1) := by
        unfold entrywiseToOperatorCoefficients
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        rfl
    _ = blockSum (aa.sum (fun r A => (p.2 : ℂ) ^ r • A p.1))
          (bb.sum (fun r B => (p.2 : ℂ) ^ r • B p.1)) :=
      matrixLaurentDiagonalCoefficients_sum X aa bb p
    _ = blockSum (a.sum (fun r A => (p.2 : ℂ) ^ r • A p.1))
          (b.sum (fun r B => (p.2 : ℂ) ^ r • B p.1)) := by
      congr 1
      · dsimp only [aa]
        unfold operatorToEntrywiseCoefficients
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        rfl
      · dsimp only [bb]
        unfold operatorToEntrywiseCoefficients
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        rfl


/-- A coefficientwise diagonal Laurent matrix loop is invertible at every
circle point when both component Laurent loops are invertible. -/
theorem matrixLaurentDiagonalCoefficientsOp_unit
    (a : OperatorMatrixCoefficients X m)
    (b : OperatorMatrixCoefficients X n)
    (ha : ∀ p : X × Circle, IsUnit (matrixLaurentEval X a p))
    (hb : ∀ p : X × Circle, IsUnit (matrixLaurentEval X b p))
    (p : X × Circle) :
    IsUnit (matrixLaurentEval X (matrixLaurentDiagonalCoefficientsOp X a b) p) := by
  rw [matrixLaurentEval_diagonal_apply]
  exact (blockSum_isUnit_iff _ _).mpr ⟨ha p, hb p⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
