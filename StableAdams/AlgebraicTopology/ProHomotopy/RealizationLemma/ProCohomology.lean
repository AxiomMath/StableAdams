module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.Isomorphism
public import StableAdams.Algebra.Homology.EilenbergZilber.CochainRetract

@[expose] public section

/-!
# Columns and the diagonal of a bisimplicial set

* `colF p : Bis ⥤ SSet`, `diagF : Bis ⥤ SSet`: the columns and the diagonal;
* `simpD_col`, `simpD_diag`: over a field `k`, the simplicial cochain differentials of columns and
  diagonals are the vertical and diagonal coboundaries.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType

namespace Diag

open Staircase

/-- **The column `p` of a bisimplicial set.** -/
abbrev colF (p : ℕ) : Bis ⥤ SSet.{0} :=
  (evaluation SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ ⥤ Type)).obj (op ⦋p⦌)

/-- **The diagonal of a bisimplicial set.** -/
abbrev diagF : Bis ⥤ SSet.{0} := StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

variable (k : Type) [Field k]

lemma simpD_apply' (S : SSet.{0}) (m : ℕ) (φ : S _⦋m⦌ → k) (s : S _⦋m + 1⦌) :
    simpD k S m φ s = ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ (S.δ i s) := by
  simp only [simpD, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, Finset.sum_apply,
    Pi.smul_apply]
  rfl

lemma simpD_col (S : Bis) (p q : ℕ) (φ : cell S p q → k) :
    simpD k ((colF p).obj S) q φ = dvC k S p q φ := by
  funext s
  rw [simpD_apply', dvC_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [act_id_left]
  rfl

lemma simpD_diag (S : Bis) (n : ℕ) (φ : cell S n n → k) :
    simpD k (diagF.obj S) n φ = δD k S n φ := by
  funext s
  exact simpD_apply' k (diagF.obj S) n φ s

variable {k} {J : Type*} [Category J] {A B : J ⥤ Bis} (ρ : A ⟶ B)

variable (hcol : ∀ p n, ConstCoh.ProCohIso k (Functor.whiskerRight ρ (colF p)) n)

include hcol

end Diag

end StableAdams.EtaleHomotopyType
