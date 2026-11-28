module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Subcategory
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingSimplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the rigid identifications; simplicial insertions and retractions
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s s' : SimplexCategoryᵒᵖ} {T T' : Over B} {n : ℕ}
  {I : Fin n → ℕ}

/-! ### Naturality in the test object -/

variable (v : T' ⟶ T)

/-! ### Simplicial insertions and retractions -/

variable (α : s ⟶ s')

lemma OISmap_xc' (S : Finset (Fin n)) (k : Fin S.card) {Z : Over B} (h : (P.X (I (sEnum S k))).obj s' ⟶ Z) :
    P.OISmap I S α ≫ P.xc I s' S k ≫ h = P.xc I s S k ≫ (P.X (I (sEnum S k))).map α ≫ h := by
  rw [← Category.assoc, OISmap_xc, Category.assoc]

variable (I) in
theorem ins_simp (R S : Finset (Fin n)) :
    P.ins I s R S ≫ P.OISmap I S α = P.OISmap I R α ≫ P.ins I s' R S := by
  refine P.OIS_ext I (fun k => ?_) ?_
  · rw [Category.assoc (P.ins I s R S), OISmap_xc, Category.assoc (P.OISmap I R α)]
    by_cases h : sEnum S k ∈ R
    · rw [ins_xc_mem _ _ _ _ _ _ h, ← Category.assoc (P.ins I s R S) (P.xc I s S k), ins_xc_mem _ _ _ _ _ _ h,
        Category.assoc, castX_map, OISmap_xc']
    · rw [ins_xc_not_mem _ _ _ _ _ _ h, ← Category.assoc (P.ins I s R S) (P.xc I s S k),
        ins_xc_not_mem _ _ _ _ _ _ h, Category.assoc, P.pt_natural, comp_toUnit_assoc']
  · rw [Category.assoc (P.ins I s R S), OISmap_cc, ins_cc, Category.assoc (P.OISmap I R α), ins_cc, OISmap_cc]

variable (I) in
theorem retr_simp {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    P.retr I s hRS ≫ P.OISmap I R α = P.OISmap I S α ≫ P.retr I s' hRS := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc (P.retr I s hRS), OISmap_xc, ← Category.assoc (P.retr I s hRS), retr_xc,
      Category.assoc (P.OISmap I S α), retr_xc, Category.assoc, castX_map, OISmap_xc', Category.assoc]
  · rw [Category.assoc (P.retr I s hRS), OISmap_cc, retr_cc, Category.assoc (P.OISmap I S α), retr_cc, OISmap_cc]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
