module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
public import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid insertions and retractions form a functor on partial identities
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

set_option linter.unusedSectionVars false

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (P : GradedPermCat C) {n : ℕ} (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ)

lemma idx_congr {R : Finset (Fin n)} {t t' : Fin n} (h : t ∈ R) (h' : t' ∈ R) (e : t = t') :
    idx h = idx h' := by
  subst e; rfl

lemma xc_castX_eq {R : Finset (Fin n)} {j j' : Fin R.card} (hj : j = j') {u : Fin n}
    (e : sEnum R j = u) (e' : sEnum R j' = u) :
    P.xc I s R j ≫ P.castX I s e = P.xc I s R j' ≫ P.castX I s e' := by
  subst hj; rfl

lemma castX_castX {a b c : Fin n} (e : a = b) (e' : b = c) :
    P.castX I s e ≫ P.castX I s e' = P.castX I s (e.trans e') := by
  simp

lemma pt_castX' {X : C} {a b : Fin n} (e : a = b) :
    toUnit X ≫ P.pt (I a) s ≫ P.castX I s e = toUnit X ≫ P.pt (I b) s := by
  subst e; simp

lemma comp_toUnit_assoc'' {X Y Z : C} (f : X ⟶ Y) (q : 𝟙_ C ⟶ Z) : f ≫ toUnit Y ≫ q = toUnit X ≫ q := by
  rw [← Category.assoc, toUnit_unique (f ≫ toUnit Y) (toUnit X)]

lemma ins_cc' (R S : Finset (Fin n)) : P.ins I s R S ≫ P.cc I s S = P.cc I s R := by simp [ins, cc]

lemma retr_cc' {R S : Finset (Fin n)} (hRS : R ⊆ S) : P.retr I s hRS ≫ P.cc I s R = P.cc I s S := by
  simp [retr, cc]

/-- The insertion of a subset into itself is the identity. -/
theorem ins_self (R : Finset (Fin n)) : P.ins I s R R = 𝟙 _ := by
  refine P.OIS_ext I (fun k => ?_) ?_
  · rw [P.ins_xc_mem I s R R k (Finset.orderEmbOfFin_mem R rfl k), Category.id_comp]
    have e : sEnum R k = sEnum R k := rfl
    exact (xc_castX_eq P I s (idx_sEnum R k) _ e).trans (by simp)
  · rw [ins_cc' P I s, Category.id_comp]

/-- Insertions compose. -/
theorem ins_comp {R S T : Finset (Fin n)} (hRS : R ⊆ S) :
    P.ins I s R S ≫ P.ins I s S T = P.ins I s R T := by
  refine P.OIS_ext I (fun k => ?_) ?_
  · by_cases hS : sEnum T k ∈ S
    · have hm : sEnum S (idx hS) = sEnum T k := sEnum_idx hS
      calc (P.ins I s R S ≫ P.ins I s S T) ≫ P.xc I s T k
          = (P.ins I s R S ≫ P.xc I s S (idx hS)) ≫ P.castX I s hm := by
            rw [Category.assoc (P.ins I s R S), P.ins_xc_mem I s S T k hS, Category.assoc (P.ins I s R S)]
        _ = P.ins I s R T ≫ P.xc I s T k := by
          by_cases hR : sEnum T k ∈ R
          · have hR' : sEnum S (idx hS) ∈ R := by rw [hm]; exact hR
            rw [P.ins_xc_mem I s R S _ hR', Category.assoc (P.xc I s R (idx hR')), castX_castX,
              P.ins_xc_mem I s R T k hR]
            exact xc_castX_eq P I s (idx_congr hR' hR hm) _ _
          · have hR' : sEnum S (idx hS) ∉ R := by rw [hm]; exact hR
            rw [P.ins_xc_not_mem I s R S _ hR', Category.assoc (toUnit _), pt_castX',
              P.ins_xc_not_mem I s R T k hR]
    · have hR : sEnum T k ∉ R := fun h => hS (hRS h)
      rw [Category.assoc (P.ins I s R S), P.ins_xc_not_mem I s S T k hS, comp_toUnit_assoc'',
        P.ins_xc_not_mem I s R T k hR]
  · rw [Category.assoc, ins_cc' P I s, ins_cc' P I s, ins_cc' P I s]

/-- The retraction of a subset onto itself is the identity. -/
theorem retr_self (R : Finset (Fin n)) : P.retr I s (subset_refl R) = 𝟙 _ := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [retr_xc, Category.id_comp]
    exact (xc_castX_eq P I s (idx_sEnum R j) _ rfl).trans (by simp)
  · rw [retr_cc' P I s, Category.id_comp]

/-- Retractions compose. -/
theorem retr_comp {R S T : Finset (Fin n)} (hRS : R ⊆ S) (hST : S ⊆ T) :
    P.retr I s hST ≫ P.retr I s hRS = P.retr I s (hRS.trans hST) := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · have hjR := Finset.orderEmbOfFin_mem R rfl j
    rw [Category.assoc, retr_xc, ← Category.assoc, retr_xc, Category.assoc, castX_castX, retr_xc]
    exact xc_castX_eq P I s (idx_congr _ _ (sEnum_idx (hRS hjR))) _ _
  · rw [Category.assoc, retr_cc' P I s, retr_cc' P I s, retr_cc' P I s]

/-- An insertion followed by a retraction is the retraction followed by the insertion through the
intersection. -/
theorem ins_retr_inter {U T W : Finset (Fin n)} (hUT : U ⊆ T) (hWT : W ⊆ T) :
    P.ins I s U T ≫ P.retr I s hWT =
      P.retr I s (Finset.inter_subset_left : U ∩ W ⊆ U) ≫ P.ins I s (U ∩ W) W := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · have hjW := Finset.orderEmbOfFin_mem W rfl j
    have hm : sEnum T (idx (hWT hjW)) = sEnum W j := sEnum_idx (hWT hjW)
    have hL : (P.ins I s U T ≫ P.retr I s hWT) ≫ P.xc I s W j =
        (P.ins I s U T ≫ P.xc I s T (idx (hWT hjW))) ≫ P.castX I s hm := by
      rw [Category.assoc (P.ins I s U T), retr_xc, Category.assoc (P.ins I s U T)]
    by_cases hU : sEnum W j ∈ U
    · have hU' : sEnum T (idx (hWT hjW)) ∈ U := by rw [hm]; exact hU
      have hUW : sEnum W j ∈ U ∩ W := Finset.mem_inter.2 ⟨hU, hjW⟩
      have hUW' := Finset.inter_subset_left (Finset.orderEmbOfFin_mem (U ∩ W) rfl (idx hUW))
      have hR : (P.retr I s (Finset.inter_subset_left : U ∩ W ⊆ U) ≫ P.ins I s (U ∩ W) W) ≫ P.xc I s W j =
          P.xc I s U (idx hUW') ≫ P.castX I s ((sEnum_idx hUW').trans (sEnum_idx hUW)) := by
        rw [Category.assoc (P.retr I s _), P.ins_xc_mem I s (U ∩ W) W j hUW, ← Category.assoc (P.retr I s _),
          retr_xc, Category.assoc (P.xc I s U _), castX_castX]
      rw [hL, hR, P.ins_xc_mem I s U T _ hU', Category.assoc (P.xc I s U (idx hU')), castX_castX]
      exact xc_castX_eq P I s (idx_congr hU' hUW' (hm.trans (sEnum_idx hUW).symm)) _ _
    · have hU' : sEnum T (idx (hWT hjW)) ∉ U := by rw [hm]; exact hU
      have hUW : sEnum W j ∉ U ∩ W := fun h => hU (Finset.mem_inter.1 h).1
      rw [hL, P.ins_xc_not_mem I s U T _ hU', Category.assoc (toUnit _), pt_castX',
        Category.assoc (P.retr I s _), P.ins_xc_not_mem I s (U ∩ W) W j hUW, comp_toUnit_assoc'']
  · rw [Category.assoc, retr_cc' P I s, ins_cc' P I s, Category.assoc, ins_cc' P I s, retr_cc' P I s]

/-- The map of a partial identity `S ⇀ T` with support `U ⊆ S ∩ T`: retract to `U`, then insert
basepoints. -/
noncomputable def rigidMap {S T U : Finset (Fin n)} (hUS : U ⊆ S) (_hUT : U ⊆ T) :
    P.OIS I s S ⟶ P.OIS I s T :=
  P.retr I s hUS ≫ P.ins I s U T

/-- Identities of the rigid subset category act as
identities. -/
theorem rigidMap_id (S : Finset (Fin n)) : P.rigidMap I s (subset_refl S) (subset_refl S) = 𝟙 _ := by
  rw [rigidMap, retr_self, ins_self, Category.comp_id]

/-- Composition of partial identities (supports intersect)
is respected, so insertions and retractions give a functor on the rigid subset category. -/
theorem rigidMap_comp {S T V U W : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) (hWT : W ⊆ T) (hWV : W ⊆ V) :
    P.rigidMap I s hUS hUT ≫ P.rigidMap I s hWT hWV =
      P.rigidMap I s ((Finset.inter_subset_left : U ∩ W ⊆ U).trans hUS)
        ((Finset.inter_subset_right : U ∩ W ⊆ W).trans hWV) := by
  simp only [rigidMap, Category.assoc]
  rw [← Category.assoc (P.ins I s U T), ins_retr_inter P I s hUT hWT, Category.assoc,
    ins_comp P I s Finset.inter_subset_right, ← Category.assoc, retr_comp]

/-- Inclusions are the partial identities with full support on the source. -/
lemma rigidMap_inclusion {S T : Finset (Fin n)} (h : S ⊆ T) :
    P.rigidMap I s (subset_refl S) h = P.ins I s S T := by
  rw [rigidMap, retr_self, Category.id_comp]

/-- Retractions are the partial identities with full support on the target. -/
lemma rigidMap_retraction {S T : Finset (Fin n)} (h : T ⊆ S) :
    P.rigidMap I s h (subset_refl T) = P.retr I s h := by
  rw [rigidMap, ins_self, Category.comp_id]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
