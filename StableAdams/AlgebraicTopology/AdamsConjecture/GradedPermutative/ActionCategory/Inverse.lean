module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inverses in the all-rank internal action category

The all-rank arrow scheme
has the inverse `(x, g) ↦ (x g, g⁻¹)`, glued from the fixed ranks; it exchanges source and target and
is a two-sided inverse for composition. Hence every arrow of the internal action category, and of
each of its categories of test-scheme points, is invertible.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (s : SimplexCategoryᵒᵖ)

/-- The fixed-rank inverse `(x, g) ↦ (x g, g⁻¹)`. -/
noncomputable def invRank (n : ℕ) : P.Ms s n ⟶ P.Ms s n := lift (P.act n s).act (snd _ _ ≫ ι)

/-- The all-rank inverse. -/
noncomputable def invT : P.TM s ⟶ P.TM s := Limits.Sigma.map fun n => (P.invRank s n).left

@[reassoc] lemma ι_invT (n : ℕ) : P.ιM s n ≫ P.invT s = (P.invRank s n).left ≫ P.ιM s n :=
  Sigma.ι_map _ _

lemma invRank_fst (n : ℕ) : P.invRank s n ≫ fst _ _ = (P.act n s).act := lift_fst _ _

lemma invRank_act (n : ℕ) : P.invRank s n ≫ (P.act n s).act = fst _ _ := by
  have h := (P.act n s).act_mul (fst (P.Xs s n) (P.G n)) (snd _ _) ((snd _ _)⁻¹)
  rw [lift_fst_snd, Category.id_comp, _root_.mul_inv_cancel, (P.act n s).act_one] at h
  exact h

lemma invRank_snd (n : ℕ) : P.invRank s n ≫ snd _ _ = (snd _ _)⁻¹ := lift_snd _ _

lemma invRank_hc (n : ℕ) : 𝟙 (P.Ms s n) ≫ (P.act n s).act = P.invRank s n ≫ fst _ _ := by
  rw [Category.id_comp, invRank_fst]

lemma invRank_hc' (n : ℕ) : P.invRank s n ≫ (P.act n s).act = 𝟙 (P.Ms s n) ≫ fst _ _ := by
  rw [Category.id_comp, invRank_act]

theorem invT_srcT : P.invT s ≫ P.srcT s = P.tgtT s := by
  ext n
  rw [ι_invT_assoc, ι_srcT, ι_tgtT, ← Category.assoc, ← Over.comp_left, invRank_fst]

theorem invT_tgtT : P.invT s ≫ P.tgtT s = P.srcT s := by
  ext n
  rw [ι_invT_assoc, ι_tgtT, ι_srcT, ← Category.assoc, ← Over.comp_left, invRank_act]

lemma invT_pM : P.invT s ≫ P.pM s = P.pM s := by
  have := congrArg (· ≫ P.pO s) (P.invT_srcT s)
  simpa only [Category.assoc, srcT_pO, tgtT_pO] using this

lemma comp_inv_cond : 𝟙 (P.TM s) ≫ P.tgtT s = P.invT s ≫ P.srcT s := by
  rw [Category.id_comp, invT_srcT]

lemma inv_comp_cond : P.invT s ≫ P.tgtT s = 𝟙 (P.TM s) ≫ P.srcT s := by
  rw [Category.id_comp, invT_tgtT]

/-- An arrow followed by its inverse is the identity of its source. -/
theorem compT_invT : pullback.lift _ _ (P.comp_inv_cond s) ≫ P.compT s = P.srcT s ≫ P.identT s := by
  ext n
  have e : P.ιM s n ≫ pullback.lift _ _ (P.comp_inv_cond s) =
      (P.pairO s (𝟙 _) (P.invRank s n) (P.invRank_hc s n)).left ≫ P.ιC s n := by
    rw [pairO_ιC]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id, Over.id_left,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ι_invT]
  rw [← Category.assoc, e, Category.assoc, pairO_compT, ι_srcT_assoc, ι_identT, ← Category.assoc,
    ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [lift_snd, Category.id_comp, invRank_snd, _root_.mul_inv_cancel, Category.assoc, lift_snd,
      MonObj.comp_one]

/-- The inverse followed by the arrow is the identity of its target. -/
theorem invT_compT : pullback.lift _ _ (P.inv_comp_cond s) ≫ P.compT s = P.tgtT s ≫ P.identT s := by
  ext n
  have e : P.ιM s n ≫ pullback.lift _ _ (P.inv_comp_cond s) =
      (P.pairO s (P.invRank s n) (𝟙 _) (P.invRank_hc' s n)).left ≫ P.ιC s n := by
    rw [pairO_ιC]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι_invT]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id, Over.id_left,
        Category.id_comp]
  rw [← Category.assoc, e, Category.assoc, pairO_compT, ι_tgtT_assoc, ι_identT, ← Category.assoc,
    ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, invRank_fst, Category.assoc, lift_fst, Category.comp_id]
  · rw [lift_snd, Category.id_comp, invRank_snd, _root_.inv_mul_cancel, Category.assoc, lift_snd,
      MonObj.comp_one]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
