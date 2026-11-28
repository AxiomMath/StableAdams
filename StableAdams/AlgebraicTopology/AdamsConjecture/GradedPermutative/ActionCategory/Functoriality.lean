module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the all-rank internal action category
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} {P Q R : GradedPermCat (Over B)} (F : GradedPermCat.Hom P Q)
  (s : SimplexCategoryᵒᵖ)

/-- The map of rank-`n` arrows `(x, g) ↦ (F x, F g)`. -/
noncomputable def msMapF (n : ℕ) : P.Ms s n ⟶ Q.Ms s n := lift (fst _ _ ≫ (F.fX n).app s) (snd _ _ ≫ F.fG n)

/-- The map of all-rank objects. -/
noncomputable def TOF : P.TO s ⟶ Q.TO s := Limits.Sigma.map fun n => ((F.fX n).app s).left

/-- The map of all-rank arrows. -/
noncomputable def TMF : P.TM s ⟶ Q.TM s := Limits.Sigma.map fun n => (msMapF F s n).left

@[reassoc] lemma ι_TOF (n : ℕ) : P.ιO s n ≫ TOF F s = ((F.fX n).app s).left ≫ Q.ιO s n := Sigma.ι_map _ _

@[reassoc] lemma ι_TMF (n : ℕ) : P.ιM s n ≫ TMF F s = (msMapF F s n).left ≫ Q.ιM s n := Sigma.ι_map _ _

lemma TOF_pO : TOF F s ≫ Q.pO s = P.pO s := by
  ext n; rw [ι_TOF_assoc, ι_pO, ι_pO]; exact Over.w _

lemma TMF_pM : TMF F s ≫ Q.pM s = P.pM s := by
  ext n; rw [ι_TMF_assoc, ι_pM, ι_pM]; exact Over.w _

theorem srcT_F : P.srcT s ≫ TOF F s = TMF F s ≫ Q.srcT s := by
  ext n
  rw [ι_srcT_assoc, ι_TOF, ι_TMF_assoc, ι_srcT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left, msMapF, lift_fst]

theorem tgtT_F : P.tgtT s ≫ TOF F s = TMF F s ≫ Q.tgtT s := by
  ext n
  rw [ι_tgtT_assoc, ι_TOF, ι_TMF_assoc, ι_tgtT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left, msMapF]
  have H := F.act n s (fst (P.Xs s n) (P.G n)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [H]

theorem identT_F : P.identT s ≫ TMF F s = TOF F s ≫ Q.identT s := by
  ext n
  rw [ι_identT_assoc, ι_TMF, ι_TOF_assoc, ι_identT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp only [msMapF, Category.assoc, lift_fst, lift_fst_assoc, Category.id_comp, Category.comp_id]
  · simp only [msMapF, Category.assoc, lift_snd, lift_snd_assoc, comp_one]
    rw [F.fG_one]

theorem unitT_F : P.unitT s ≫ TOF F s = Q.unitT s := by
  rw [unitT, Category.assoc, ι_TOF, ← Category.assoc, ← Over.comp_left, F.pt, unitT]

lemma OO_F_cond : (pullback.fst (P.pO s) (P.pO s) ≫ TOF F s) ≫ Q.pO s =
    (pullback.snd (P.pO s) (P.pO s) ≫ TOF F s) ≫ Q.pO s := by
  rw [Category.assoc, Category.assoc, TOF_pO]; exact pullback.condition

/-- The map of pairs of objects. -/
noncomputable abbrev OOF : pullback (P.pO s) (P.pO s) ⟶ pullback (Q.pO s) (Q.pO s) :=
  pullback.lift _ _ (OO_F_cond F s)

lemma ιOO_OOF (i j : ℕ) : P.ιOO s i j ≫ OOF F s =
    (lift (fst _ _ ≫ (F.fX i).app s) (snd _ _ ≫ (F.fX j).app s) :
      P.Xs s i ⊗ P.Xs s j ⟶ Q.Xs s i ⊗ Q.Xs s j).left ≫ Q.ιOO s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιOO_fst_assoc, ι_TOF, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιOO_snd_assoc, ι_TOF, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

theorem tensO_F : OOF F s ≫ Q.tensO s = P.tensO s ≫ TOF F s := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOF, Category.assoc, ιOO_tensO, ιOO_tensO_assoc, ι_TOF,
    ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  have H := F.tX i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [H]

theorem symT_F : OOF F s ≫ Q.symT s = P.symT s ≫ TMF F s := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOF, Category.assoc, ιOO_symT, ιOO_symT_assoc, ι_TMF, symMsL, symMsL,
    ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · have H := F.tX i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at H
    simp only [symMs, msMapF, Category.assoc, lift_fst, lift_fst_assoc]
    exact H.symm
  · have H := F.sig i j s (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at H
    simp only [symMs, msMapF, Category.assoc, lift_snd, lift_snd_assoc]
    exact H.symm

lemma MM_F_cond : (pullback.fst (P.pM s) (P.pM s) ≫ TMF F s) ≫ Q.pM s =
    (pullback.snd (P.pM s) (P.pM s) ≫ TMF F s) ≫ Q.pM s := by
  rw [Category.assoc, Category.assoc, TMF_pM]; exact pullback.condition

/-- The map of pairs of arrows. -/
noncomputable abbrev MMF : pullback (P.pM s) (P.pM s) ⟶ pullback (Q.pM s) (Q.pM s) :=
  pullback.lift _ _ (MM_F_cond F s)

lemma ιMM_MMF (i j : ℕ) : P.ιMM s i j ≫ MMF F s =
    (lift (fst _ _ ≫ msMapF F s i) (snd _ _ ≫ msMapF F s j) :
      P.Ms s i ⊗ P.Ms s j ⟶ Q.Ms s i ⊗ Q.Ms s j).left ≫ Q.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιMM_fst_assoc, ι_TMF, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιMM_snd_assoc, ι_TMF, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

theorem tensM_F : MMF F s ≫ Q.tensM s = P.tensM s ≫ TMF F s := by
  refine P.decMM_ext s fun i j => ?_
  rw [← Category.assoc, ιMM_MMF, Category.assoc, ιMM_tensM, ιMM_tensM_assoc, ι_TMF, tensMsL,
    tensMsL, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · have H := F.tX i j s (fst (P.Ms s i) (P.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    simp only [tensMs, msMapF, Category.assoc, lift_fst, lift_fst_assoc, comp_lift, comp_lift_assoc,
      lift_snd_assoc] at H ⊢
    exact H.symm
  · have H := F.tG i j (fst (P.Ms s i) (P.Ms s j) ≫ snd _ _) (snd _ _ ≫ snd _ _)
    simp only [tensMs, msMapF, Category.assoc, lift_snd, lift_snd_assoc, comp_lift, comp_lift_assoc,
      lift_fst_assoc] at H ⊢
    exact H.symm

lemma C_F_cond : (pullback.fst (P.tgtT s) (P.srcT s) ≫ TMF F s) ≫ Q.tgtT s =
    (pullback.snd (P.tgtT s) (P.srcT s) ≫ TMF F s) ≫ Q.srcT s := by
  rw [Category.assoc, Category.assoc, ← tgtT_F, ← srcT_F, ← Category.assoc, ← Category.assoc,
    pullback.condition]

/-- The map of composable pairs. -/
noncomputable abbrev CF : pullback (P.tgtT s) (P.srcT s) ⟶ pullback (Q.tgtT s) (Q.srcT s) :=
  pullback.lift _ _ (C_F_cond F s)

lemma CF_hc (n : ℕ) :
    (P.a1 s n ≫ msMapF F s n) ≫ (Q.act n s).act = (P.a2 s n ≫ msMapF F s n) ≫ fst _ _ := by
  have H := F.act n s (fst (P.Xs s n) (P.G n)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [Category.assoc, msMapF, ← H, ← Category.assoc, P.a1_act, Category.assoc, Category.assoc, lift_fst]

lemma ιC_CF (n : ℕ) : P.ιC s n ≫ CF F s = (Q.pairO s _ _ (CF_hc F s n)).left ≫ Q.ιC s n := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιC_fst_assoc, ι_TMF, Over.comp_left]
    simp only [a1, Over.homMk_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ιC_snd_assoc, ι_TMF, Over.comp_left]
    simp only [a2, Over.homMk_left, Category.assoc]

theorem compT_F : CF F s ≫ Q.compT s = P.compT s ≫ TMF F s := by
  refine P.decC_ext s fun n => ?_
  rw [← Category.assoc, ιC_CF, Category.assoc, pairO_compT, ιC_compT_assoc, ι_TMF, compL,
    ← Category.assoc, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp only [compRank, msMapF, Category.assoc, lift_fst, lift_fst_assoc]
  · simp only [compRank, msMapF, Category.assoc, lift_snd, lift_snd_assoc]
    rw [F.fG_mul, Category.assoc, Category.assoc]

/-! ### Compatibility with the simplicial operators and with composition of functors -/

variable {s} {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')

variable (P) (s)

variable {P} (G : GradedPermCat.Hom Q R)

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
