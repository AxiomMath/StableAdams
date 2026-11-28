module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-rank internal action category is simplicial
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) {s s' s'' : SimplexCategoryᵒᵖ}

section maps

variable (α : s ⟶ s')

/-- The simplicial map on rank-`n` arrows `(x, g) ↦ (α^* x, g)`. -/
noncomputable def msMap (n : ℕ) : P.Ms s n ⟶ P.Ms s' n := lift (fst _ _ ≫ (P.X n).map α) (snd _ _)

/-- The simplicial map on all-rank objects. -/
noncomputable def TOmap : P.TO s ⟶ P.TO s' := Limits.Sigma.map fun n => ((P.X n).map α).left

/-- The simplicial map on all-rank arrows. -/
noncomputable def TMmap : P.TM s ⟶ P.TM s' := Limits.Sigma.map fun n => (P.msMap α n).left

@[reassoc] lemma ι_TOmap (n : ℕ) : P.ιO s n ≫ P.TOmap α = ((P.X n).map α).left ≫ P.ιO s' n :=
  Sigma.ι_map _ _

@[reassoc] lemma ι_TMmap (n : ℕ) : P.ιM s n ≫ P.TMmap α = (P.msMap α n).left ≫ P.ιM s' n :=
  Sigma.ι_map _ _

lemma TOmap_pO : P.TOmap α ≫ P.pO s' = P.pO s := by
  ext n; rw [ι_TOmap_assoc, ι_pO, ι_pO]; exact Over.w _

lemma TMmap_pM : P.TMmap α ≫ P.pM s' = P.pM s := by
  ext n; rw [ι_TMmap_assoc, ι_pM, ι_pM]; exact Over.w _

end maps

section structure_maps

variable (α : s ⟶ s')

theorem srcT_simp : P.srcT s ≫ P.TOmap α = P.TMmap α ≫ P.srcT s' := by
  ext n
  rw [ι_srcT_assoc, ι_TOmap, ι_TMmap_assoc, ι_srcT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left, msMap, lift_fst]

theorem tgtT_simp : P.tgtT s ≫ P.TOmap α = P.TMmap α ≫ P.tgtT s' := by
  ext n
  rw [ι_tgtT_assoc, ι_TOmap, ι_TMmap_assoc, ι_tgtT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left, msMap]
  have H := P.act_natural n α (fst (P.Xs s n) (P.G n)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [H]

theorem identT_simp : P.identT s ≫ P.TMmap α = P.TOmap α ≫ P.identT s' := by
  ext n
  rw [ι_identT_assoc, ι_TMmap, ι_TOmap_assoc, ι_identT, ← Category.assoc, ← Category.assoc,
    ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp only [msMap, Category.assoc, lift_fst, lift_fst_assoc, Category.id_comp, Category.comp_id]
  · simp only [msMap, Category.assoc, lift_snd, lift_snd_assoc, comp_one]

theorem unitT_simp : P.unitT s ≫ P.TOmap α = P.unitT s' := by
  rw [unitT, Category.assoc, ι_TOmap, ← Category.assoc, ← Over.comp_left, P.pt_natural, unitT]

lemma OO_simp_cond : (pullback.fst (P.pO s) (P.pO s) ≫ P.TOmap α) ≫ P.pO s' =
    (pullback.snd (P.pO s) (P.pO s) ≫ P.TOmap α) ≫ P.pO s' := by
  rw [Category.assoc, Category.assoc, TOmap_pO]; exact pullback.condition

/-- The simplicial map on pairs of objects. -/
noncomputable abbrev OOmap : pullback (P.pO s) (P.pO s) ⟶ pullback (P.pO s') (P.pO s') :=
  pullback.lift _ _ (P.OO_simp_cond α)

lemma ιOO_OOmap (i j : ℕ) : P.ιOO s i j ≫ P.OOmap α =
    (lift (fst _ _ ≫ (P.X i).map α) (snd _ _ ≫ (P.X j).map α) :
      P.Xs s i ⊗ P.Xs s j ⟶ P.Xs s' i ⊗ P.Xs s' j).left ≫ P.ιOO s' i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιOO_fst_assoc, ι_TOmap, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιOO_snd_assoc, ι_TOmap, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

theorem tensO_simp : P.OOmap α ≫ P.tensO s' = P.tensO s ≫ P.TOmap α := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOmap, Category.assoc, ιOO_tensO, ιOO_tensO_assoc, ι_TOmap,
    ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  have H := P.tX_natural i j α (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [H]

theorem symT_simp : P.OOmap α ≫ P.symT s' = P.symT s ≫ P.TMmap α := by
  refine P.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOmap, Category.assoc, ιOO_symT, ιOO_symT_assoc, ι_TMmap, symMsL, symMsL,
    ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · have H := P.tX_natural i j α (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at H
    simp only [symMs, msMap, Category.assoc, lift_fst, lift_fst_assoc]
    exact H
  · have H := P.sig_natural_simp i j α (fst (P.Xs s i) (P.Xs s j)) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at H
    simp only [symMs, msMap, Category.assoc, lift_snd, lift_snd_assoc]
    exact H

lemma MM_simp_cond : (pullback.fst (P.pM s) (P.pM s) ≫ P.TMmap α) ≫ P.pM s' =
    (pullback.snd (P.pM s) (P.pM s) ≫ P.TMmap α) ≫ P.pM s' := by
  rw [Category.assoc, Category.assoc, TMmap_pM]; exact pullback.condition

/-- The simplicial map on pairs of arrows. -/
noncomputable abbrev MMmap : pullback (P.pM s) (P.pM s) ⟶ pullback (P.pM s') (P.pM s') :=
  pullback.lift _ _ (P.MM_simp_cond α)

lemma ιMM_MMmap (i j : ℕ) : P.ιMM s i j ≫ P.MMmap α =
    (lift (fst _ _ ≫ P.msMap α i) (snd _ _ ≫ P.msMap α j) :
      P.Ms s i ⊗ P.Ms s j ⟶ P.Ms s' i ⊗ P.Ms s' j).left ≫ P.ιMM s' i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιMM_fst_assoc, ι_TMmap, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ιMM_snd_assoc, ι_TMmap, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc]

theorem tensM_simp : P.MMmap α ≫ P.tensM s' = P.tensM s ≫ P.TMmap α := by
  refine P.decMM_ext s fun i j => ?_
  rw [← Category.assoc, ιMM_MMmap, Category.assoc, ιMM_tensM, ιMM_tensM_assoc, ι_TMmap, tensMsL,
    tensMsL, ← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · have H := P.tX_natural i j α (fst (P.Ms s i) (P.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    simp only [tensMs, msMap, Category.assoc, lift_fst, lift_fst_assoc, comp_lift, comp_lift_assoc,
      lift_snd_assoc] at H ⊢
    exact H
  · simp only [tensMs, msMap, Category.assoc, lift_snd, lift_snd_assoc, comp_lift, comp_lift_assoc,
      lift_fst_assoc]

lemma C_simp_cond : (pullback.fst (P.tgtT s) (P.srcT s) ≫ P.TMmap α) ≫ P.tgtT s' =
    (pullback.snd (P.tgtT s) (P.srcT s) ≫ P.TMmap α) ≫ P.srcT s' := by
  rw [Category.assoc, Category.assoc, ← tgtT_simp, ← srcT_simp, ← Category.assoc, ← Category.assoc,
    pullback.condition]

/-- The simplicial map on composable pairs. -/
noncomputable abbrev Cmap : pullback (P.tgtT s) (P.srcT s) ⟶ pullback (P.tgtT s') (P.srcT s') :=
  pullback.lift _ _ (P.C_simp_cond α)

lemma Cmap_hc (n : ℕ) : (P.a1 s n ≫ P.msMap α n) ≫ (P.act n s').act = (P.a2 s n ≫ P.msMap α n) ≫ fst _ _ := by
  have H := P.act_natural n α (fst (P.Xs s n) (P.G n)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  rw [Category.assoc, msMap, H, ← Category.assoc, P.a1_act, Category.assoc, Category.assoc, lift_fst]

lemma ιC_Cmap (n : ℕ) : P.ιC s n ≫ P.Cmap α = (P.pairO s' _ _ (P.Cmap_hc α n)).left ≫ P.ιC s' n := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιC_fst_assoc, ι_TMmap, Over.comp_left]
    simp only [a1, Over.homMk_left, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ιC_snd_assoc, ι_TMmap, Over.comp_left]
    simp only [a2, Over.homMk_left, Category.assoc]

theorem compT_simp : P.Cmap α ≫ P.compT s' = P.compT s ≫ P.TMmap α := by
  refine P.decC_ext s fun n => ?_
  rw [← Category.assoc, ιC_Cmap, Category.assoc, pairO_compT, ιC_compT_assoc, ι_TMmap, compL,
    ← Category.assoc, ← Over.comp_left]
  congr 2
  apply CartesianMonoidalCategory.hom_ext
  · simp only [compRank, msMap, Category.assoc, lift_fst, lift_fst_assoc]
  · simp only [compRank, msMap, Category.assoc, lift_snd, lift_snd_assoc]

end structure_maps

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
