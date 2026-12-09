module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Hom
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base on the all-rank internal action category

For `b : B' ⟶ B` and a map `β : P' ⟶ P` of graded permutative categories over `b`, the rank-wise
maps `(β.φX n s).left` and `(msb β s n).left` glue to scheme maps `TOb β s : O' ⟶ O`,
`TMb β s : M' ⟶ M` lying over `b`, commuting with every structure map of the all-rank internal
action categories. This is the change-of-base analogue of `TOF`, `TMF` (`Perm/TotalHom.lean`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  MonObj

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)}
  (β : BCHom b P' P) (s : SimplexCategoryᵒᵖ)

/-- The base-change map of rank-`n` arrows `(x, g) ↦ (β x, β g)`. -/
noncomputable def msb (n : ℕ) : (Over.map b).obj (P'.Ms s n) ⟶ P.Ms s n :=
  lift ((Over.map b).map (fst _ _) ≫ β.φX n s) ((Over.map b).map (snd _ _) ≫ β.φG n)

/-- The base-change map of all-rank objects. -/
noncomputable def TOb : P'.TO s ⟶ P.TO s := Limits.Sigma.map fun n => (β.φX n s).left

/-- The base-change map of all-rank arrows. -/
noncomputable def TMb : P'.TM s ⟶ P.TM s := Limits.Sigma.map fun n => (msb β s n).left

@[reassoc] lemma ι_TOb (n : ℕ) : P'.ιO s n ≫ TOb β s = (β.φX n s).left ≫ P.ιO s n := Sigma.ι_map _ _

@[reassoc] lemma ι_TMb (n : ℕ) : P'.ιM s n ≫ TMb β s = (msb β s n).left ≫ P.ιM s n := Sigma.ι_map _ _

@[reassoc] lemma msb_fst (n : ℕ) : msb β s n ≫ fst _ _ = (Over.map b).map (fst _ _) ≫ β.φX n s := lift_fst _ _

@[reassoc] lemma msb_snd (n : ℕ) : msb β s n ≫ snd _ _ = (Over.map b).map (snd _ _) ≫ β.φG n := lift_snd _ _

/-- The action identity of `β` with the universal point. -/
lemma BCHom.act_univ (n : ℕ) :
    (Over.map b).map (P'.act n s).act ≫ β.φX n s = msb β s n ≫ (P.act n s).act := by
  have H := β.act n s (fst (P'.Xs s n) (P'.G n)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  exact H

lemma BCHom.tX_univ (i j : ℕ) :
    (Over.map b).map (P'.tX i j s) ≫ β.φX (i + j) s =
      lift ((Over.map b).map (fst _ _) ≫ β.φX i s) ((Over.map b).map (snd _ _) ≫ β.φX j s) ≫ P.tX i j s := by
  have H := β.tX i j s (fst (P'.Xs s i) (P'.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  exact H

lemma BCHom.sig_univ (i j : ℕ) :
    (Over.map b).map (P'.sig i j s) ≫ β.φG (i + j) =
      lift ((Over.map b).map (fst _ _) ≫ β.φX i s) ((Over.map b).map (snd _ _) ≫ β.φX j s) ≫ P.sig i j s := by
  have H := β.sig i j s (fst (P'.Xs s i) (P'.Xs s j)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at H
  exact H

lemma TOb_pO : TOb β s ≫ P.pO s = P'.pO s ≫ b := by
  ext n; rw [ι_TOb_assoc, ι_pO, ι_pO_assoc]; exact Over.w (β.φX n s)

lemma TMb_pM : TMb β s ≫ P.pM s = P'.pM s ≫ b := by
  ext n; rw [ι_TMb_assoc, ι_pM, ι_pM_assoc]; exact Over.w (msb β s n)

theorem srcT_b : P'.srcT s ≫ TOb β s = TMb β s ≫ P.srcT s := by
  ext n
  rw [ι_srcT_assoc, ι_TOb, ι_TMb_assoc, ι_srcT, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg CommaMorphism.left (msb_fst β s n)).symm

theorem tgtT_b : P'.tgtT s ≫ TOb β s = TMb β s ≫ P.tgtT s := by
  ext n
  rw [ι_tgtT_assoc, ι_TOb, ι_TMb_assoc, ι_tgtT, ← Category.assoc, ← Category.assoc]
  congr 1
  exact congrArg CommaMorphism.left (BCHom.act_univ β s n)

lemma identT_b_rank (n : ℕ) :
    (Over.map b).map (lift (𝟙 (P'.Xs s n)) 1 : P'.Xs s n ⟶ P'.Ms s n) ≫ msb β s n =
      β.φX n s ≫ (lift (𝟙 (P.Xs s n)) 1 : P.Xs s n ⟶ P.Ms s n) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, msb_fst, ← Functor.map_comp_assoc, lift_fst]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, lift_fst, Category.comp_id]
  · rw [Category.assoc, msb_snd, ← Functor.map_comp_assoc, lift_snd, β.one, Category.assoc, lift_snd,
      comp_one]

theorem identT_b : P'.identT s ≫ TMb β s = TOb β s ≫ P.identT s := by
  ext n
  rw [ι_identT_assoc, ι_TMb, ι_TOb_assoc, ι_identT, ← Category.assoc, ← Category.assoc]
  congr 1
  exact congrArg CommaMorphism.left (identT_b_rank β s n)

lemma toUnit_map_left : (toUnit ((Over.map b).obj (𝟙_ (Over B')))).left = b := by
  simp

theorem unitT_b : P'.unitT s ≫ TOb β s = b ≫ P.unitT s := by
  rw [unitT, unitT, Category.assoc, ι_TOb, ← Category.assoc, ← Category.assoc]
  congr 1
  have H := β.pt 0 s (T := 𝟙_ (Over B'))
  rw [toUnit_unique (toUnit (𝟙_ (Over B'))) (𝟙 _), Category.id_comp] at H
  calc _ = (toUnit ((Over.map b).obj (𝟙_ (Over B')))).left ≫ (P.pt 0 s).left := congrArg CommaMorphism.left H
    _ = _ := by rw [toUnit_map_left]

lemma OO_b_cond : (pullback.fst (P'.pO s) (P'.pO s) ≫ TOb β s) ≫ P.pO s =
    (pullback.snd (P'.pO s) (P'.pO s) ≫ TOb β s) ≫ P.pO s := by
  rw [Category.assoc, Category.assoc, TOb_pO, ← Category.assoc, pullback.condition, Category.assoc]

/-- The base-change map of pairs of objects. -/
noncomputable abbrev OOb : pullback (P'.pO s) (P'.pO s) ⟶ pullback (P.pO s) (P.pO s) :=
  pullback.lift _ _ (OO_b_cond β s)

lemma ιOO_OOb (i j : ℕ) : P'.ιOO s i j ≫ OOb β s =
    (lift ((Over.map b).map (fst _ _) ≫ β.φX i s) ((Over.map b).map (snd _ _) ≫ β.φX j s) :
      (Over.map b).obj (P'.Xs s i ⊗ P'.Xs s j) ⟶ P.Xs s i ⊗ P.Xs s j).left ≫ P.ιOO s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιOO_fst_assoc, ι_TOb, Category.assoc, ιOO_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc,
      Over.map_map_left]
  · rw [Category.assoc, pullback.lift_snd, ιOO_snd_assoc, ι_TOb, Category.assoc, ιOO_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc,
      Over.map_map_left]

theorem tensO_b : OOb β s ≫ P.tensO s = P'.tensO s ≫ TOb β s := by
  refine P'.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOb, Category.assoc, ιOO_tensO, ιOO_tensO_assoc, ι_TOb,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg CommaMorphism.left (BCHom.tX_univ β s i j)).symm

lemma symT_b_rank (i j : ℕ) :
    (Over.map b).map (P'.symMs s i j) ≫ msb β s (i + j) =
      lift ((Over.map b).map (fst _ _) ≫ β.φX i s) ((Over.map b).map (snd _ _) ≫ β.φX j s) ≫
        P.symMs s i j := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, msb_fst, ← Functor.map_comp_assoc]
    simp only [symMs, lift_fst, Category.assoc]
    exact BCHom.tX_univ β s i j
  · rw [Category.assoc, msb_snd, ← Functor.map_comp_assoc]
    simp only [symMs, lift_snd, Category.assoc]
    exact BCHom.sig_univ β s i j

theorem symT_b : OOb β s ≫ P.symT s = P'.symT s ≫ TMb β s := by
  refine P'.decOO_ext s fun i j => ?_
  rw [← Category.assoc, ιOO_OOb, Category.assoc, ιOO_symT, ιOO_symT_assoc, ι_TMb, symMsL, symMsL,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg CommaMorphism.left (symT_b_rank β s i j)).symm

lemma MM_b_cond : (pullback.fst (P'.pM s) (P'.pM s) ≫ TMb β s) ≫ P.pM s =
    (pullback.snd (P'.pM s) (P'.pM s) ≫ TMb β s) ≫ P.pM s := by
  rw [Category.assoc, Category.assoc, TMb_pM, ← Category.assoc, pullback.condition, Category.assoc]

/-- The base-change map of pairs of arrows. -/
noncomputable abbrev MMb : pullback (P'.pM s) (P'.pM s) ⟶ pullback (P.pM s) (P.pM s) :=
  pullback.lift _ _ (MM_b_cond β s)

lemma ιMM_MMb (i j : ℕ) : P'.ιMM s i j ≫ MMb β s =
    (lift ((Over.map b).map (fst _ _) ≫ msb β s i) ((Over.map b).map (snd _ _) ≫ msb β s j) :
      (Over.map b).obj (P'.Ms s i ⊗ P'.Ms s j) ⟶ P.Ms s i ⊗ P.Ms s j).left ≫ P.ιMM s i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ιMM_fst_assoc, ι_TMb, Category.assoc, ιMM_fst]
    simp only [Over.lift_left, pullback.lift_fst_assoc, Over.comp_left, Over.fst_left, Category.assoc,
      Over.map_map_left]
  · rw [Category.assoc, pullback.lift_snd, ιMM_snd_assoc, ι_TMb, Category.assoc, ιMM_snd]
    simp only [Over.lift_left, pullback.lift_snd_assoc, Over.comp_left, Over.snd_left, Category.assoc,
      Over.map_map_left]

lemma tensM_b_rank (i j : ℕ) :
    (Over.map b).map (P'.tensMs s i j) ≫ msb β s (i + j) =
      lift ((Over.map b).map (fst _ _) ≫ msb β s i) ((Over.map b).map (snd _ _) ≫ msb β s j) ≫
        P.tensMs s i j := by
  apply CartesianMonoidalCategory.hom_ext
  · have H := β.tX i j s (fst (P'.Ms s i) (P'.Ms s j) ≫ fst _ _) (snd _ _ ≫ fst _ _)
    rw [Category.assoc, msb_fst, ← Functor.map_comp_assoc]
    simp only [tensMs, lift_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
      msb_fst]
    rw [H, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
  · have H := β.tG i j (fst (P'.Ms s i) (P'.Ms s j) ≫ snd _ _) (snd _ _ ≫ snd _ _)
    rw [Category.assoc, msb_snd, ← Functor.map_comp_assoc]
    simp only [tensMs, lift_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
      msb_snd]
    rw [H, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]

theorem tensM_b : MMb β s ≫ P.tensM s = P'.tensM s ≫ TMb β s := by
  refine P'.decMM_ext s fun i j => ?_
  rw [← Category.assoc, ιMM_MMb, Category.assoc, ιMM_tensM, ιMM_tensM_assoc, ι_TMb, tensMsL,
    tensMsL, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg CommaMorphism.left (tensM_b_rank β s i j)).symm

lemma C_b_cond : (pullback.fst (P'.tgtT s) (P'.srcT s) ≫ TMb β s) ≫ P.tgtT s =
    (pullback.snd (P'.tgtT s) (P'.srcT s) ≫ TMb β s) ≫ P.srcT s := by
  rw [Category.assoc, Category.assoc, ← tgtT_b, ← srcT_b, ← Category.assoc, ← Category.assoc,
    pullback.condition]

/-- The base-change map of composable pairs. -/
noncomputable abbrev Cb : pullback (P'.tgtT s) (P'.srcT s) ⟶ pullback (P.tgtT s) (P.srcT s) :=
  pullback.lift _ _ (C_b_cond β s)

lemma Cb_hc (n : ℕ) :
    ((Over.map b).map (P'.a1 s n) ≫ msb β s n) ≫ (P.act n s).act =
      ((Over.map b).map (P'.a2 s n) ≫ msb β s n) ≫ fst _ _ := by
  rw [Category.assoc, ← BCHom.act_univ, ← Functor.map_comp_assoc, P'.a1_act, Category.assoc, msb_fst,
    Functor.map_comp_assoc]

lemma ιC_Cb (n : ℕ) : P'.ιC s n ≫ Cb β s = (P.pairO s _ _ (Cb_hc β s n)).left ≫ P.ιC s n := by
  rw [pairO_ιC]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ιC_fst_assoc, ι_TMb, Over.comp_left]
    simp only [a1, Over.homMk_left, Category.assoc, Over.map_map_left]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ιC_snd_assoc, ι_TMb, Over.comp_left]
    simp only [a2, Over.homMk_left, Category.assoc, Over.map_map_left]

lemma compT_b_rank (n : ℕ) :
    (Over.map b).map (P'.compRank s n) ≫ msb β s n =
      lift (((Over.map b).map (P'.a1 s n) ≫ msb β s n) ≫ fst _ _)
        ((((Over.map b).map (P'.a1 s n) ≫ msb β s n) ≫ snd _ _) *
          (((Over.map b).map (P'.a2 s n) ≫ msb β s n) ≫ snd _ _)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, msb_fst, ← Functor.map_comp_assoc, compRank_fst, lift_fst, Category.assoc,
      msb_fst, Functor.map_comp_assoc]
  · rw [Category.assoc, msb_snd, ← Functor.map_comp_assoc, compRank, lift_snd, β.mul, lift_snd]
    simp only [Functor.map_comp, Category.assoc, msb_snd]

theorem compT_b : Cb β s ≫ P.compT s = P'.compT s ≫ TMb β s := by
  refine P'.decC_ext s fun n => ?_
  rw [← Category.assoc, ιC_Cb, Category.assoc, pairO_compT, ιC_compT_assoc, ι_TMb, compL,
    ← Category.assoc]
  congr 1
  exact (congrArg CommaMorphism.left (compT_b_rank β s n)).symm

/-! ### Compatibility with the simplicial operators -/

variable {s} {s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
