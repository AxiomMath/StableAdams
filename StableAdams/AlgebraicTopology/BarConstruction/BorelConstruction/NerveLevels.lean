module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinates on the nerve levels of an action category of a group

For a continuous right action of a group `G` on `X`, a string of the action category `X ⋊ G` is
determined by its first vertex and its labels `(x, g₁, …, gₙ)` (`StableAdams.SectionedFibrationClassification.ContRightAction`
`ofLevel`, `toLevel`).  In terms of the partial products `Hⱼ = g₁ ⋯ gⱼ`, the arrow from the `i`-th
to the `j`-th vertex carries the label `Hᵢ⁻¹ Hⱼ` (`ActionLevel.label_eq`), and the simplicial
operator `θ^*` sends `(x, H)` to `(x · H_{θ 0}, H_{θ 0}⁻¹ H_{θ ·})` (`ActionLevel.ofLevel_levelMap`,
`ActionLevel.pprod_levelMap`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G]
  (α : ContRightAction X G)

namespace ActionLevel

/-- The partial products `pprod g i = g₁ ⋯ gᵢ`. -/
abbrev H {n : ℕ} (g : Fin n → G) (i : Fin (n + 1)) : G := ContRightAction.pprod g i

/-- The label of the arrow `i ⟶ j` of a string. -/
abbrev label {n : ℕ} (F : α.actionCat.Level n) (i j : Fin (n + 1)) (h : i ≤ j) : G :=
  (show X × G from ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2

theorem label_succ {n : ℕ} (F : α.actionCat.Level n) (k : Fin n) :
    label α F k.castSucc k.succ (Fin.castSucc_le_succ k) = (α.ofLevel F).2 k :=
  rfl

/-- **The label of the arrow `i ⟶ j`** is `Hᵢ⁻¹ Hⱼ`. -/
theorem label_eq {n : ℕ} (F : α.actionCat.Level n) (i : Fin (n + 1)) :
    ∀ (j : Fin (n + 1)) (h : i ≤ j),
      label α F i j h = (H (α.ofLevel F).2 i)⁻¹ * H (α.ofLevel F).2 j := by
  refine Fin.induction ?_ (fun k ih => ?_)
  · intro h
    obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _)
    rw [label, show (homOfLE h : (0 : Fin (n + 1)) ⟶ 0) = 𝟙 _ from Subsingleton.elim _ _,
      F.map_id, ArrowCat.id_val, inv_mul_cancel]
    rfl
  · intro h
    by_cases hi : i = k.succ
    · subst hi
      rw [label, show (homOfLE h : k.succ ⟶ k.succ) = 𝟙 _ from Subsingleton.elim _ _,
        F.map_id, ArrowCat.id_val, inv_mul_cancel]
      rfl
    · have hik : i ≤ k.castSucc := by
        rw [Fin.le_def] at h ⊢
        have : (i : ℕ) ≠ k + 1 := fun e => hi (Fin.ext (by simpa using e))
        simp only [Fin.val_succ] at h
        simp only [Fin.val_castSucc]
        omega
      have e : label α F i k.succ h =
          label α F i k.castSucc hik * label α F k.castSucc k.succ (Fin.castSucc_le_succ k) := by
        rw [label, show (homOfLE h : i ⟶ k.succ) =
          homOfLE hik ≫ homOfLE (Fin.castSucc_le_succ k) from Subsingleton.elim _ _,
          F.map_comp, ArrowCat.comp_val]
        rfl
      rw [e, ih hik, label_succ]
      show _ = _ * ContRightAction.pprod _ _
      rw [ContRightAction.pprod_succ, mul_assoc]

theorem label_eq' {n : ℕ} (F : α.actionCat.Level n) (i j : Fin (n + 1)) (h : i ≤ j) :
    label α F i j h = (H (α.ofLevel F).2 i)⁻¹ * H (α.ofLevel F).2 j :=
  label_eq α F i j h

/-- The coordinates of `θ^* F`. -/
theorem ofLevel_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (F : α.actionCat.Level n) :
    α.ofLevel (α.actionCat.levelMap θ F) =
      (F.obj (θ.toOrderHom 0), fun i => (H (α.ofLevel F).2 (θ.toOrderHom i.castSucc))⁻¹ *
        H (α.ofLevel F).2 (θ.toOrderHom i.succ)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only
  rw [← label_eq' α F _ _ (θ.toOrderHom.monotone (Fin.castSucc_le_succ i))]
  change (show X × G from (((α.actionCat.levelMap θ F).map' i (i + 1) : _ ⟶ _) :
    ArrowCat.Hom _ _ _).val).2 = _
  rfl

theorem pprod_telescope {m : ℕ} (K : Fin (m + 1) → G) :
    ∀ k : Fin (m + 1), H (fun i : Fin m => (K i.castSucc)⁻¹ * K i.succ) k = (K 0)⁻¹ * K k := by
  refine Fin.induction ?_ (fun k ih => ?_)
  · show ContRightAction.pprod _ 0 = _
    rw [ContRightAction.pprod_zero, inv_mul_cancel]
  · show ContRightAction.pprod _ _ = _
    rw [ContRightAction.pprod_succ]
    change H _ k.castSucc * _ = _
    rw [ih, mul_assoc, mul_inv_cancel_left]

/-- The partial products of `θ^* F`. -/
theorem pprod_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (F : α.actionCat.Level n) (k : Fin (m + 1)) :
    H (α.ofLevel (α.actionCat.levelMap θ F)).2 k =
      (H (α.ofLevel F).2 (θ.toOrderHom 0))⁻¹ * H (α.ofLevel F).2 (θ.toOrderHom k) := by
  rw [ofLevel_levelMap]
  exact pprod_telescope (fun i => H (α.ofLevel F).2 (θ.toOrderHom i)) k

/-- The first vertex of `θ^* F`. -/
theorem fst_ofLevel_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (F : α.actionCat.Level n) :
    (α.ofLevel (α.actionCat.levelMap θ F)).1 =
      α.act (α.ofLevel F).1 (H (α.ofLevel F).2 (θ.toOrderHom 0)) := by
  rw [ofLevel_levelMap]
  exact (α.vertex_ofLevel F _).symm

end ActionLevel

end StableAdams.ConnectiveComplexKTheory
