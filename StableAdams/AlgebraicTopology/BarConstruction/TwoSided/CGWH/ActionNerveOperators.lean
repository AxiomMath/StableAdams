module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The bar operators on the nerve of an action category

Under `N_n(X ⋊ G) ≅ X × Gⁿ`, a simplicial operator `θ : [m] → [n]` acts by
`(x, g) ↦ (x g₁ ⋯ g_{θ(0)}, (g_{θ(k)+1} ⋯ g_{θ(k+1)})_k)`: the label of the arrow from vertex `i` to
vertex `j` of a string is the product of the labels in between. In particular the first face is
`(x g₁, g₂, …)`, the last face drops `gₙ`, inner faces multiply neighbours, and degeneracies insert
the unit.
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

namespace ContRightAction

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G] (α : ContRightAction X G)

/-- The label of the arrow from vertex `i` to vertex `j` of a string. -/
def label {n : ℕ} (F : α.actionCat.Level n) (i j : Fin (n + 1)) (h : i ≤ j) : G :=
  (show X × G from ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2

lemma label_self {n : ℕ} (F : α.actionCat.Level n) (i : Fin (n + 1)) : α.label F i i le_rfl = 1 := by
  unfold label
  rw [show (homOfLE (le_refl i)) = 𝟙 i from rfl, F.map_id]
  rfl

lemma label_trans {n : ℕ} (F : α.actionCat.Level n) (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    α.label F i k (hij.trans hjk) = α.label F i j hij * α.label F j k hjk := by
  unfold label
  rw [show homOfLE (hij.trans hjk) = homOfLE hij ≫ homOfLE hjk from rfl, F.map_comp, ArrowCat.comp_val]
  rfl

lemma label_toLevel_succ {n : ℕ} (p : X × (Fin n → G)) (i : Fin n) :
    α.label (α.toLevel p) i.castSucc i.succ (Fin.castSucc_le_succ i) = p.2 i := by
  have := α.toLevel_map'_succ p i
  unfold label
  rw [show (homOfLE (Fin.castSucc_le_succ i)) = (homOfLE (by simp [Fin.le_def]) : (⟨i, by omega⟩ : Fin (n + 1)) ⟶
    ⟨i + 1, by omega⟩) from rfl]
  exact congrArg Prod.snd this

/-- **The bar operator formula**: `θ^*` acts on `X × Gⁿ` by the first vertex `x g₁ ⋯ g_{θ(0)}` and the
labels between consecutive image vertices. -/
theorem ofLevel_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (p : X × (Fin n → G)) :
    α.ofLevel (α.actionCat.levelMap θ (α.toLevel p)) =
      (α.vertex p.1 p.2 (θ.toOrderHom 0), fun k => α.label (α.toLevel p) (θ.toOrderHom k.castSucc)
        (θ.toOrderHom k.succ) (θ.toOrderHom.monotone (Fin.castSucc_le_succ k))) := by
  refine Prod.ext rfl (funext fun k => ?_)
  exact congrArg (fun φ => (show X × G from ((((α.toLevel p).map φ) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2)
    (Subsingleton.elim _ _)

end ContRightAction

end StableAdams.SectionedFibrationClassification
