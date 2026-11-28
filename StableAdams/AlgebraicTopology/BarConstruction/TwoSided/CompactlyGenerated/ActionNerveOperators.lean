module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerve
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

(WH-free copy for k-spaces: weak Hausdorffness is not assumed.)
-/

open CategoryTheory TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

namespace KBar

universe u

namespace KRightAction

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G] (α : KRightAction X G) [UCompactlyGeneratedSpace.{u} X]

/-- The label of the arrow from vertex `i` to vertex `j` of a string. -/
def label {n : ℕ} (F : α.actionCat.Level n) (i j : Fin (n + 1)) (h : i ≤ j) : G :=
  (show X × G from ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2

lemma label_congr {n : ℕ} (F : α.actionCat.Level n) {i i' j j' : Fin (n + 1)} (hi : i = i') (hj : j = j')
    (h : i ≤ j) : α.label F i j h = α.label F i' j' (hi ▸ hj ▸ h) := by
  subst hi hj; rfl

lemma label_self {n : ℕ} (F : α.actionCat.Level n) (i : Fin (n + 1)) : α.label F i i le_rfl = 1 := by
  unfold label
  rw [show (homOfLE (le_refl i)) = 𝟙 i from rfl, F.map_id]
  rfl

lemma label_toLevel_succ {n : ℕ} (p : X × (Fin n → G)) (i : Fin n) :
    α.label (α.toLevel p) i.castSucc i.succ (Fin.castSucc_le_succ i) = p.2 i := by
  have := α.toLevel_map'_succ p i
  unfold label
  rw [show (homOfLE (Fin.castSucc_le_succ i)) = (homOfLE (by simp [Fin.le_def]) : (⟨i, by omega⟩ : Fin (n + 1)) ⟶
    ⟨i + 1, by omega⟩) from rfl]
  exact congrArg Prod.snd this

end KRightAction

end KBar

end StableAdams.SectionedFibrationClassification
