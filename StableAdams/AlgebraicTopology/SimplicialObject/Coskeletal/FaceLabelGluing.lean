module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Gluing labels of faces of a simplex

Fix `k` and a type `Q`. A *labelling* of `⦋N⦌` is a function `(⦋k⦌ ⟶ ⦋N⦌) → Q`. Given labellings
`ws a` of the faces `δ a : ⦋N⦌ ⟶ ⦋N + 1⦌`, a labelling of `⦋N + 1⦌` restricts to them along
`β ↦ β ≫ δ a`. Maps `α : ⦋k⦌ ⟶ ⦋N + 1⦌` missing a vertex `a` factor through `δ a`.

* `PairwiseConsistent ws`: if `α` misses `a` and `b`, the labels of its two factorizations agree;
* **`glue ws free`**: the labelling that uses `ws` on non-surjective maps and `free` on surjective
  ones; `glue_comp_δ`: it restricts to `ws a` along every face;
* **`pairwiseConsistent_of_compat`**: compatibility of the faces (`δ_i ws_{j+1} = δ_j ws_i` for
  `i ≤ j`) implies pairwise consistency.
-/

open CategoryTheory Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {Q : Type*} {k : ℕ}

/-- `α` misses the vertex `a`. -/
def Misses {N : ℕ} (α : ⦋k⦌ ⟶ ⦋N⦌) (a : Fin (N + 1)) : Prop := ∀ t, α.toOrderHom t ≠ a

lemma misses_comp_δ {N : ℕ} (β : ⦋k⦌ ⟶ ⦋N⦌) (a : Fin (N + 2)) : Misses (β ≫ δ a) a := by
  intro t
  simp [δ, Fin.succAbove_ne]

/-- Pairwise consistency of face labellings. -/
def PairwiseConsistent {N : ℕ} (ws : Fin (N + 2) → (⦋k⦌ ⟶ ⦋N⦌) → Q) : Prop :=
  ∀ (a b : Fin (N + 2)) (α : ⦋k⦌ ⟶ ⦋N + 1⦌), Misses α a → Misses α b →
    ws a (factor_δ α a) = ws b (factor_δ α b)

open Classical in
/-- **The glued labelling.** -/
noncomputable def glue {N : ℕ} (ws : Fin (N + 2) → (⦋k⦌ ⟶ ⦋N⦌) → Q) (free : (⦋k⦌ ⟶ ⦋N + 1⦌) → Q)
    (α : ⦋k⦌ ⟶ ⦋N + 1⦌) : Q :=
  if h : ∃ a, Misses α a then ws h.choose (factor_δ α h.choose) else free α

lemma factor_δ_comp_δ {N : ℕ} (β : ⦋k⦌ ⟶ ⦋N⦌) (a : Fin (N + 2)) : factor_δ (β ≫ δ a) a = β :=
  (cancel_mono (δ a)).1 (factor_δ_spec _ a (misses_comp_δ β a))

/-- **The glued labelling restricts to the given ones.** -/
theorem glue_comp_δ {N : ℕ} {ws : Fin (N + 2) → (⦋k⦌ ⟶ ⦋N⦌) → Q} (hws : PairwiseConsistent ws)
    (free : (⦋k⦌ ⟶ ⦋N + 1⦌) → Q) (a : Fin (N + 2)) (β : ⦋k⦌ ⟶ ⦋N⦌) :
    glue ws free (β ≫ δ a) = ws a β := by
  have h : ∃ b, Misses (β ≫ δ a) b := ⟨a, misses_comp_δ β a⟩
  rw [glue, dite_eq_left h, hws _ a _ h.choose_spec (misses_comp_δ β a), factor_δ_comp_δ]

/-- The labels of a surjective map. -/
theorem glue_of_not_misses {N : ℕ} (ws : Fin (N + 2) → (⦋k⦌ ⟶ ⦋N⦌) → Q)
    (free : (⦋k⦌ ⟶ ⦋N + 1⦌) → Q) {α : ⦋k⦌ ⟶ ⦋N + 1⦌} (h : ¬ ∃ a, Misses α a) :
    glue ws free α = free α := by
  rw [glue, dite_eq_right h]

/-- **Compatible face labellings are pairwise consistent.** -/
theorem pairwiseConsistent_of_compat {m : ℕ} (ws : Fin (m + 3) → (⦋k⦌ ⟶ ⦋m + 1⦌) → Q)
    (hws : ∀ (i j : Fin (m + 2)), i ≤ j → ∀ γ : ⦋k⦌ ⟶ ⦋m⦌,
      ws j.succ (γ ≫ δ i) = ws i.castSucc (γ ≫ δ j)) :
    PairwiseConsistent ws := by
  have key : ∀ (a b : Fin (m + 3)) (α : ⦋k⦌ ⟶ ⦋m + 2⦌), a < b → Misses α a → Misses α b →
      ws a (factor_δ α a) = ws b (factor_δ α b) := by
    intro a b α hab ha hb
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact absurd hab (Fin.not_lt_zero a)
    have ha_last : a ≠ Fin.last (m + 2) := by
      rintro rfl
      exact absurd hab (not_lt.2 (Fin.le_last b))
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hb0
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha_last
    have hij : i ≤ j := by
      rw [← Fin.castSucc_lt_succ_iff]
      exact hab
    have hfb := factor_δ_spec α j.succ hb
    -- `factor_δ α j.succ` misses `i`.
    have hmi : Misses (factor_δ α j.succ) i := by
      intro t ht
      apply ha t
      rw [← hfb]
      change (δ j.succ).toOrderHom ((factor_δ α j.succ).toOrderHom t) = i.castSucc
      rw [ht]
      simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe]
      exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hij)
    set γ := factor_δ (factor_δ α j.succ) i with hγ
    have h1 : γ ≫ δ i = factor_δ α j.succ := factor_δ_spec _ i hmi
    have h2 : (γ ≫ δ j) ≫ δ i.castSucc = α := by
      rw [Category.assoc, ← δ_comp_δ hij, ← Category.assoc, h1, hfb]
    have h3 : factor_δ α i.castSucc = γ ≫ δ j :=
      (cancel_mono (δ i.castSucc)).1 ((factor_δ_spec α _ ha).trans h2.symm)
    rw [h3, ← h1]
    exact (hws i j hij γ).symm
  intro a b α ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b α h ha hb
  · rfl
  · exact (key b a α h hb ha).symm

end SheafCech

end StableAdams.EtaleHomotopyType
