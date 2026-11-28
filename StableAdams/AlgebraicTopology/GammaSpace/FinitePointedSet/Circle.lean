module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The simplicial circle and simplicial spheres in finite pointed sets

The simplicial circle `S¹ = Δ[1]/∂Δ[1]` has `k`-simplices the pointed set `𝐤 = {0, …, k}`:
a nonconstant monotone map `[k] → [1]` is determined by its number `j ∈ {1, …, k}` of zeros,
and the two constant maps form the basepoint `0`. A simplicial operator `θ : [l] → [k]` acts by
`j ↦ #{t | θ t < j}`, collapsing to the basepoint when the result is `l + 1`.

We record `S¹` as a simplicial object in `FinPt`, and the simplicial spheres
`Sⁿ = S¹ ∧ ⋯ ∧ S¹` (with `S⁰ = 𝟏`) degreewise via the smash product of `FinPt`.
These are the indexing objects of Segal's spectrification functor.
-/

open CategoryTheory Opposite Finset

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Circle

/-- The number of elements of a finite type `Fin (l+1)` sent below `j` by `θ`. -/
def cnt {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) (j : Fin (k + 1)) : ℕ :=
  #(univ.filter fun t => θ t < j)

lemma cnt_le {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) (j : Fin (k + 1)) :
    cnt θ j ≤ l + 1 := by
  unfold cnt
  calc _ ≤ #(univ : Finset (Fin (l + 1))) := card_le_card (filter_subset _ _)
    _ = l + 1 := by simp

/-- For a monotone `θ`, the elements sent below `j` are exactly those below `cnt θ j`. -/
lemma lt_iff_lt_cnt {l k : ℕ} {θ : Fin (l + 1) → Fin (k + 1)} (hθ : Monotone θ)
    (j : Fin (k + 1)) (t : Fin (l + 1)) : θ t < j ↔ t.val < cnt θ j := by
  constructor
  · intro h
    have : Iic t ⊆ univ.filter fun s => θ s < j := by
      intro s hs
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (hθ (mem_Iic.1 hs)) h
    have := card_le_card this
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra h'
    push Not at h'
    have : (univ.filter fun s => θ s < j) ⊆ Iio t := by
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      rw [mem_Iio]
      by_contra hst
      push Not at hst
      exact absurd (lt_of_lt_of_le hs (le_trans h' (hθ hst))) (lt_irrefl _)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.2 this)

/-- The action of a simplicial operator on the simplices of the circle. -/
def act {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) (j : Fin (k + 1)) : Fin (l + 1) :=
  if h : cnt θ j < l + 1 then ⟨cnt θ j, h⟩ else 0

lemma act_zero {l k : ℕ} (θ : Fin (l + 1) → Fin (k + 1)) : act θ 0 = 0 := by
  have : cnt θ 0 = 0 := by
    unfold cnt
    simp
  unfold act
  split_ifs <;> simp [this]

lemma act_id {k : ℕ} (j : Fin (k + 1)) : act id j = j := by
  have : cnt id j = j.val := by
    unfold cnt
    rw [show (univ.filter fun t : Fin (k + 1) => id t < j) = Iio j by ext; simp]
    exact Fin.card_Iio j
  unfold act
  rw [dite_eq_left (by rw [this]; exact j.isLt)]
  exact Fin.ext this

lemma act_comp {m l k : ℕ} {θ : Fin (l + 1) → Fin (k + 1)} {ψ : Fin (m + 1) → Fin (l + 1)}
    (hθ : Monotone θ) (j : Fin (k + 1)) :
    act ψ (act θ j) = act (θ ∘ ψ) j := by
  by_cases h : cnt θ j < l + 1
  · have hj : act θ j = ⟨cnt θ j, h⟩ := dite_eq_left h
    rw [hj]
    have hc : cnt ψ ⟨cnt θ j, h⟩ = cnt (θ ∘ ψ) j := by
      unfold cnt
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      rw [lt_iff_lt_cnt hθ j (ψ s), Fin.lt_def]
      rfl
    unfold act
    simp only [hc]
  · have hj : act θ j = 0 := dite_eq_right h
    rw [hj, act_zero]
    have hall : ∀ t, θ t < j := fun t => by
      rw [lt_iff_lt_cnt hθ]
      have := cnt_le θ j
      omega
    have : cnt (θ ∘ ψ) j = m + 1 := by
      unfold cnt
      rw [filter_true_of_mem (fun s _ => by exact hall (ψ s))]
      simp
    unfold act
    rw [dite_eq_right (by omega)]

end Circle

/-- The simplicial circle `S¹ = Δ[1]/∂Δ[1]` as a simplicial finite pointed set. -/
def circle : SimplicialObject FinPt where
  obj K := FinPt.of K.unop.len
  map θ := ⟨Circle.act θ.unop.toOrderHom, Circle.act_zero _⟩
  map_id K := FinPt.hom_ext fun j => by
    change Circle.act (𝟙 K.unop : K.unop ⟶ K.unop).toOrderHom j = j
    rw [SimplexCategory.id_toOrderHom]
    exact Circle.act_id j
  map_comp f g := FinPt.hom_ext fun j => by
    change Circle.act (g.unop ≫ f.unop).toOrderHom j =
      Circle.act g.unop.toOrderHom (Circle.act f.unop.toOrderHom j)
    rw [SimplexCategory.comp_toOrderHom, Circle.act_comp f.unop.toOrderHom.monotone]
    rfl

/-- The simplicial spheres `Sⁿ`, with `S⁰ = 𝟏` and `Sⁿ⁺¹ = S¹ ∧ Sⁿ` degreewise. -/
def sphere : ℕ → SimplicialObject FinPt
  | 0 => (Functor.const _).obj (FinPt.of 1)
  | n + 1 => circle.prod' (sphere n) ⋙ FinPt.smash

@[simp] lemma sphere_zero_obj (K : SimplexCategoryᵒᵖ) : (sphere 0).obj K = FinPt.of 1 := rfl

@[simp] lemma sphere_succ_obj (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    (sphere (n + 1)).obj K = FinPt.smashObj (circle.obj K) ((sphere n).obj K) := rfl

@[simp] lemma sphere_succ_map (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    (sphere (n + 1)).map θ = FinPt.smashHom (circle.map θ) ((sphere n).map θ) := rfl

end StableAdams.GammaSpaceHomotopyTheory
