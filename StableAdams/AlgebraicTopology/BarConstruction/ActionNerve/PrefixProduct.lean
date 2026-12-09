module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a right action, in prefix-product coordinates

For a group `H` acting
on the right on `S`, the `r`-simplices `S × H^r` with the operator of `α : [q] ⟶ [r]` given by
`(x, g) ↦ (x · P_{α 0}, (P_{α k}⁻¹ P_{α (k+1)})_k)`, where `P_m = g_1 ⋯ g_m`.
-/

open CategoryTheory Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {H : Type*} [Group H]

/-- Prefix products `P_m = g_0 ⋯ g_{m-1}`. -/
def prefixProd {r : ℕ} (g : Fin r → H) : Fin (r + 1) → H :=
  fun m => Fin.induction (motive := fun _ => H) 1 (fun k p => p * g k) m

@[simp] lemma prefixProd_zero {r : ℕ} (g : Fin r → H) : prefixProd g 0 = 1 := by
  simp [prefixProd]

@[simp] lemma prefixProd_succ {r : ℕ} (g : Fin r → H) (k : Fin r) :
    prefixProd g k.succ = prefixProd g k.castSucc * g k := by
  simp [prefixProd]

/-- A right action of `H` on `S` as a bare function. -/
structure RightActData (S : Type*) (H : Type*) [Group H] where
  /-- The action. -/
  act : S → H → S
  act_one : ∀ x, act x 1 = x
  act_mul : ∀ x g h, act (act x g) h = act x (g * h)

variable {S : Type*} (A : RightActData S H)

/-- The simplicial operator `(x, g) ↦ (x · P_{α 0}, (P_{α k}⁻¹ P_{α (k+1)})_k)`. -/
def nerveOp {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (p : S × (Fin r → H)) : S × (Fin q → H) :=
  (A.act p.1 (prefixProd p.2 (α.toOrderHom 0)),
    fun k => (prefixProd p.2 (α.toOrderHom k.castSucc))⁻¹ * prefixProd p.2 (α.toOrderHom k.succ))

lemma prefixProd_nerveOp {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (p : S × (Fin r → H)) (m : Fin (q + 1)) :
    prefixProd (nerveOp A α p).2 m =
      (prefixProd p.2 (α.toOrderHom 0))⁻¹ * prefixProd p.2 (α.toOrderHom m) := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_succ, ih]
    simp only [nerveOp]
    group

lemma nerveOp_id {r : ℕ} (p : S × (Fin r → H)) : nerveOp A (𝟙 ⦋r⦌) p = p := by
  obtain ⟨x, g⟩ := p
  simp only [nerveOp, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, prefixProd_zero,
    A.act_one, prefixProd_succ, Prod.mk.injEq, true_and]
  funext k
  group

lemma nerveOp_comp {p' q r : ℕ} (β : ⦋p'⦌ ⟶ ⦋q⦌) (α : ⦋q⦌ ⟶ ⦋r⦌) (p : S × (Fin r → H)) :
    nerveOp A (β ≫ α) p = nerveOp A β (nerveOp A α p) := by
  set p₁ := nerveOp A α p
  have h1 : p₁.1 = A.act p.1 (prefixProd p.2 (α.toOrderHom 0)) := rfl
  change _ = (A.act p₁.1 (prefixProd p₁.2 (β.toOrderHom 0)), fun k : Fin p' =>
    (prefixProd p₁.2 (β.toOrderHom k.castSucc))⁻¹ * prefixProd p₁.2 (β.toOrderHom k.succ))
  rw [prefixProd_nerveOp, h1, A.act_mul]
  simp only [nerveOp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  refine Prod.ext ?_ ?_
  · simp only
    congr 1
    group
  · funext k
    simp only
    rw [prefixProd_nerveOp, prefixProd_nerveOp]
    group

section faces

variable (A : RightActData S H)

lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl

lemma val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i).val = if i.val ≤ p.val then i.val else i.val - 1 := by
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; simp
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp

lemma δ_apply {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom k = i.succAbove k := rfl

lemma σ_apply {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (SimplexCategory.σ i).toOrderHom k = i.predAbove k := rfl

variable {r : ℕ} (g : Fin r → H)

lemma prefixProd_step (a b : Fin (r + 1)) (k : Fin r) (ha : a.val = k.val)
    (hb : b.val = k.val + 1) : (prefixProd g a)⁻¹ * prefixProd g b = g k := by
  obtain rfl : a = k.castSucc := Fin.ext ha
  obtain rfl : b = k.succ := Fin.ext hb
  rw [prefixProd_succ]
  group

lemma prefixProd_step2 (a b : Fin (r + 1)) (k k' : Fin r) (ha : a.val = k.val)
    (hk : k'.val = k.val + 1) (hb : b.val = k.val + 2) :
    (prefixProd g a)⁻¹ * prefixProd g b = g k * g k' := by
  obtain rfl : a = k.castSucc := Fin.ext ha
  obtain rfl : b = k'.succ := Fin.ext (by simp [hb, hk])
  rw [prefixProd_succ, show k'.castSucc = k.succ from Fin.ext (by simp [hk]), prefixProd_succ]
  group

lemma prefixProd_same (a b : Fin (r + 1)) (h : b.val = a.val) :
    (prefixProd g a)⁻¹ * prefixProd g b = 1 := by
  rw [show b = a from Fin.ext h, inv_mul_cancel]

/-- `d_0 (x, g) = (x g_0, g_1, …)`. -/
lemma nerveOp_δ_zero {q : ℕ} (p : S × (Fin (q + 1) → H)) :
    nerveOp A (SimplexCategory.δ 0) p = (A.act p.1 (p.2 0), fun k => p.2 k.succ) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun k => ?_)
  · change A.act x (prefixProd g ((0 : Fin (q + 2)).succAbove 0)) = _
    rw [Fin.succAbove_zero, Fin.succ_zero_eq_one]
    congr 1
    simpa using prefixProd_step g 0 1 0 rfl rfl
  · change (prefixProd g ((0 : Fin (q + 2)).succAbove k.castSucc))⁻¹ *
      prefixProd g ((0 : Fin (q + 2)).succAbove k.succ) = _
    exact prefixProd_step g _ _ k.succ (by simp [val_succAbove]) (by simp [val_succAbove])

/-- `d_r (x, g) = (x, g_0, …, g_{r-2})`. -/
lemma nerveOp_δ_last {q : ℕ} (p : S × (Fin (q + 1) → H)) :
    nerveOp A (SimplexCategory.δ (Fin.last (q + 1))) p = (p.1, fun k => p.2 k.castSucc) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun k => ?_)
  · change A.act x (prefixProd g ((Fin.last (q + 1)).succAbove 0)) = _
    rw [show (Fin.last (q + 1)).succAbove 0 = 0 from Fin.ext (by simp [val_succAbove]),
      prefixProd_zero, A.act_one]
  · change (prefixProd g ((Fin.last (q + 1)).succAbove k.castSucc))⁻¹ *
      prefixProd g ((Fin.last (q + 1)).succAbove k.succ) = _
    exact prefixProd_step g _ _ k.castSucc (by simp [val_succAbove]) (by simp [val_succAbove])

/-- `d_{j+1} (x, g) = (x, g_0, …, g_j g_{j+1}, …)` for `0 < j + 1 < r`. -/
lemma nerveOp_δ_mid {q : ℕ} (j : Fin q) (p : S × (Fin (q + 1) → H)) :
    nerveOp A (SimplexCategory.δ j.succ.castSucc) p = (p.1, fun k =>
      if k < j then p.2 k.castSucc else if k = j then p.2 k.castSucc * p.2 k.succ
      else p.2 k.succ) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun k => ?_)
  · change A.act x (prefixProd g ((j.succ.castSucc).succAbove 0)) = _
    rw [show (j.succ.castSucc).succAbove 0 = 0 from Fin.ext (by simp [val_succAbove]),
      prefixProd_zero, A.act_one]
  · change (prefixProd g ((j.succ.castSucc).succAbove k.castSucc))⁻¹ *
      prefixProd g ((j.succ.castSucc).succAbove k.succ) = _
    dsimp only
    have hk : (k : ℕ) < q := k.2
    rcases lt_trichotomy k j with h | h | h
    · have h' : (k : ℕ) < j := h
      rw [ite_eq_left h]
      exact prefixProd_step g _ _ k.castSucc (by simp [val_succAbove]; omega)
        (by simp [val_succAbove]; omega)
    · subst h
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact prefixProd_step2 g _ _ k.castSucc k.succ (by simp [val_succAbove]) (by simp)
        (by simp [val_succAbove])
    · have h' : (j : ℕ) < k := h
      rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_gt h)]
      exact prefixProd_step g _ _ k.succ (by simp [val_succAbove]; omega)
        (by simp [val_succAbove]; omega)

/-- `s_i` inserts the identity at position `i`. -/
lemma nerveOp_σ {q : ℕ} (i : Fin (q + 1)) (p : S × (Fin q → H)) :
    nerveOp A (SimplexCategory.σ i) p = (p.1, Fin.insertNth i 1 p.2) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun k => ?_)
  · change A.act x (prefixProd g (i.predAbove 0)) = _
    rw [show i.predAbove 0 = 0 from Fin.ext (by simp [val_predAbove]), prefixProd_zero, A.act_one]
  · change (prefixProd g (i.predAbove k.castSucc))⁻¹ * prefixProd g (i.predAbove k.succ) = _
    dsimp only
    rcases lt_trichotomy k i with h | h | h
    · have h' : (k : ℕ) < i := h
      rw [Fin.insertNth_apply_below h]
      simp only [eq_rec_constant]
      exact prefixProd_step g _ _ _ (by simp [val_predAbove]; omega)
        (by simp [val_predAbove]; omega)
    · subst h
      rw [Fin.insertNth_apply_same, prefixProd_same g _ _ (by simp [val_predAbove])]
    · have h' : (i : ℕ) < k := h
      rw [Fin.insertNth_apply_above h]
      simp only [eq_rec_constant]
      exact prefixProd_step g _ _ _ (by simp [val_predAbove]; omega)
        (by simp [val_predAbove]; split_ifs <;> omega)

end faces

end StableAdams.AlgebraicPermutativeCategories
