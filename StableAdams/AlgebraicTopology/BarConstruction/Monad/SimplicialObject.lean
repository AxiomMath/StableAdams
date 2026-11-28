module

public import StableAdams.AlgebraicTopology.BarConstruction.Monad.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The bar `B(F, D, X)` as a simplicial object

Joyal duality `jy θ` sends a monotone `θ : [p] → [q]` to the slot assignment of the letters of
`F D^q X` (letter `i` = gap between vertices `i`, `i + 1` of `[q]`) to the slots of `F D^p X`:
`jy θ i = #{k | θ k ≤ i}` (`0` = the `F` slot, `p + 1` = the `X` slot). `jy` is monotone,
`jy (θ₁ ≫ θ₂) = ext2 (jy θ₁) ∘ jy θ₂` and `jy 𝟙 = succ`; with `Act_comp`, `Act_id` this gives the
simplicial object `bar X Mo` with `bar_{q} = F D^q X`.
-/

open CategoryTheory Opposite Simplicial

universe v₁ u₁ v₂ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar

/-! ### Down-sets of `Fin n` -/

lemma downset_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ a b : Fin n, a ≤ b → P b → P a) (k : Fin n) :
    P k ↔ k.val < (Finset.univ.filter P).card := by
  classical
  by_cases hex : ∃ j : ℕ, ∃ hj : j < n, ¬ P ⟨j, hj⟩
  · let m := Nat.find hex
    have hspec : ∃ hm : m < n, ¬ P ⟨m, hm⟩ := Nat.find_spec hex
    have hm : ∀ k : Fin n, P k ↔ k.val < m := fun k => by
      constructor
      · intro hk
        by_contra hlt
        obtain ⟨hm', hnot⟩ := hspec
        exact hnot (hP ⟨m, hm'⟩ k (Fin.mk_le_mk.2 (by omega) |>.trans le_rfl) hk)
      · intro hlt
        by_contra hk
        exact Nat.find_min hex hlt ⟨k.isLt, hk⟩
    have hcard : (Finset.univ.filter P).card = m := by
      rw [Finset.filter_congr (fun k _ => hm k), Fin.card_filter_val_lt]
      exact min_eq_right hspec.1.le
    rw [hcard]; exact hm k
  · push Not at hex
    have : Finset.univ.filter P = Finset.univ := Finset.filter_true_of_mem fun k _ => hex k.val k.isLt
    rw [this, Finset.card_univ, Fintype.card_fin]
    exact iff_of_true (hex k.val k.isLt) k.isLt

/-! ### Joyal duality -/

/-- `#{k | θ k ≤ i}`. -/
def jyv {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q) : ℕ :=
  (Finset.univ.filter fun k : Fin (p + 1) => θ.toOrderHom k ≤ i.castSucc).card

lemma jyv_le {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q) :
    jyv θ i ≤ p + 1 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- **Joyal duality**: the slot of letter `i`. -/
def jy {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) : Fin q → Fin (p + 2) :=
  fun i => ⟨jyv θ i, Nat.lt_succ_of_le (jyv_le θ i)⟩

lemma jy_val {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q) :
    (jy θ i).val = jyv θ i := rfl

lemma jyv_iff {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q)
    (k : Fin (p + 1)) : θ.toOrderHom k ≤ i.castSucc ↔ k.val < jyv θ i :=
  downset_iff (fun k : Fin (p + 1) => θ.toOrderHom k ≤ i.castSucc)
    (fun _ _ hab hb => (θ.toOrderHom.monotone hab).trans hb) k

lemma jy_mono {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) : Monotone (jy θ) :=
  fun a b hab => by
    rw [Fin.le_def, jy_val, jy_val]
    exact Finset.card_le_card fun k => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => h.trans (Fin.castSucc_le_castSucc_iff.2 hab)

lemma jy_id (q : ℕ) : jy (𝟙 (SimplexCategory.mk q)) = fun i => i.castSucc.succ := by
  funext i
  ext
  rw [jy_val, Fin.val_succ, Fin.val_castSucc, jyv]
  rw [Finset.filter_congr (q := fun k : Fin (q + 1) => k.val < i.val + 1) (fun k _ => by
    simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.le_def,
      Fin.val_castSucc]
    omega), Fin.card_filter_val_lt]
  omega

lemma jy_comp {r p q : ℕ} (θ₁ : SimplexCategory.mk r ⟶ SimplexCategory.mk p)
    (θ₂ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q) :
    jy (θ₁ ≫ θ₂) i = ext2 (jy θ₁) (jy θ₂ i) := by
  set s := jyv θ₂ i with hs
  have key : ∀ l : Fin (r + 1),
      (θ₁ ≫ θ₂).toOrderHom l ≤ i.castSucc ↔ (θ₁.toOrderHom l).val < s := fun l => by
    rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, jyv_iff]
  have hsle : s ≤ p + 1 := jyv_le θ₂ i
  apply Fin.ext
  rw [jy_val, jyv, Finset.filter_congr (fun l _ => key l)]
  have hsv : (jy θ₂ i).val = s := rfl
  unfold ext2
  by_cases h0 : s = 0
  · rw [ite_eq_left (hsv.trans h0)]
    simp [h0]
  · rw [ite_eq_right (by rw [hsv]; exact h0)]
    by_cases h1 : s - 1 < p
    · rw [dite_eq_left (by rw [hsv]; exact h1), jy_val, jyv]
      congr 1
      exact Finset.filter_congr fun l _ => by
        rw [Fin.le_def, Fin.val_castSucc]
        change _ ↔ (θ₁.toOrderHom l).val ≤ (jy θ₂ i).val - 1
        rw [hsv]; omega
    · rw [dite_eq_right (by rw [hsv]; exact h1), Fin.val_last]
      have : s = p + 1 := by omega
      rw [Finset.filter_true_of_mem fun l _ => by
          have := (θ₁.toOrderHom l).isLt; simp only [SimplexCategory.len_mk] at this; omega,
        Finset.card_univ, Fintype.card_fin]

/-! ### The simplicial object -/

variable {C : Type u₁} [Category.{v₁} C] {D : Monad C} (X : D.Algebra)
  {A : Type u₂} [Category.{v₂} A] (Mo : RMod D A)

/-- The operator of `θ : [p] → [q]`. -/
def barMap {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    Mo.F.obj (pw D q X.A) ⟶ Mo.F.obj (pw D p X.A) :=
  Act X Mo q p (jy θ)

lemma barMap_id (q : ℕ) : barMap X Mo (𝟙 (SimplexCategory.mk q)) = 𝟙 _ := by
  rw [barMap, jy_id, Act_id]

lemma barMap_comp {r p q : ℕ} (θ₁ : SimplexCategory.mk r ⟶ SimplexCategory.mk p)
    (θ₂ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    barMap X Mo (θ₁ ≫ θ₂) = barMap X Mo θ₂ ≫ barMap X Mo θ₁ := by
  rw [barMap, barMap, barMap, Act_comp X Mo q p r _ _ (jy_mono θ₂) (jy_mono θ₁)]
  exact Act_congr X Mo (funext fun i => jy_comp θ₁ θ₂ i)

/-- **The two-sided bar construction** `B(F, D, X)`, `B_q = F D^q X`. -/
def bar : SimplicialObject A where
  obj n := Mo.F.obj (pw D n.unop.len X.A)
  map {n n'} θ := barMap X Mo (p := n'.unop.len) (q := n.unop.len) θ.unop
  map_id n := barMap_id X Mo n.unop.len
  map_comp θ θ' := barMap_comp X Mo (p := _) (q := _) θ'.unop θ.unop

lemma bar_obj (q : ℕ) : (bar X Mo).obj (op (SimplexCategory.mk q)) = Mo.F.obj (pw D q X.A) := rfl

lemma bar_map {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (bar X Mo).map θ.op = Act X Mo q p (jy θ) := rfl

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar
