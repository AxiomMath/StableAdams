module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The effective tree denominator along a leaf-to-root path

For a leaf `l` of a rooted positive-block tree, let the path `l = v_0 → v_1 → ⋯ → v_m = root` have descendant
leaf-height minima `R_i` (antitone, `R_0 = r_l`, `R_m = R_root`, all positive) and local denominators
`d_i ∈ [R_{i+1}, R_i]` on its edges. The **effective denominator** is

`effDen R d = R_0 · ∏_i d_i / R_i`.

* **`effDen_le`**, **`le_effDen`**: the telescoping bounds `R_root ≤ e_l ≤ r_l`; hence `e_l > 0`
  (`effDen_pos`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- **The effective denominator along a path.** -/
def effDen {m : ℕ} (R : Fin (m + 1) → ℝ) (d : Fin m → ℝ) : ℝ := R 0 * ∏ i : Fin m, d i / R i.castSucc

/-- Admissible path data: positive minima and local denominators `R_{i+1} ≤ d_i ≤ R_i`. -/
def PathAdm {m : ℕ} (R : Fin (m + 1) → ℝ) (d : Fin m → ℝ) : Prop :=
  (∀ i, 0 < R i) ∧ ∀ i : Fin m, R i.succ ≤ d i ∧ d i ≤ R i.castSucc

lemma factor_nonneg {m : ℕ} {R : Fin (m + 1) → ℝ} {d : Fin m → ℝ} (h : PathAdm R d) (i : Fin m) :
    0 ≤ d i / R i.castSucc :=
  div_nonneg (le_trans (h.1 _).le (h.2 i).1) (h.1 _).le

lemma factor_le_one {m : ℕ} {R : Fin (m + 1) → ℝ} {d : Fin m → ℝ} (h : PathAdm R d) (i : Fin m) :
    d i / R i.castSucc ≤ 1 :=
  (div_le_one (h.1 _)).2 (h.2 i).2

/-- **Upper bound** `e_l ≤ r_l`. -/
theorem effDen_le {m : ℕ} {R : Fin (m + 1) → ℝ} {d : Fin m → ℝ} (h : PathAdm R d) : effDen R d ≤ R 0 := by
  unfold effDen
  have hp : ∏ i : Fin m, d i / R i.castSucc ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => factor_nonneg h i) (fun i _ => factor_le_one h i)
  nlinarith [(h.1 0)]

/-- **Lower bound** `R_root ≤ e_l` (telescoping). -/
theorem le_effDen : ∀ {m : ℕ} {R : Fin (m + 1) → ℝ} {d : Fin m → ℝ}, PathAdm R d → R (Fin.last m) ≤ effDen R d
  | 0, R, d, _ => by simp [effDen]
  | m + 1, R, d, h => by
    have h' : PathAdm (R ∘ Fin.castSucc) (d ∘ Fin.castSucc) :=
      ⟨fun i => h.1 _, fun i => ⟨(h.2 i.castSucc).1, (h.2 i.castSucc).2⟩⟩
    have ih := le_effDen h'
    have hR := h.1 (Fin.castSucc (Fin.last m))
    have hd := h.2 (Fin.last m)
    unfold effDen at ih ⊢
    rw [Fin.prod_univ_castSucc]
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    have hlast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
    have e1 : R 0 * ((∏ i : Fin m, d i.castSucc / R i.castSucc.castSucc) * (d (Fin.last m) / R (Fin.last m).castSucc)) =
        (R 0 * ∏ i : Fin m, d i.castSucc / R i.castSucc.castSucc) * (d (Fin.last m) / R (Fin.last m).castSucc) := by ring
    rw [e1]
    have hfac : 0 ≤ d (Fin.last m) / R (Fin.last m).castSucc := factor_nonneg h _
    calc R (Fin.last (m + 1)) ≤ d (Fin.last m) := by simpa using hd.1
      _ = R (Fin.last m).castSucc * (d (Fin.last m) / R (Fin.last m).castSucc) := by
          field_simp
      _ ≤ (R 0 * ∏ i : Fin m, d i.castSucc / R i.castSucc.castSucc) * (d (Fin.last m) / R (Fin.last m).castSucc) :=
          mul_le_mul_of_nonneg_right (by simpa using ih) hfac

theorem effDen_pos {m : ℕ} {R : Fin (m + 1) → ℝ} {d : Fin m → ℝ} (h : PathAdm R d) : 0 < effDen R d :=
  lt_of_lt_of_le (h.1 _) (le_effDen h)

end StableAdams.ArithmeticFractureSquare.Coherent
