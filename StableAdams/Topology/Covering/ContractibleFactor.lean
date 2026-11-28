module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coverings of a product with a contractible factor are trivial along that factor

* **`coverTriv cov c hc0 hc1`**: let `p : E → W × F` be a covering map and `c : I × W → W` a contraction of `W` to
  `w₀` (`c (0, w) = w₀`, `c (1, w) = w`). Then `E ≃ₜ W × E₀` over `W`, with `E₀ = {e | (p e).1 = w₀}`: transport
  each point of `E₀` along the lift of `t ↦ (c (t, w), ·)` (homotopy lifting), inverse by the reversed lift.
-/

noncomputable section

open unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E W F : Type*} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace F]
  {p : E → W × F} (cov : IsCoveringMap p) (w₀ : W) (c : C(I × W, W)) (hc0 : ∀ w, c (0, w) = w₀)
  (hc1 : ∀ w, c (1, w) = w)

/-- The fibre of `E` over `{w₀} × F`. -/
abbrev Fib0 (p : E → W × F) (w₀ : W) := {e : E // (p e).1 = w₀}

/-- The forward homotopy `t ↦ (c (t, w), (p e₀).2)`. -/
def fwdH : C(I × (W × Fib0 p w₀), W × F) :=
  ⟨fun x => (c (x.1, x.2.1), (p x.2.2.1).2),
    (c.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp (cov.continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))⟩

include hc0 in
lemma fwdH_zero (a : W × Fib0 p w₀) : fwdH cov w₀ c (0, a) = p (a.2.1) :=
  Prod.ext (by simp [fwdH, hc0, a.2.2]) rfl

/-- The forward lift. -/
def fwdL : C(I × (W × Fib0 p w₀), E) :=
  cov.liftHomotopy (fwdH cov w₀ c) ⟨fun a => a.2.1, continuous_subtype_val.comp continuous_snd⟩
    (fwdH_zero cov w₀ c hc0)

/-- The backward homotopy `t ↦ (c (1 - t, (p e).1), (p e).2)`. -/
def bwdH : C(I × E, W × F) :=
  ⟨fun x => (c (σ x.1, (p x.2).1), (p x.2).2),
    (c.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      (continuous_fst.comp (cov.continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp (cov.continuous.comp continuous_snd))⟩

include hc1 in
lemma bwdH_zero (e : E) : bwdH cov c (0, e) = p (ContinuousMap.id E e) :=
  Prod.ext (by simp [bwdH, hc1]) rfl

/-- The backward lift. -/
def bwdL : C(I × E, E) := cov.liftHomotopy (bwdH cov c) (ContinuousMap.id E) (bwdH_zero cov c hc1)

lemma p_fwdL (t : I) (a : W × Fib0 p w₀) : p (fwdL cov w₀ c hc0 (t, a)) = (c (t, a.1), (p a.2.1).2) :=
  congrFun (cov.liftHomotopy_lifts _ _ _) (t, a)

lemma p_bwdL (t : I) (e : E) : p (bwdL cov c hc1 (t, e)) = (c (σ t, (p e).1), (p e).2) :=
  congrFun (cov.liftHomotopy_lifts _ _ _) (t, e)

lemma fwdL_zero (a : W × Fib0 p w₀) : fwdL cov w₀ c hc0 (0, a) = a.2.1 := cov.liftHomotopy_zero _ _ _ a

lemma bwdL_zero (e : E) : bwdL cov c hc1 (0, e) = e := cov.liftHomotopy_zero _ _ _ e

include hc0 in
lemma fst_bwdL_one (e : E) : (p (bwdL cov c hc1 (1, e))).1 = w₀ := by
  rw [p_bwdL cov c hc1, symm_one, hc0]

/-- **Trivialization of a covering of `W × F` along a contractible `W`.** -/
def coverTriv : W × Fib0 p w₀ ≃ₜ E where
  toFun x := fwdL cov w₀ c hc0 (1, x)
  invFun e := ((p e).1, ⟨bwdL cov c hc1 (1, e), fst_bwdL_one cov w₀ c hc0 hc1 e⟩)
  left_inv := by
    rintro ⟨w, e₀⟩
    have hp1 : p (fwdL cov w₀ c hc0 (1, (w, e₀))) = (w, (p e₀.1).2) := by rw [p_fwdL cov w₀ c hc0, hc1]
    refine Prod.ext (by simp only; rw [hp1]) (Subtype.ext ?_)
    have h := cov.eq_of_comp_eq (g₁ := fun t => bwdL cov c hc1 (t, fwdL cov w₀ c hc0 (1, (w, e₀))))
      (g₂ := fun t => fwdL cov w₀ c hc0 (σ t, (w, e₀)))
      ((bwdL cov c hc1).continuous.comp (continuous_id.prodMk continuous_const))
      ((fwdL cov w₀ c hc0).continuous.comp ((continuous_symm.comp continuous_id).prodMk continuous_const))
      (funext fun t => by simp only [Function.comp_apply]; rw [p_bwdL cov c hc1, hp1, p_fwdL cov w₀ c hc0]) 0
      (by show bwdL cov c hc1 (0, _) = fwdL cov w₀ c hc0 (σ 0, (w, e₀)); rw [bwdL_zero, symm_zero])
    have := congrFun h 1
    beta_reduce at this
    show bwdL cov c hc1 (1, fwdL cov w₀ c hc0 (1, (w, e₀))) = e₀.1
    rw [this, symm_one, fwdL_zero]
  right_inv := by
    intro e
    have hp0 : p (bwdL cov c hc1 (1, e)) = (w₀, (p e).2) := by rw [p_bwdL cov c hc1, symm_one, hc0]
    have hp0' : (p (bwdL cov c hc1 (1, e))).2 = (p e).2 := by rw [hp0]
    have h := cov.eq_of_comp_eq
      (g₁ := fun t => fwdL cov w₀ c hc0 (t, ((p e).1, ⟨bwdL cov c hc1 (1, e), by rw [hp0]⟩)))
      (g₂ := fun t => bwdL cov c hc1 (σ t, e))
      ((fwdL cov w₀ c hc0).continuous.comp (continuous_id.prodMk continuous_const))
      ((bwdL cov c hc1).continuous.comp ((continuous_symm.comp continuous_id).prodMk continuous_const))
      (funext fun t => by simp only [Function.comp_apply]; rw [p_bwdL cov c hc1 (σ t) e, p_fwdL cov w₀ c hc0 t, symm_symm]; exact Prod.ext_iff.2 ⟨rfl, hp0'⟩) 0
      (by show fwdL cov w₀ c hc0 (0, _) = bwdL cov c hc1 (σ 0, e); rw [fwdL_zero, symm_zero])
    have := congrFun h 1
    beta_reduce at this
    show fwdL cov w₀ c hc0 (1, ((p e).1, ⟨bwdL cov c hc1 (1, e), _⟩)) = e
    rw [this, symm_one, bwdL_zero]
  continuous_toFun := (fwdL cov w₀ c hc0).continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_fst.comp cov.continuous).prodMk
    (((bwdL cov c hc1).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)

/-- The trivialization lies over the base `W`. -/
theorem coverTriv_fst (x : W × Fib0 p w₀) : (p (coverTriv cov w₀ c hc0 hc1 x)).1 = x.1 := by
  change (p (fwdL cov w₀ c hc0 (1, x))).1 = x.1
  rw [p_fwdL cov w₀ c hc0, hc1]


/-! ### The elementary fibration over a small ball -/

section elem

universe uX

variable {V : Type*} [NormedAddCommGroup V] (D : Set (V × ℂ))

/-- The part of the complement of `D` lying over `B`. -/
abbrev compOver (B : Set V) : Set (V × ℂ) := {p | p.1 ∈ B ∧ p ∉ D}

variable [NormedSpace ℝ V]

lemma ballContr_mem (v₀ : V) (r : ℝ) (x : I × Metric.ball v₀ r) :
    v₀ + (x.1 : ℝ) • ((x.2 : V) - v₀) ∈ Metric.ball v₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg x.1.2.1]
  have h := x.2.2; rw [Metric.mem_ball, dist_eq_norm] at h
  calc (x.1 : ℝ) * ‖(x.2 : V) - v₀‖ ≤ 1 * ‖(x.2 : V) - v₀‖ :=
        mul_le_mul_of_nonneg_right x.1.2.2 (norm_nonneg _)
    _ < r := by rw [one_mul]; exact h

variable {X : Type uX} [TopologicalSpace X] (π : X → V × ℂ)

end elem

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
