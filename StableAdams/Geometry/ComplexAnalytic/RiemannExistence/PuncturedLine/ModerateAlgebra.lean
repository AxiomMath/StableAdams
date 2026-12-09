module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberSymmetricFunction
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import StableAdams.Analysis.Complex.PolynomialGrowth

@[expose] public section

/-!
# The algebra of moderate holomorphic functions on a covering of `ℂ ∖ S`

* `vwt S N t = (1 + |t|)^N ∏_{s ∈ S} max(1, |t - s|⁻¹)^N`: polynomial growth at `∞`, pole order `≤ N`
  at the points of `S`; `vwt` is submultiplicative in `N`.
* `IsMod S p b`: `‖b e‖ ≤ C · vwt S N (p e)`.
* `modAlg S p`: the `ℂ`-subalgebra of `E → ℂ` of holomorphic (`IsHoloCov`) moderate functions; it
  contains `t = p` and `1/(t - s)` for `s ∈ S`.
* **`exists_charP_coeff_eq_mod`**: for `b ∈ modAlg`, the fibre characteristic polynomial has coefficients
  `a(t)/∏(t - s)^M` (integrality over `ℂ[t, 1/∏(t - s)]`).
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type*} [TopologicalSpace E]

/-- The weight of moderate growth. -/
def vwt (S : Finset ℂ) (N : ℕ) (t : ℂ) : ℝ := (1 + ‖t‖) ^ N * ∏ s ∈ S, max 1 ‖t - s‖⁻¹ ^ N

lemma vwt_nonneg (S : Finset ℂ) (N : ℕ) (t : ℂ) : 0 ≤ vwt S N t := by unfold vwt; positivity

lemma one_le_vwt (S : Finset ℂ) (N : ℕ) (t : ℂ) : 1 ≤ vwt S N t := by
  unfold vwt
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg t])) ?_
  exact Finset.one_le_prod₀ fun s _ => one_le_pow₀ (le_max_left _ _)

lemma vwt_add (S : Finset ℂ) (N M : ℕ) (t : ℂ) : vwt S (N + M) t = vwt S N t * vwt S M t := by
  unfold vwt
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

lemma vwt_mono (S : Finset ℂ) {N M : ℕ} (h : N ≤ M) (t : ℂ) : vwt S N t ≤ vwt S M t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [vwt_add]
  exact le_mul_of_one_le_right (vwt_nonneg _ _ _) (one_le_vwt _ _ _)

/-- **Moderate growth** (polynomial at `∞`, bounded pole order at `S`). -/
def IsMod (S : Finset ℂ) (p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)) (b : E → ℂ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ e, ‖b e‖ ≤ C * vwt S N (p e)

variable {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

lemma IsMod.add {a b : E → ℂ} (ha : IsMod S p a) (hb : IsMod S p b) : IsMod S p (a + b) := by
  obtain ⟨C₁, N₁, h₁⟩ := ha
  obtain ⟨C₂, N₂, h₂⟩ := hb
  refine ⟨|C₁| + |C₂|, max N₁ N₂, fun e => ?_⟩
  have hv1 := vwt_mono S (le_max_left N₁ N₂) (p e)
  have hv2 := vwt_mono S (le_max_right N₁ N₂) (p e)
  have hn := vwt_nonneg S N₁ (p e)
  have hn2 := vwt_nonneg S N₂ (p e)
  calc ‖(a + b) e‖ ≤ ‖a e‖ + ‖b e‖ := norm_add_le _ _
    _ ≤ C₁ * vwt S N₁ (p e) + C₂ * vwt S N₂ (p e) := add_le_add (h₁ e) (h₂ e)
    _ ≤ |C₁| * vwt S (max N₁ N₂) (p e) + |C₂| * vwt S (max N₁ N₂) (p e) :=
        add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self _) hn).trans
            (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)))
          ((mul_le_mul_of_nonneg_right (le_abs_self _) hn2).trans
            (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)))
    _ = _ := by ring

lemma IsMod.mul {a b : E → ℂ} (ha : IsMod S p a) (hb : IsMod S p b) : IsMod S p (a * b) := by
  obtain ⟨C₁, N₁, h₁⟩ := ha
  obtain ⟨C₂, N₂, h₂⟩ := hb
  refine ⟨|C₁| * |C₂|, N₁ + N₂, fun e => ?_⟩
  rw [vwt_add, Pi.mul_apply, norm_mul]
  have h1 : ‖a e‖ ≤ |C₁| * vwt S N₁ (p e) :=
    (h₁ e).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (vwt_nonneg _ _ _))
  have h2 : ‖b e‖ ≤ |C₂| * vwt S N₂ (p e) :=
    (h₂ e).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (vwt_nonneg _ _ _))
  calc ‖a e‖ * ‖b e‖ ≤ (|C₁| * vwt S N₁ (p e)) * (|C₂| * vwt S N₂ (p e)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by have := vwt_nonneg S N₁ (p e); positivity)
    _ = _ := by ring

lemma IsMod.const (c : ℂ) : IsMod S p fun _ => c :=
  ⟨‖c‖, 0, fun e => le_mul_of_one_le_right (norm_nonneg _) (one_le_vwt _ _ _)⟩

lemma IsMod.coord : IsMod S p fun e => (p e : ℂ) := by
  refine ⟨1, 1, fun e => ?_⟩
  rw [one_mul]
  unfold vwt
  simp only [pow_one]
  calc ‖(p e : ℂ)‖ ≤ 1 + ‖(p e : ℂ)‖ := by linarith
    _ ≤ (1 + ‖(p e : ℂ)‖) * ∏ s ∈ S, max 1 ‖(p e : ℂ) - s‖⁻¹ :=
        le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun s _ => le_max_left _ _)

lemma IsMod.inv_sub {s₀ : ℂ} (hs₀ : s₀ ∈ S) : IsMod S p fun e => ((p e : ℂ) - s₀)⁻¹ := by
  classical
  refine ⟨1, 1, fun e => ?_⟩
  rw [one_mul]
  unfold vwt
  simp only [pow_one]
  rw [← Finset.mul_prod_erase S _ hs₀, norm_inv]
  have h1 : ‖(p e : ℂ) - s₀‖⁻¹ ≤ max 1 ‖(p e : ℂ) - s₀‖⁻¹ := le_max_right _ _
  have h2 : 1 ≤ ∏ s ∈ S.erase s₀, max 1 ‖(p e : ℂ) - s‖⁻¹ :=
    Finset.one_le_prod₀ fun s _ => le_max_left _ _
  have h3 : 1 ≤ 1 + ‖(p e : ℂ)‖ := by linarith [norm_nonneg ((p e : ℂ))]
  calc ‖(p e : ℂ) - s₀‖⁻¹ ≤ max 1 ‖(p e : ℂ) - s₀‖⁻¹ := h1
    _ ≤ max 1 ‖(p e : ℂ) - s₀‖⁻¹ * ∏ s ∈ S.erase s₀, max 1 ‖(p e : ℂ) - s‖⁻¹ :=
        le_mul_of_one_le_right (by positivity) h2
    _ ≤ _ := le_mul_of_one_le_left (by positivity) h3

lemma IsHoloCov.add {a b : E → ℂ} (ha : IsHoloCov p a) (hb : IsHoloCov p b) : IsHoloCov p (a + b) :=
  fun V s hV hs hps => (ha V s hV hs hps).add (hb V s hV hs hps)

lemma IsHoloCov.mul {a b : E → ℂ} (ha : IsHoloCov p a) (hb : IsHoloCov p b) : IsHoloCov p (a * b) :=
  fun V s hV hs hps => (ha V s hV hs hps).mul (hb V s hV hs hps)

lemma IsHoloCov.const (c : ℂ) : IsHoloCov p fun _ => c :=
  fun _ _ _ _ _ => differentiableOn_const c

lemma IsHoloCov.coord : IsHoloCov p fun e => (p e : ℂ) := by
  intro V s _ _ hps
  exact differentiableOn_id.congr fun t ht => hps t ht

lemma IsHoloCov.inv_sub (s₀ : ℂ) (hs₀ : s₀ ∈ S) : IsHoloCov p fun e => ((p e : ℂ) - s₀)⁻¹ := by
  intro V s _ _ hps t ht
  have hne : t - s₀ ≠ 0 := by
    have h := (p (s t)).2
    rw [hps t ht] at h
    exact sub_ne_zero.2 fun h' => h (h' ▸ hs₀)
  refine (((differentiableAt_id.sub_const s₀).inv hne).differentiableWithinAt).congr
    (fun t' ht' => ?_) ?_
  · show ((p (s t') : ℂ) - s₀)⁻¹ = (id t' - s₀)⁻¹
    rw [hps t' ht']; rfl
  · show ((p (s t) : ℂ) - s₀)⁻¹ = (id t - s₀)⁻¹
    rw [hps t ht]; rfl

/-- **The algebra of moderate holomorphic functions** on the covering. -/
def modAlg (S : Finset ℂ) (p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)) : Subalgebra ℂ (E → ℂ) where
  carrier := {b | IsHoloCov p b ∧ IsMod S p b}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  algebraMap_mem' c := ⟨IsHoloCov.const c, IsMod.const c⟩

lemma coord_mem_modAlg : (fun e => (p e : ℂ)) ∈ modAlg S p := ⟨IsHoloCov.coord, IsMod.coord⟩

lemma inv_sub_mem_modAlg {s₀ : ℂ} (hs₀ : s₀ ∈ S) : (fun e => ((p e : ℂ) - s₀)⁻¹) ∈ modAlg S p :=
  ⟨IsHoloCov.inv_sub s₀ hs₀, IsMod.inv_sub hs₀⟩

/-- Bound for `vwt` near a point of `S`. -/
lemma vwt_le_near (S : Finset ℂ) (N : ℕ) {s₀ : ℂ} (hs₀ : s₀ ∈ S) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 < ‖t - s₀‖ → ‖t - s₀‖ < δ →
      t ∉ S ∧ vwt S N t ≤ K * ‖t - s₀‖⁻¹ ^ N := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((S.erase s₀).finite_toSet.isClosed.isOpen_compl) s₀
    (by simp)
  set δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, hδ1, (2 + ‖s₀‖) ^ N * (δ⁻¹ ^ N) ^ (S.erase s₀).card, by positivity,
    fun t ht0 htδ => ⟨fun htS => ?_, ?_⟩⟩
  · have hts : t ≠ s₀ := fun h => by rw [h, sub_self, norm_zero] at ht0; exact lt_irrefl _ ht0
    refine hball ?_ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hts, htS⟩))
    rw [Metric.mem_ball, dist_eq_norm]
    have : δ ≤ ε / 2 := min_le_right _ _
    linarith
  unfold vwt
  rw [← Finset.mul_prod_erase S _ hs₀]
  have h1 : (1 + ‖t‖) ^ N ≤ (2 + ‖s₀‖) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have := norm_le_norm_add_norm_sub' t s₀
    have : ‖t - s₀‖ ≤ 1 := htδ.le.trans hδ1
    linarith [norm_sub_rev t s₀]
  have h0 : max 1 ‖t - s₀‖⁻¹ = ‖t - s₀‖⁻¹ :=
    max_eq_right ((one_le_inv₀ ht0).2 (htδ.le.trans hδ1))
  have h2 : ∏ s ∈ S.erase s₀, max 1 ‖t - s‖⁻¹ ^ N ≤ (δ⁻¹ ^ N) ^ (S.erase s₀).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun s _ => by positivity) fun s hs => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have hsε : ε ≤ ‖s - s₀‖ := by
      by_contra hlt
      push Not at hlt
      exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt) (Finset.mem_coe.2 hs)
    have hts : δ ≤ ‖t - s‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub s t s₀
      have h3 : ‖s - t‖ = ‖t - s‖ := norm_sub_rev s t
      have h4 : δ ≤ ε / 2 := min_le_right _ _
      linarith
    exact max_le ((one_le_inv₀ hδ).2 hδ1) (inv_anti₀ hδ hts)
  rw [h0]
  calc (1 + ‖t‖) ^ N * (‖t - s₀‖⁻¹ ^ N * ∏ s ∈ S.erase s₀, max 1 ‖t - s‖⁻¹ ^ N)
      ≤ (2 + ‖s₀‖) ^ N * (‖t - s₀‖⁻¹ ^ N * (δ⁻¹ ^ N) ^ (S.erase s₀).card) := by
        gcongr
    _ = (2 + ‖s₀‖) ^ N * (δ⁻¹ ^ N) ^ (S.erase s₀).card * ‖t - s₀‖⁻¹ ^ N := by ring

/-- Bound for `vwt` near infinity. -/
lemma vwt_le_far (S : Finset ℂ) (N : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t, R ≤ ‖t‖ → t ∉ S ∧ vwt S N t ≤ K * ‖t‖ ^ N := by
  have hS : ∀ s ∈ S, ‖s‖ ≤ ∑ s ∈ S, ‖s‖ := fun s hs =>
    Finset.single_le_sum (f := fun s => ‖s‖) (fun s _ => norm_nonneg s) hs
  have hsum := Finset.sum_nonneg (fun s (_ : s ∈ S) => norm_nonneg s)
  refine ⟨1 + 2 * ∑ s ∈ S, ‖s‖, by linarith, 2 ^ N, by positivity, fun t ht => ⟨fun htS => ?_, ?_⟩⟩
  · have := hS t htS
    linarith
  unfold vwt
  have ht1 : 1 ≤ ‖t‖ := le_trans (by linarith) ht
  have h1 : (1 + ‖t‖) ^ N ≤ 2 ^ N * ‖t‖ ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) N
  have h2 : ∏ s ∈ S, max 1 ‖t - s‖⁻¹ ^ N = 1 := by
    refine Finset.prod_eq_one fun s hs => ?_
    have hts : 1 ≤ ‖t - s‖ := by
      have := norm_sub_norm_le t s
      have := hS s hs
      linarith
    rw [max_eq_left (inv_le_one_of_one_le₀ hts), one_pow]
  rw [h2, mul_one]
  exact h1

/-- **Integrality of moderate holomorphic functions** over `ℂ[t, 1/∏(t - s)]`. -/
theorem exists_charP_coeff_eq_mod {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) {b : E → ℂ} (hb : IsHoloCov p b) (hm : IsMod S p b) :
    ∃ M : ℕ, ∀ k, ∃ a : ℂ[X], ∀ t ∉ S, (charP hfin b t).coeff k = a.eval t / ∏ s ∈ S, (t - s) ^ M := by
  classical
  obtain ⟨d, hd⟩ := card_fibre_const hp hfin
  obtain ⟨C, N, hC⟩ := hm
  refine ⟨N * d, fun k => ?_⟩
  -- the basic bound on coefficients
  have hcoef : ∀ t (ht : t ∉ S), ‖(charP hfin b t).coeff k‖ ≤ (2 * max 1 (|C| * vwt S N t)) ^ d := by
    intro t ht
    have hmem : t ∈ ((↑S : Set ℂ)ᶜ : Set ℂ) := ht
    rw [charP, dite_eq_left hmem, ← hd ⟨t, hmem⟩]
    refine norm_coeff_prod_le _ _ (le_max_left _ _) (fun x hx => ?_) k
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx
    refine (hC x).trans ?_
    rw [hx]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (vwt_nonneg _ _ _)).trans (le_max_right _ _)
  obtain ⟨R, hR1, K₂, hK₂0, hK₂⟩ := vwt_le_far S N
  refine eq_div_of_poles S (differentiableOn_charP_coeff (isOpen_compl_finset S) hp hfin hb k)
    (fun s₀ hs₀ => ?_) (C := (2 * (1 + |C| * K₂)) ^ d) (R := R) (fun t ht => ?_)
  · obtain ⟨δ, hδ, hδ1, K, hK0, hK⟩ := vwt_le_near S N hs₀
    refine ⟨δ, hδ, (2 * (1 + |C| * K)) ^ d, fun t ht0 htδ => ?_⟩
    obtain ⟨htS, hw⟩ := hK t ht0 htδ
    set u := ‖t - s₀‖⁻¹ ^ N
    have hu1 : 1 ≤ u := one_le_pow₀ (one_le_inv₀ ht0 |>.2 (htδ.le.trans hδ1))
    have hCK : 0 ≤ |C| * K := mul_nonneg (abs_nonneg _) hK0
    have hmax : max 1 (|C| * vwt S N t) ≤ (1 + |C| * K) * u := by
      refine max_le ?_ ?_
      · nlinarith
      · calc |C| * vwt S N t ≤ |C| * (K * u) := mul_le_mul_of_nonneg_left hw (abs_nonneg C)
          _ ≤ (1 + |C| * K) * u := by nlinarith
    have hprod : ‖t - s₀‖ ^ (N * d) * u ^ d = 1 := by
      rw [pow_mul, ← mul_pow]
      simp only [u]
      rw [← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_pow]
    calc ‖(t - s₀) ^ (N * d) * (charP hfin b t).coeff k‖
        = ‖t - s₀‖ ^ (N * d) * ‖(charP hfin b t).coeff k‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖t - s₀‖ ^ (N * d) * (2 * max 1 (|C| * vwt S N t)) ^ d :=
          mul_le_mul_of_nonneg_left (hcoef t htS) (by positivity)
      _ ≤ ‖t - s₀‖ ^ (N * d) * (2 * ((1 + |C| * K) * u)) ^ d := by
          gcongr
      _ = (2 * (1 + |C| * K)) ^ d * (‖t - s₀‖ ^ (N * d) * u ^ d) := by
          rw [show 2 * ((1 + |C| * K) * u) = (2 * (1 + |C| * K)) * u by ring, mul_pow]; ring
      _ = (2 * (1 + |C| * K)) ^ d := by rw [hprod, mul_one]
  · obtain ⟨htS, hw⟩ := hK₂ t ht
    have ht1 : 1 ≤ ‖t‖ ^ N := one_le_pow₀ (hR1.trans ht)
    have hCK : 0 ≤ |C| * K₂ := mul_nonneg (abs_nonneg _) hK₂0
    have hmax : max 1 (|C| * vwt S N t) ≤ (1 + |C| * K₂) * ‖t‖ ^ N := by
      refine max_le ?_ ?_
      · nlinarith
      · calc |C| * vwt S N t ≤ |C| * (K₂ * ‖t‖ ^ N) := mul_le_mul_of_nonneg_left hw (abs_nonneg C)
          _ ≤ (1 + |C| * K₂) * ‖t‖ ^ N := by nlinarith
    calc ‖(charP hfin b t).coeff k‖ ≤ (2 * max 1 (|C| * vwt S N t)) ^ d := hcoef t htS
      _ ≤ (2 * ((1 + |C| * K₂) * ‖t‖ ^ N)) ^ d := by gcongr
      _ = (2 * (1 + |C| * K₂)) ^ d * ‖t‖ ^ (N * d) := by
          rw [show 2 * ((1 + |C| * K₂) * ‖t‖ ^ N) = (2 * (1 + |C| * K₂)) * ‖t‖ ^ N by ring, mul_pow,
            pow_mul]

end Artin

end StableAdams.EtaleHomotopyType
