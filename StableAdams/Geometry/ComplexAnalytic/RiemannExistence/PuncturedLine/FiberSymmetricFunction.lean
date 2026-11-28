module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Fibre symmetric functions on finite coverings of planar domains

Let `U ⊆ ℂ` be open and `p : E → U` a covering map with finite fibres.

* `IsHoloCov p b`: `b : E → ℂ` is holomorphic along every continuous local section of `p`;
* `charP hfin b t = ∏_{x ∈ p⁻¹ t} (X - b x)` (and `1` off `U`);
* **`differentiableOn_charP_coeff`**: for holomorphic `b`, every coefficient of `charP hfin b t` is
  holomorphic in `t` on `U`.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- Coefficients of `∏ (X - a_i(t))` are holomorphic when the `a_i` are. -/
lemma differentiableOn_coeff_prod {ι : Type*} (F : Finset ι) (a : ι → ℂ → ℂ) {V : Set ℂ}
    (ha : ∀ i ∈ F, DifferentiableOn ℂ (a i) V) :
    ∀ k, DifferentiableOn ℂ (fun t => (∏ i ∈ F, (X - C (a i t))).coeff k) V := by
  classical
  induction F using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact differentiableOn_const _
  | insert j F hj ih =>
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j F)
    intro k
    have hrw : ∀ t, ∏ i ∈ insert j F, (X - C (a i t)) = (∏ i ∈ F, (X - C (a i t))) * (X - C (a j t)) :=
      fun t => by rw [Finset.prod_insert hj, mul_comm]
    simp only [hrw]
    cases k with
    | zero =>
      have : ∀ t, ((∏ i ∈ F, (X - C (a i t))) * (X - C (a j t))).coeff 0 =
          (∏ i ∈ F, (X - C (a i t))).coeff 0 * (-(a j t)) := fun t => by
        rw [mul_coeff_zero]; simp
      simp only [this]
      exact (ih' 0).mul haj.neg
    | succ k =>
      simp only [coeff_mul_X_sub_C]
      exact (ih' k).sub ((ih' (k + 1)).mul haj)

variable {U : Set ℂ} {E : Type*} [TopologicalSpace E]

/-- **Holomorphic functions on a covering** of a planar domain: holomorphic along every continuous
local section. -/
def IsHoloCov (p : E → U) (b : E → ℂ) : Prop :=
  ∀ (V : Set ℂ) (s : ℂ → E), IsOpen V → ContinuousOn s V → (∀ t ∈ V, ((p (s t) : U) : ℂ) = t) →
    DifferentiableOn ℂ (b ∘ s) V

open Classical in
/-- The fibre characteristic polynomial `∏_{x ∈ p⁻¹ t} (X - b x)`. -/
def charP {p : E → U} (hfin : ∀ y, (p ⁻¹' {y}).Finite) (b : E → ℂ) (t : ℂ) : ℂ[X] :=
  if ht : t ∈ U then ∏ x ∈ (hfin ⟨t, ht⟩).toFinset, (X - C (b x)) else 1

/-- **The coefficients of the fibre characteristic polynomial are holomorphic.** -/
theorem differentiableOn_charP_coeff (hU : IsOpen U) {p : E → U} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) {b : E → ℂ} (hb : IsHoloCov p b) (k : ℕ) :
    DifferentiableOn ℂ (fun t => (charP hfin b t).coeff k) U := by
  classical
  intro t₀ ht₀
  suffices h : ∃ V : Set ℂ, IsOpen V ∧ t₀ ∈ V ∧ V ⊆ U ∧
      DifferentiableOn ℂ (fun t => (charP hfin b t).coeff k) V by
    obtain ⟨V, hVo, ht₀V, -, hd⟩ := h
    exact ((hd t₀ ht₀V).differentiableAt (hVo.mem_nhds ht₀V)).differentiableWithinAt
  set I := p ⁻¹' {(⟨t₀, ht₀⟩ : U)} with hIdef
  obtain ⟨hdisc, W, ht₀W, hWo, hpWo, H, hH⟩ : IsEvenlyCovered p ⟨t₀, ht₀⟩ I := hp ⟨t₀, ht₀⟩
  have hIfin : Finite I := (hfin _).to_subtype
  have : Fintype I := Fintype.ofFinite I
  let V : Set ℂ := (↑) '' W
  have hVo : IsOpen V := hU.isOpenMap_subtype_val W hWo
  have hVU : V ⊆ U := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hmemW : ∀ t (ht : t ∈ V), (⟨t, hVU ht⟩ : U) ∈ W := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  refine ⟨V, hVo, ⟨⟨t₀, ht₀⟩, ht₀W, rfl⟩, hVU, ?_⟩
  by_cases hI : IsEmpty I
  · -- empty fibres over `W`
    have hempty : ∀ t (ht : t ∈ V), (hfin ⟨t, hVU ht⟩).toFinset = ∅ := by
      intro t ht
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx
      have hxW : x ∈ p ⁻¹' W := by rw [mem_preimage, hx]; exact hmemW t ht
      exact hI.elim (H ⟨x, hxW⟩).2
    refine (differentiableOn_const ((1 : ℂ[X]).coeff k)).congr fun t ht => ?_
    show (charP hfin b t).coeff k = _
    rw [charP, dite_eq_left_of_eq_true (eq_true (hVU ht)), hempty t ht, Finset.prod_empty]
  · rw [not_isEmpty_iff] at hI
    obtain ⟨i₀⟩ := hI
    -- the local sections
    let sec : I → ℂ → E := fun i t =>
      if ht : t ∈ V then (H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)).1 else (i₀ : E)
    have hsecV : ∀ i t (ht : t ∈ V), sec i t = (H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)).1 :=
      fun i t ht => dite_eq_left ht
    have hpsec : ∀ i t (ht : t ∈ V), p (sec i t) = ⟨t, hVU ht⟩ := by
      intro i t ht
      rw [hsecV i t ht]
      exact (hH _).symm.trans
        (congrArg (fun z : W × I => (z.1 : U)) (H.apply_symm_apply (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)))
    have hsecW : ∀ i t (ht : t ∈ V), sec i t ∈ p ⁻¹' W := fun i t ht => by
      rw [mem_preimage, hpsec i t ht]; exact hmemW t ht
    have hHsec : ∀ i t (ht : t ∈ V), H ⟨sec i t, hsecW i t ht⟩ = (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i) := by
      intro i t ht
      have : (⟨sec i t, hsecW i t ht⟩ : p ⁻¹' W) = H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i) :=
        Subtype.ext (hsecV i t ht)
      rw [this, Homeomorph.apply_symm_apply]
    have hcont : ∀ i, ContinuousOn (sec i) V := by
      intro i
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun t : V => (H.symm (⟨⟨t.1, hVU t.2⟩, hmemW t.1 t.2⟩, i)).1 := by
        refine continuous_subtype_val.comp (H.symm.continuous.comp ?_)
        refine Continuous.prodMk ?_ continuous_const
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      refine hc.congr fun t => ?_
      simp only [domRestrict_apply]
      exact (hsecV i t.1 t.2).symm
    have hdiff : ∀ i, DifferentiableOn ℂ (b ∘ sec i) V := fun i =>
      hb V (sec i) hVo (hcont i) fun t ht => by rw [hpsec i t ht]
    have hfib : ∀ t (ht : t ∈ V), ∏ x ∈ (hfin ⟨t, hVU ht⟩).toFinset, (X - C (b x)) =
        ∏ i : I, (X - C (b (sec i t))) := by
      intro t ht
      symm
      refine Finset.prod_bij (fun i _ => sec i t) ?_ ?_ ?_ ?_
      · intro i _
        rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
        exact hpsec i t ht
      · intro i _ j _ hij
        have h1 : (H ⟨sec i t, hsecW i t ht⟩).2 = (H ⟨sec j t, hsecW j t ht⟩).2 :=
          congrArg (fun x : p ⁻¹' W => (H x).2)
            (Subtype.ext hij : (⟨sec i t, hsecW i t ht⟩ : p ⁻¹' W) = ⟨sec j t, hsecW j t ht⟩)
        rw [hHsec i t ht, hHsec j t ht] at h1
        exact h1
      · intro x hx
        rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx
        have hxW : x ∈ p ⁻¹' W := by rw [mem_preimage, hx]; exact hmemW t ht
        refine ⟨(H ⟨x, hxW⟩).2, Finset.mem_univ _, ?_⟩
        have h1 : (H ⟨x, hxW⟩).1 = ⟨⟨t, hVU ht⟩, hmemW t ht⟩ :=
          Subtype.ext ((hH ⟨x, hxW⟩).trans hx)
        have h2 : (⟨⟨t, hVU ht⟩, hmemW t ht⟩, (H ⟨x, hxW⟩).2) = H ⟨x, hxW⟩ := by
          rw [← h1]
        show sec _ t = x
        rw [hsecV _ t ht, h2, Homeomorph.symm_apply_apply]
      · intro i _; rfl
    refine (differentiableOn_coeff_prod Finset.univ (fun i t => b (sec i t))
      (fun i _ => hdiff i) k).congr fun t ht => ?_
    show (charP hfin b t).coeff k = _
    rw [charP, dite_eq_left_of_eq_true (eq_true (hVU ht)), hfib t ht]

/-- **Coefficient bound**: if `‖a_i‖ ≤ M` with `1 ≤ M`, every coefficient of `∏_{i ∈ F} (X - a_i)` has
norm at most `(2 M)^{|F|}`. -/
lemma norm_coeff_prod_le {ι : Type*} (F : Finset ι) (a : ι → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (ha : ∀ i ∈ F, ‖a i‖ ≤ M) : ∀ k, ‖(∏ i ∈ F, (X - C (a i))).coeff k‖ ≤ (2 * M) ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [coeff_one]
    split_ifs <;> simp
  | insert j F hj ih =>
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j F)
    have hM0 : 0 ≤ M := by linarith
    intro k
    rw [Finset.prod_insert hj, mul_comm, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : ∀ k, ‖(∏ i ∈ F, (X - C (a i))).coeff k‖ ≤ (2 * M) ^ F.card := ih'
    have hpos : 0 ≤ (2 * M) ^ F.card := by positivity
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖(∏ i ∈ F, (X - C (a i))).coeff 0‖ * ‖a j‖ ≤ (2 * M) ^ F.card * M :=
            mul_le_mul (hb 0) haj (norm_nonneg _) hpos
        _ ≤ (2 * M) ^ F.card * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) hpos
    | succ k =>
      rw [coeff_mul_X_sub_C]
      calc ‖(∏ i ∈ F, (X - C (a i)) : ℂ[X]).coeff k - (∏ i ∈ F, (X - C (a i)) : ℂ[X]).coeff (k + 1) * a j‖
          ≤ ‖(∏ i ∈ F, (X - C (a i))).coeff k‖ + ‖(∏ i ∈ F, (X - C (a i))).coeff (k + 1)‖ * ‖a j‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        _ ≤ (2 * M) ^ F.card + (2 * M) ^ F.card * M :=
            add_le_add (hb k) (mul_le_mul (hb (k + 1)) haj (norm_nonneg _) hpos)
        _ ≤ (2 * M) ^ F.card * (2 * M) := by nlinarith

/-- **Fibre cardinality is locally constant** for a covering with finite fibres. -/
theorem eventually_card_fibre_eq (hU : IsOpen U) {p : E → U} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) {t₀ : ℂ} (ht₀ : t₀ ∈ U) :
    ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ U, (hfin ⟨t, ht⟩).toFinset.card = (hfin ⟨t₀, ht₀⟩).toFinset.card := by
  classical
  set I := p ⁻¹' {(⟨t₀, ht₀⟩ : U)} with hIdef
  obtain ⟨hdisc, W, ht₀W, hWo, hpWo, H, hH⟩ : IsEvenlyCovered p ⟨t₀, ht₀⟩ I := hp ⟨t₀, ht₀⟩
  let V : Set ℂ := (↑) '' W
  have hVo : IsOpen V := hU.isOpenMap_subtype_val W hWo
  have hVU : V ⊆ U := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hmemW : ∀ t (ht : t ∈ V), (⟨t, hVU ht⟩ : U) ∈ W := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  have hfib : ∀ t (ht : t ∈ V), Nonempty ((p ⁻¹' {(⟨t, hVU ht⟩ : U)}) ≃ I) := by
    intro t ht
    refine ⟨{ toFun := fun x => (H ⟨x.1, by rw [mem_preimage, x.2]; exact hmemW t ht⟩).2
              invFun := fun i => ⟨(H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)).1, ?_⟩
              left_inv := ?_, right_inv := ?_ }⟩
    · rw [mem_preimage, mem_singleton_iff]
      exact (hH _).symm.trans
        (congrArg (fun z : W × I => (z.1 : U)) (H.apply_symm_apply (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)))
    · intro x
      apply Subtype.ext
      simp only
      have h1 : (H ⟨x.1, by rw [mem_preimage, x.2]; exact hmemW t ht⟩).1 = ⟨⟨t, hVU ht⟩, hmemW t ht⟩ :=
        Subtype.ext ((hH _).trans x.2)
      have h2 : (⟨⟨t, hVU ht⟩, hmemW t ht⟩, (H ⟨x.1, by rw [mem_preimage, x.2]; exact hmemW t ht⟩).2) =
          H ⟨x.1, by rw [mem_preimage, x.2]; exact hmemW t ht⟩ := by rw [← h1]
      rw [h2, Homeomorph.symm_apply_apply]
    · intro i
      simp only
      have : (⟨(H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i)).1, _⟩ : p ⁻¹' W) =
          H.symm (⟨⟨t, hVU ht⟩, hmemW t ht⟩, i) := rfl
      rw [this, Homeomorph.apply_symm_apply]
  filter_upwards [hVo.mem_nhds ⟨⟨t₀, ht₀⟩, ht₀W, rfl⟩] with t ht ht'
  obtain ⟨e₁⟩ := hfib t ht
  rw [← Set.ncard_eq_toFinset_card _ (hfin _), ← Set.ncard_eq_toFinset_card _ (hfin _)]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e₁

end Artin

end StableAdams.EtaleHomotopyType
