module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Moderate functions bounded near the punctures are integral over `ℂ[t]`

* **`exists_poly_of_bdd`**: a rational function `a(t) / ∏_{s ∈ S} (t - s)^M` that is bounded near every
  `s ∈ S` agrees on `ℂ ∖ S` with a polynomial. If `(t - s)^M ∤ a`, write `a = (t - s)^j u` with
  `u(s) ≠ 0` and `j < M`. Then `u / R = (t - s)^{M - j} · (a / Q) → 0` at `s`, where
  `R = ∏_{s' ≠ s} (t - s')^M`; this contradicts continuity.
* **`exists_charP_coeff_poly`**: for a moderate holomorphic `b` on a finite covering `p : E → ℂ ∖ S`
  that is bounded over a neighbourhood of every `s ∈ S`, the coefficients of the fibre characteristic
  polynomial are polynomials in `t`.
* **`isIntegralElem_of_bdd`**: such a `b` is integral over `ℂ[t]` in `modAlg S p`, through
  `polyB : ℂ[t] → modAlg S p`.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- A rational function with poles in `S` that is bounded near `S` is a polynomial. -/
theorem exists_poly_of_bdd {S : Finset ℂ} (a : ℂ[X]) (M : ℕ)
    (hb : ∀ s ∈ S, ∃ δ > 0, ∃ B : ℝ, ∀ t, t ∉ S → ‖t - s‖ < δ →
      ‖a.eval t / ∏ s ∈ S, (t - s) ^ M‖ ≤ B) :
    ∃ P : ℂ[X], ∀ t ∉ S, a.eval t / ∏ s ∈ S, (t - s) ^ M = P.eval t := by
  classical
  have hdvd : ∀ s ∈ S, (X - C s) ^ M ∣ a := by
    intro s hs
    by_cases ha : a = 0
    · rw [ha]; exact dvd_zero _
    by_contra hnd
    obtain ⟨u, hau, hu⟩ := a.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ha s
    set j := a.rootMultiplicity s
    have hjM : j < M := by
      by_contra hle
      replace hle := not_lt.1 hle
      exact hnd (hau ▸ (pow_dvd_pow _ hle).mul_right u)
    have hus : u.eval s ≠ 0 := fun h => hu (dvd_iff_isRoot.2 h)
    let R : ℂ → ℂ := fun t => ∏ s' ∈ S.erase s, (t - s') ^ M
    have hRs : R s ≠ 0 := by
      simp only [R]
      rw [Finset.prod_ne_zero_iff]
      intro s' hs'
      exact pow_ne_zero _ (sub_ne_zero.2 fun h => (Finset.mem_erase.1 hs').1 h.symm)
    have hRc : Continuous R := by simp only [R]; fun_prop
    have hcont : Tendsto (fun t => u.eval t / R t) (𝓝[≠] s) (𝓝 (u.eval s / R s)) :=
      ((u.continuous.continuousAt.div hRc.continuousAt hRs).tendsto).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, B, hB⟩ := hb s hs
    have hev : ∀ᶠ t in 𝓝[≠] s, t ∉ S ∧ ‖t - s‖ < δ := by
      have h1 : ∀ᶠ t in 𝓝[≠] s, t ∉ ((S.erase s : Finset ℂ) : Set ℂ) :=
        nhdsWithin_le_nhds ((S.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
      have h2 : ∀ᶠ t in 𝓝[≠] s, t ≠ s := self_mem_nhdsWithin
      have h3 : ∀ᶠ t in 𝓝[≠] s, ‖t - s‖ < δ := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
        rwa [Metric.mem_ball, dist_eq_norm] at ht
      filter_upwards [h1, h2, h3] with t h1 h2 h3
      exact ⟨fun htS => h1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h2, htS⟩)), h3⟩
    have hid : ∀ t, t ∉ S → u.eval t / R t =
        (t - s) ^ (M - j) * (a.eval t / ∏ s ∈ S, (t - s) ^ M) := by
      intro t ht
      have hts : t - s ≠ 0 := sub_ne_zero.2 fun h => ht (h ▸ hs)
      have hRt : R t ≠ 0 := by
        simp only [R]
        rw [Finset.prod_ne_zero_iff]
        intro s' hs'
        exact pow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ (Finset.mem_erase.1 hs').2))
      have hQ : ∏ s ∈ S, (t - s) ^ M = (t - s) ^ M * R t :=
        (Finset.mul_prod_erase S (fun s' => (t - s') ^ M) hs).symm
      have ha' : a.eval t = (t - s) ^ j * u.eval t := by
        conv_lhs => rw [hau]
        simp [eval_mul, eval_pow]
      rw [hQ, ha']
      have hpow : (t - s) ^ (M - j) * (t - s) ^ j = (t - s) ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hjM.le]
      field_simp
      rw [← hpow]
      ring
    have hzero : Tendsto (fun t => u.eval t / R t) (𝓝[≠] s) (𝓝 0) := by
      have hlim : Tendsto (fun t : ℂ => ‖t - s‖ ^ (M - j) * B) (𝓝[≠] s) (𝓝 0) := by
        have hc : Continuous (fun t : ℂ => ‖t - s‖ ^ (M - j) * B) := by fun_prop
        have := (hc.tendsto s).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hjM)] using this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hev] with t ⟨htS, htδ⟩
      rw [hid t htS, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hB t htS htδ) (by positivity)
    exact div_ne_zero hus hRs (tendsto_nhds_unique hcont hzero)
  have hcop : (S : Set ℂ).Pairwise (Function.onFun IsCoprime fun s => (X - C s) ^ M) := by
    intro s _ s' _ hne
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit).pow
  obtain ⟨P, hP⟩ := Finset.prod_dvd_of_coprime hcop hdvd
  refine ⟨P, fun t ht => ?_⟩
  have hne : ∏ s ∈ S, (t - s) ^ M ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s hs
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hs))
  have hev : a.eval t = (∏ s ∈ S, (t - s) ^ M) * P.eval t := by
    rw [hP]
    simp [eval_mul, eval_prod, eval_pow]
  rw [hev, mul_div_cancel_left₀ _ hne]

section charP

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

variable (S p) in
/-- `b` is bounded over a neighbourhood of every puncture `s ∈ S`. -/
def BddNearS (b : E → ℂ) : Prop :=
  ∀ s ∈ S, ∃ δ > 0, ∃ B : ℝ, ∀ e, ‖(p e : ℂ) - s‖ < δ → ‖b e‖ ≤ B

/-- **Polynomial fibre characteristic polynomials.** -/
theorem exists_charP_coeff_poly (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    {b : E → ℂ} (hb : IsHoloCov p b) (hm : IsMod S p b) (hbS : BddNearS S p b) (k : ℕ) :
    ∃ P : ℂ[X], ∀ t ∉ S, (charP hfin b t).coeff k = P.eval t := by
  classical
  obtain ⟨d, hd⟩ := card_fibre_const hp hfin
  obtain ⟨M, hM⟩ := exists_charP_coeff_eq_mod hp hfin hb hm
  obtain ⟨a, ha⟩ := hM k
  obtain ⟨P, hP⟩ := exists_poly_of_bdd a M fun s hs => by
    obtain ⟨δ, hδ, B, hB⟩ := hbS s hs
    refine ⟨δ, hδ, (2 * max 1 B) ^ d, fun t ht htδ => ?_⟩
    rw [← ha t ht]
    have hmem : t ∈ ((↑S : Set ℂ)ᶜ : Set ℂ) := ht
    rw [charP, dite_eq_left_of_eq_true (eq_true hmem), ← hd ⟨t, hmem⟩]
    refine norm_coeff_prod_le _ _ (le_max_left _ _) (fun x hx => ?_) k
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx
    refine (hB x ?_).trans (le_max_right _ _)
    rw [hx]; exact htδ
  exact ⟨P, fun t ht => (ha t ht).trans (hP t ht)⟩

/-- The fibre identity: `b` satisfies its polynomial characteristic equation pointwise. -/
theorem charP_poly_identity (hfin : ∀ y, (p ⁻¹' {y}).Finite) {d : ℕ}
    (hd : ∀ y, (hfin y).toFinset.card = d) (b : E → ℂ) (P : ℕ → ℂ[X])
    (hP : ∀ k, ∀ t ∉ S, (charP hfin b t).coeff k = (P k).eval t) (e : E) :
    b e ^ d + ∑ i : Fin d, (P i).eval (p e : ℂ) * b e ^ (i : ℕ) = 0 := by
  classical
  set t := (p e : ℂ)
  have ht : t ∉ S := (p e).2
  have hmem : t ∈ ((↑S : Set ℂ)ᶜ : Set ℂ) := ht
  set F := (hfin ⟨t, hmem⟩).toFinset
  have hcP : charP hfin b t = ∏ x ∈ F, (X - C (b x)) := by rw [charP, dite_eq_left_of_eq_true (eq_true hmem)]
  have hmon : (charP hfin b t).Monic := hcP ▸ monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hdeg : (charP hfin b t).natDegree = d := by
    rw [hcP, natDegree_finsetProd_X_sub_C_eq_card, hd]
  have heF : e ∈ F := by
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
  have hroot : (charP hfin b t).eval (b e) = 0 := by
    rw [hcP, eval_prod]
    exact Finset.prod_eq_zero heF (by simp)
  rw [hmon.as_sum, hdeg] at hroot
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hroot
  rw [Fin.sum_univ_eq_sum_range (fun i => (P i).eval t * b e ^ i) d]
  rw [← hroot]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP i t ht]

/-- **Moderate holomorphic functions bounded near the punctures are integral over `ℂ[t]`.** -/
theorem isIntegralElem_of_bdd (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    (b : modAlg S p) (hbS : BddNearS S p b) : (polyB S p).toRingHom.IsIntegralElem b := by
  classical
  obtain ⟨d, hd⟩ := card_fibre_const hp hfin
  choose P hP using fun k => exists_charP_coeff_poly hp hfin b.2.1 b.2.2 hbS k
  let Q : ℂ[X][X] := X ^ d + ∑ i : Fin d, C (P i) * X ^ (i : ℕ)
  have hQ : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  refine ⟨Q, hQ, Subtype.ext (funext fun e => ?_)⟩
  have h1 : ((Q.eval₂ (polyB S p).toRingHom b : modAlg S p) : E → ℂ) e =
      (evB (S := S) (p := p) e).toRingHom (Q.eval₂ (polyB S p).toRingHom b) := rfl
  rw [h1, Polynomial.hom_eval₂]
  simp only [Q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have h2 : ∀ a : ℂ[X], ((evB (S := S) (p := p) e).toRingHom.comp (polyB S p).toRingHom) a =
      a.eval (p e : ℂ) := fun a => polyB_apply a e
  simp only [h2]
  exact charP_poly_identity hfin hd b P hP e

end charP

end Artin

end StableAdams.EtaleHomotopyType
