module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.Analytification.Connected.NonvanishingLocus
import StableAdams.Analysis.Complex.Polynomial.GrowthBound

@[expose] public section

/-!
# Separately holomorphic, polynomially bounded functions on a generic locus are polynomials

**`eq_mvpoly_of_growth`**: let `h : MvPolynomial (Fin d) ℂ` be nonzero and `f : (Fin d → ℂ) → ℂ` be continuous on the
generic locus `{h ≠ 0}`, complex differentiable along every coordinate line there, and bounded there by
`C (1 + ‖y‖)^N`. Then `f` agrees on `{h ≠ 0}` with a polynomial.

Proof by induction on `d` (first coordinate via `finSuccEquiv`): on generic lines in the first coordinate `f` is a
polynomial of degree `≤ N` (`PolyGrowth.eq_poly_of_growth`), determined by `N + 1` generic slices, which are
polynomials by induction (Lagrange interpolation); agreement on the generic locus of a nonzero product polynomial
extends by density (`GenericLocus.dense_polynomial_nonvanishing`) and continuity.
-/

open MvPolynomial Topology

namespace StableAdams.AlgebraicPermutativeCategories

namespace MultiPolyGrowth

/-- The hypotheses on `f` relative to `h`. -/
structure Hyp {d : ℕ} (h : MvPolynomial (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ) (N : ℕ) (C : ℝ) : Prop where
  cont : ContinuousOn f {y | eval y h ≠ 0}
  diff : ∀ y, eval y h ≠ 0 → ∀ i, DifferentiableAt ℂ (fun s => f (Function.update y i s)) (y i)
  bound : ∀ y, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N

lemma norm_cons_le {d : ℕ} (s : ℂ) (y : Fin d → ℂ) : ‖(Fin.cons s y : Fin (d + 1) → ℂ)‖ ≤ ‖s‖ + ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; linarith [norm_nonneg y]
  · simp only [Fin.cons_succ]; linarith [norm_le_pi_norm y j, norm_nonneg s]

lemma one_add_pow_cons_le {d : ℕ} (N : ℕ) (s : ℂ) (y : Fin d → ℂ) :
    (1 + ‖(Fin.cons s y : Fin (d + 1) → ℂ)‖) ^ N ≤ (1 + ‖y‖) ^ N * (1 + ‖s‖) ^ N := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith [norm_cons_le s y, norm_nonneg s, norm_nonneg y]

lemma continuous_cons {d : ℕ} (s : ℂ) : Continuous (fun y : Fin d → ℂ => (Fin.cons s y : Fin (d + 1) → ℂ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_const
  · simp only [Fin.cons_succ]; exact continuous_apply j

lemma eval_evalC {d : ℕ} (H : Polynomial (MvPolynomial (Fin d) ℂ)) (a : ℂ) (y : Fin d → ℂ) :
    eval y (Polynomial.eval (C a) H) = Polynomial.eval a (Polynomial.map (eval y) H) := by
  rw [← Polynomial.eval_map_apply]; simp

lemma eval_rename_succ {d : ℕ} (q : MvPolynomial (Fin d) ℂ) (s : ℂ) (y : Fin d → ℂ) :
    eval (Fin.cons s y : Fin (d + 1) → ℂ) (rename Fin.succ q) = eval y q := by
  rw [eval_rename]; rfl

/-- **Separately holomorphic polynomially bounded functions on a generic locus are polynomials.** -/
theorem eq_mvpoly_of_growth : ∀ (d : ℕ) (h : MvPolynomial (Fin d) ℂ), h ≠ 0 → ∀ (f : (Fin d → ℂ) → ℂ) (N : ℕ)
    (C : ℝ), Hyp h f N C → ∃ P : MvPolynomial (Fin d) ℂ, ∀ y, eval y h ≠ 0 → f y = eval y P
  | 0, h, _, f, N, C, _ => ⟨MvPolynomial.C (f default), fun y _ => by
      rw [eval_C, Subsingleton.elim y default]⟩
  | d + 1, h, hh, f, N, C, hf => by
    -- replace `C` by `|C|`
    have hb : ∀ y, eval y h ≠ 0 → ‖f y‖ ≤ |C| * (1 + ‖y‖) ^ N := fun y hy =>
      (hf.bound y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    set H := finSuccEquiv ℂ d h
    have hH : H ≠ 0 := by
      intro h0; apply hh; exact (finSuccEquiv ℂ d).injective (h0.trans (map_zero _).symm)
    have hevalH : ∀ (s : ℂ) (y : Fin d → ℂ),
        eval (Fin.cons s y : Fin (d + 1) → ℂ) h = Polynomial.eval s (Polynomial.map (eval y) H) :=
      fun s y => eval_eq_eval_mv_eval' y s h
    -- generic slice values
    set B : Set ℂ := {a | Polynomial.eval (MvPolynomial.C a) H = 0}
    have hB : B.Finite :=
      (Polynomial.finite_setOfPred_isRoot hH).preimage (MvPolynomial.C_injective (Fin d) ℂ).injOn
    let e := hB.infinite_compl.natEmbedding
    let v : Fin (N + 1) → ℂ := fun l => (e l.val : ℂ)
    have hv : Function.Injective v := fun a b hab =>
      Fin.ext (e.injective (Subtype.ext hab))
    have hvB : ∀ l, v l ∉ B := fun l => (e l.val).2
    let q : Fin (N + 1) → MvPolynomial (Fin d) ℂ := fun l => Polynomial.eval (MvPolynomial.C (v l)) H
    have hq : ∀ l, q l ≠ 0 := fun l => hvB l
    have hqeval : ∀ l y, eval y (q l) = eval (Fin.cons (v l) y : Fin (d + 1) → ℂ) h := fun l y => by
      rw [eval_evalC, hevalH]
    -- the slices are polynomials by induction
    have hslice : ∀ l, ∃ Q : MvPolynomial (Fin d) ℂ, ∀ y, eval y (q l) ≠ 0 →
        f (Fin.cons (v l) y) = eval y Q := by
      intro l
      refine eq_mvpoly_of_growth d (q l) (hq l) (fun y => f (Fin.cons (v l) y)) N (|C| * (1 + ‖v l‖) ^ N)
        ⟨?_, ?_, ?_⟩
      · refine hf.cont.comp (continuous_cons (v l)).continuousOn fun y hy => ?_
        show eval _ h ≠ 0
        rw [← hqeval]; exact hy
      · intro y hy j
        have hy' : eval (Fin.cons (v l) y : Fin (d + 1) → ℂ) h ≠ 0 := by rw [← hqeval]; exact hy
        have := hf.diff _ hy' j.succ
        simp only [Fin.cons_succ] at this
        simpa only [Fin.cons_update] using this
      · intro y hy
        have hy' : eval (Fin.cons (v l) y : Fin (d + 1) → ℂ) h ≠ 0 := by rw [← hqeval]; exact hy
        refine (hb _ hy').trans ?_
        calc |C| * (1 + ‖(Fin.cons (v l) y : Fin (d + 1) → ℂ)‖) ^ N
            ≤ |C| * ((1 + ‖y‖) ^ N * (1 + ‖v l‖) ^ N) :=
              mul_le_mul_of_nonneg_left (one_add_pow_cons_le N (v l) y) (abs_nonneg C)
          _ = |C| * (1 + ‖v l‖) ^ N * (1 + ‖y‖) ^ N := by ring
    choose Q hQ using hslice
    -- the interpolating polynomial
    let P' : Polynomial (MvPolynomial (Fin d) ℂ) :=
      ∑ l, Polynomial.C (Q l) * (Lagrange.basis Finset.univ v l).map (MvPolynomial.C)
    let P : MvPolynomial (Fin (d + 1)) ℂ := (finSuccEquiv ℂ d).symm P'
    have hPeval : ∀ (s : ℂ) (y : Fin d → ℂ), eval (Fin.cons s y : Fin (d + 1) → ℂ) P =
        Polynomial.eval s (Lagrange.interpolate Finset.univ v (fun l => eval y (Q l))) := by
      intro s y
      rw [eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply, Lagrange.interpolate_apply]
      simp only [P', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      funext l
      congr 2
      have : (eval y).comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin d) ℂ) = RingHom.id ℂ := by
        ext a; simp
      rw [this, Polynomial.map_id]
    -- the generic product polynomial
    set lead := H.leadingCoeff
    have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hH
    let G : MvPolynomial (Fin (d + 1)) ℂ := h * rename Fin.succ lead * ∏ l, rename Fin.succ (q l)
    have hren : Function.Injective (rename (R := ℂ) (Fin.succ : Fin d → Fin (d + 1))) :=
      rename_injective _ (Fin.succ_injective _)
    have hG : G ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hh fun h0 => hlead (hren (h0.trans (map_zero _).symm))) ?_
      exact Finset.prod_ne_zero_iff.2 fun l _ h0 => hq l (hren (h0.trans (map_zero _).symm))
    -- agreement on the generic locus of `G`
    have hagree : ∀ y, eval y G ≠ 0 → f y = eval y P := by
      intro y hy
      rw [← Fin.cons_self_tail y] at hy ⊢
      set s := y 0
      set y' := Fin.tail y
      simp only [G, map_mul, map_prod, eval_rename_succ] at hy
      have hhy : eval (Fin.cons s y' : Fin (d + 1) → ℂ) h ≠ 0 := fun h0 => hy (by rw [h0]; ring)
      have hleady : eval y' lead ≠ 0 := fun h0 => hy (by rw [h0]; ring)
      have hqy : ∀ l, eval y' (q l) ≠ 0 := fun l h0 => hy (by
        rw [Finset.prod_eq_zero (Finset.mem_univ l) h0]; ring)
      set Hy := Polynomial.map (eval y') H
      have hHy : Hy ≠ 0 := by
        intro h0
        apply hleady
        have := congrArg (fun p => p.coeff H.natDegree) h0
        simpa [Hy, Polynomial.coeff_map] using this
      let R := Hy.roots.toFinset
      have hnotroot : ∀ t ∉ R, eval (Fin.cons t y' : Fin (d + 1) → ℂ) h ≠ 0 := by
        intro t ht h0
        apply ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hHy]
        show Polynomial.eval t Hy = 0
        rw [← hevalH]; exact h0
      have hφd : DifferentiableOn ℂ (fun t => f (Fin.cons t y')) (↑R)ᶜ := by
        intro t ht
        have := hf.diff _ (hnotroot t ht) 0
        simp only [Fin.cons_zero, Fin.update_cons_zero] at this
        exact this.differentiableWithinAt
      obtain ⟨p, hpN, hp⟩ := PolyGrowth.eq_poly_of_growth (C := |C| * (1 + ‖y'‖) ^ N) (N := N) R hφd
        (fun t ht => (hb _ (hnotroot t ht)).trans (by
          calc |C| * (1 + ‖(Fin.cons t y' : Fin (d + 1) → ℂ)‖) ^ N
              ≤ |C| * ((1 + ‖y'‖) ^ N * (1 + ‖t‖) ^ N) :=
                mul_le_mul_of_nonneg_left (one_add_pow_cons_le N t y') (abs_nonneg C)
            _ = |C| * (1 + ‖y'‖) ^ N * (1 + ‖t‖) ^ N := by ring))
      have hvR : ∀ l, v l ∉ R := fun l hl => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hHy] at hl
        apply hqy l
        rw [hqeval, hevalH]; exact hl
      have hpint : p = Lagrange.interpolate Finset.univ v (fun l => eval y' (Q l)) := by
        refine Lagrange.eq_interpolate_of_eval_eq _ hv.injOn ?_ fun l _ => ?_
        · rw [Finset.card_univ, Fintype.card_fin]
          exact (Polynomial.degree_le_of_natDegree_le hpN).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
        · rw [← hp (v l) (hvR l), hQ l y' (hqy l)]
      have hsR : s ∉ R := fun hs => hhy (by
        rw [hevalH]; exact (Polynomial.mem_roots hHy).1 (Multiset.mem_toFinset.1 hs))
      rw [hp s hsR, hpint, hPeval]
    refine ⟨P, fun y hy => ?_⟩
    have hsub : {y | eval y G ≠ 0} ⊆ {y | eval y h ≠ 0} := fun y hy h0 => hy (by
      simp only [G, map_mul, h0, zero_mul])
    refine Set.EqOn.of_subset_closure (s := {y | eval y G ≠ 0}) (fun y hy => hagree y hy) hf.cont (MvPolynomial.continuous_eval P).continuousOn hsub ?_ hy
    have := (GenericLocus.dense_polynomial_nonvanishing G hG).open_subset_closure_inter
      (GenericLocus.isOpen_polynomial_nonvanishing h)
    refine this.trans (closure_mono fun z hz => hz.2)

end MultiPolyGrowth

end StableAdams.AlgebraicPermutativeCategories
