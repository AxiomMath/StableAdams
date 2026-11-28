module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Perfect

@[expose] public section

/-!
# The generic locus of a complex polynomial

For every `n` (including `n = 0`) and every nonzero `p : MvPolynomial (Fin n) ℂ`, the generic locus
`{z | eval z p ≠ 0}` is

* nonempty (`nonempty_polynomial_nonvanishing`, polynomial identity `MvPolynomial.funext`);
* open (`isOpen_polynomial_nonvanishing`, continuity of evaluation);
* dense (`dense_polynomial_nonvanishing`, `funext_set` on a box of nonempty open complex sets);
* **path connected** (`isPathConnected_polynomial_nonvanishing`): two points are joined along the complex line
  `t ↦ x + t • (y - x)`, whose restriction polynomial `linePoly p x y` is nonzero (its value at `0` is `p(x)`;
  `eval_linePoly`), avoiding its finitely many roots by the pinned countable-complement theorem in `ℂ`.
-/

open MvPolynomial Topology

namespace StableAdams.AlgebraicPermutativeCategories

namespace GenericLocus

variable {n : ℕ}

/-- The complex line through `x` in direction `y - x`. -/
def line (x y : Fin n → ℂ) (t : ℂ) : Fin n → ℂ := fun i => x i + t * (y i - x i)

lemma continuous_line (x y : Fin n → ℂ) : Continuous (line x y) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

lemma line_zero (x y : Fin n → ℂ) : line x y 0 = x := by funext i; simp [line]

lemma line_one (x y : Fin n → ℂ) : line x y 1 = y := by funext i; simp [line]

/-- The restriction of `p` to the line, as a univariate polynomial. -/
noncomputable def linePoly (p : MvPolynomial (Fin n) ℂ) (x y : Fin n → ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p

/-- **The restriction identity.** -/
theorem eval_linePoly (p : MvPolynomial (Fin n) ℂ) (x y : Fin n → ℂ) (t : ℂ) :
    (linePoly p x y).eval t = eval (line x y t) p := by
  rw [linePoly, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  exact congrArg (fun f => aeval f p) (funext fun i => by simp [line])

/-- The generic locus. -/
def locus (p : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {z | eval z p ≠ 0}

theorem nonempty_polynomial_nonvanishing (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) : (locus p).Nonempty := by
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  by_contra hz
  exact h ⟨z, hz⟩

theorem isOpen_polynomial_nonvanishing (p : MvPolynomial (Fin n) ℂ) : IsOpen (locus p) :=
  isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const

/-- **The generic locus is path connected.** -/
theorem isPathConnected_polynomial_nonvanishing (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) :
    IsPathConnected (locus p) := by
  refine isPathConnected_iff.2 ⟨nonempty_polynomial_nonvanishing p hp, fun x hx y hy => ?_⟩
  have hq : linePoly p x y ≠ 0 := by
    intro h0
    apply hx
    have := eval_linePoly p x y 0
    rw [h0, Polynomial.eval_zero, line_zero] at this
    exact this.symm
  have hZ : {t : ℂ | (linePoly p x y).IsRoot t}.Countable := (Polynomial.finite_setOfPred_isRoot hq).countable
  have hC := hZ.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have h0 : (0 : ℂ) ∈ {t : ℂ | (linePoly p x y).IsRoot t}ᶜ := by
    show ¬ (linePoly p x y).eval 0 = 0
    rw [eval_linePoly, line_zero]; exact hx
  have h1 : (1 : ℂ) ∈ {t : ℂ | (linePoly p x y).IsRoot t}ᶜ := by
    show ¬ (linePoly p x y).eval 1 = 0
    rw [eval_linePoly, line_one]; exact hy
  have hj := (hC.joinedIn 0 h0 1 h1).map (continuous_line x y).continuousOn
  rw [line_zero, line_one] at hj
  refine hj.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  show eval (line x y t) p ≠ 0
  rw [← eval_linePoly]; exact ht

/-- **The generic locus is dense.** -/
theorem dense_polynomial_nonvanishing (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) : Dense (locus p) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨w, hw⟩
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  obtain ⟨I, u, hI, hwu⟩ := isOpen_pi_iff.1 hW w hw
  apply hp
  -- the box `∏ i, (if i ∈ I then u i else univ)` inside `W`
  let s : Fin n → Set ℂ := fun i => if i ∈ I then u i else Set.univ
  refine MvPolynomial.funext_set s (fun i => ?_) fun z hz => ?_
  · by_cases hi : i ∈ I
    · simp only [s, hi, ite_true]
      exact infinite_of_mem_nhds (w i) (((hI i hi).1).mem_nhds (hI i hi).2)
    · simp only [s, hi, ite_false]; exact Set.infinite_univ
  · rw [map_zero]
    by_contra hz0
    have hzW : z ∈ W := hwu fun i (hi : i ∈ I) => by simpa [s, hi] using hz i (Set.mem_univ i)
    have : z ∈ W ∩ locus p := ⟨hzW, hz0⟩
    rw [h] at this; exact this

end GenericLocus

end StableAdams.AlgebraicPermutativeCategories
