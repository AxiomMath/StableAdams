module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.SimpleRing.Principal
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The roots of a polynomial on `ℂ¹`

For `δ : MvPolynomial (Fin 1) ℂ`:

* `rootPoly`, `eval_rootPoly`, `rootPoly_ne_zero`: the polynomial in one variable underlying `δ`,
  its values, and its nonvanishing for `δ ≠ 0`;
* `rootPts`, `rootPts_injective`: the distinct roots of `δ`, enumerated;
* `mem_punct_of`, `mem_O_of`: for `δ ≠ 0`, a point `z` of `{δ ≠ 0} ⊆ ℂ¹` has coordinate in the
  complement `Punct (rootPts δ)` of the roots, and every `w` in `Punct (rootPts δ)` gives a point of
  `{δ ≠ 0}`.
-/

noncomputable section

open Set CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {V V' X : Type} [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace X]

variable (k : Type) [Field k]

/-! ### One-dimensional bases -/

section oneDim

open MvPolynomial

variable (δ : MvPolynomial (Fin 1) ℂ)

/-- The polynomial in one variable underlying `δ`. -/
def rootPoly : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) δ

lemma eval_rootPoly (w : ℂ) : (rootPoly δ).eval w = MvPolynomial.eval (fun _ => w) δ := by
  unfold rootPoly
  induction δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma fin1_eq (z : Fin 1 → ℂ) : z = fun _ => z 0 := funext fun i => by fin_cases i; rfl

lemma rootPoly_ne_zero (hδ : δ ≠ 0) : rootPoly δ ≠ 0 := by
  intro hq
  apply hδ
  apply MvPolynomial.funext
  intro z
  rw [fin1_eq z, ← eval_rootPoly, hq, map_zero, Polynomial.eval_zero]

/-- The roots of `δ`, enumerated. -/
def rootPts : Fin (rootPoly δ).roots.toFinset.card → ℂ := fun j => ((rootPoly δ).roots.toFinset.equivFin.symm j).1

lemma rootPts_injective : Function.Injective (rootPts δ) := fun _ _ h =>
  (rootPoly δ).roots.toFinset.equivFin.symm.injective (Subtype.ext h)

lemma mem_punct_of (hδ : δ ≠ 0) (z : {z : Fin 1 → ℂ | MvPolynomial.eval z δ ≠ 0}) : z.1 0 ∈ Punct (rootPts δ) := by
  intro j hj
  have hroot := ((rootPoly δ).roots.toFinset.equivFin.symm j).2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (rootPoly_ne_zero δ hδ), Polynomial.IsRoot.def] at hroot
  apply z.2
  rw [fin1_eq z.1, ← eval_rootPoly]
  rw [hj]; exact hroot

lemma mem_O_of (hδ : δ ≠ 0) (w : Punct (rootPts δ)) :
    (fun _ => w.1 : Fin 1 → ℂ) ∈ {z : Fin 1 → ℂ | MvPolynomial.eval z δ ≠ 0} := by
  intro h
  have hw : w.1 ∈ (rootPoly δ).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (rootPoly_ne_zero δ hδ), Polynomial.IsRoot.def,
      eval_rootPoly]
    exact h
  exact w.2 ((rootPoly δ).roots.toFinset.equivFin ⟨w.1, hw⟩) (by simp [rootPts])

end oneDim

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
