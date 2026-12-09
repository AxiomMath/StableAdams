module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hypersurface complements are preconnected

* `eval_aeval_line`: a polynomial restricted to the complex line through `a` and `b`;
* **`isPreconnected_compl_zero`**: the complement of the zero set of a polynomial in `ℂᵐ` is preconnected (the line
  through two of its points meets the zero set in finitely many points).
-/

noncomputable section

open Set MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {m : ℕ}

/-- A polynomial restricted to a complex line. -/
lemma eval_aeval_line (δ : MvPolynomial (Fin m) ℂ) (a b : Fin m → ℂ) (t : ℂ) :
    Polynomial.eval t (aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) δ) =
      eval (fun i => a i + t * (b i - a i)) δ := by
  rw [aeval_def, polynomial_eval_eval₂]
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := by
    ext r; simp
  rw [h1]
  show eval₂ (RingHom.id ℂ) _ δ = eval₂ (RingHom.id ℂ) _ δ
  congr 1
  funext i
  simp

/-- **Hypersurface complements are preconnected.** -/
theorem isPreconnected_compl_zero (δ : MvPolynomial (Fin m) ℂ) :
    IsPreconnected {z : Fin m → ℂ | eval z δ ≠ 0} := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set P := aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)) δ
  have hP : ∀ t, Polynomial.eval t P = eval (fun i => a i + t * (b i - a i)) δ := eval_aeval_line δ a b
  have hP0 : P ≠ 0 := fun h => ha (by
    have := hP 0
    rw [h, Polynomial.eval_zero] at this
    simpa using this.symm)
  set S := P.roots.toFinset
  let φ : ℂ → (Fin m → ℂ) := fun t i => a i + t * (b i - a i)
  have hφ : Continuous φ := continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  refine ⟨φ '' (↑S : Set ℂ)ᶜ, ?_, ⟨0, ?_, ?_⟩, ⟨1, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    show eval (φ t) δ ≠ 0
    rw [← hP]
    intro h0
    exact ht (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP0).2 h0))
  · intro h0
    have := (Polynomial.mem_roots hP0).1 (Multiset.mem_toFinset.1 h0)
    rw [Polynomial.IsRoot, hP] at this
    exact ha (by simpa using this)
  · funext i; simp [φ]
  · intro h0
    have := (Polynomial.mem_roots hP0).1 (Multiset.mem_toFinset.1 h0)
    rw [Polynomial.IsRoot, hP] at this
    exact hb (by simpa using this)
  · funext i; simp [φ]
  · exact (StableAdams.EtaleHomotopyType.Artin.isConnected_compl_finset S).isPreconnected.image φ hφ.continuousOn

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
