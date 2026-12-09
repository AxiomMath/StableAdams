module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibres of a polynomial map as closed algebraic subsets

For a tuple `t = (t₁, …, t_r)` of elements of a `ℂ`-algebra `A`:

* `tupleEval`, `continuous_tupleEval`: the polynomial map `x ↦ (x(t₁), …, x(t_r)) : AffPt A → ℂ^r`;
* `fibreT`, **`mem_cpxZero_fibreT`**: the fibre over `s` as the closed algebraic subset
  `cpxZero (fibreT t s)`.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A] {r : ℕ}

/-- The polynomial map `x ↦ (x(t₁), …, x(t_r))`. -/
def tupleEval (t : Fin r → A) (x : AffPt A) : Fin r → ℂ := fun i => x (t i)

lemma continuous_tupleEval (t : Fin r → A) : Continuous (tupleEval t) :=
  continuous_pi fun i => AffPt.continuous_apply (t i)

/-- Equations of the fibre over `s`. -/
def fibreT (t : Fin r → A) (s : Fin r → ℂ) : Finset A := by
  classical exact Finset.univ.image fun i => t i - algebraMap ℂ A (s i)

/-- **The fibre is the closed algebraic subset cut out by `fibreT`.** -/
theorem mem_cpxZero_fibreT (t : Fin r → A) (s : Fin r → ℂ) (x : AffPt A) :
    x ∈ cpxZero (fibreT t s) ↔ tupleEval t x = s := by
  classical
  simp only [cpxZero, fibreT, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    funext i
    have := h i
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
    exact this
  · intro h i
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
    exact congrFun h i

variable {n : ℕ}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
