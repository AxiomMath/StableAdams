module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `k`-th power of `GL₁` and the equivariance of the power map of `𝔸¹`

Over `Spec ℤ`:

* `mat1_pow`: `(M^k)₀₀ = (M₀₀)^k` for `1 × 1` matrices;
* **`glPow k : GL₁ ⟶ GL₁`** with **`glPow_pt`** (`glEquiv (g ≫ glPow) = (glEquiv g)^k` on all `T`-points);
* `powAO k`, **`affEquiv_powAO`**: the power map of `𝔸¹` over `Spec ℤ` is the coordinatewise `k`-th power;
* **`glAct_pow`**: the `GL₁`-action on `𝔸¹` is equivariant along `(powA k, glPow k)`:
  `(x · g)^k = x^k · g^k`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section alg

variable {R : Type*} [CommRing R]

lemma mat1_pow (M : Matrix (Fin 1) (Fin 1) R) (k : ℕ) : (M ^ k) 0 0 = (M 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

end alg

/-- **The `k`-th power of `GL₁`** over `Spec ℤ`. -/
def glPow (k : ℕ) : GLn ZB 1 ⟶ GLn ZB 1 := (glEquiv _).symm ((glEquiv _ (𝟙 _)) ^ k)

theorem glPow_pt {T : Over ZB} (k : ℕ) (g : T ⟶ GLn ZB 1) : glEquiv T (g ≫ glPow k) = (glEquiv T g) ^ k := by
  rw [glPow, glEquiv_comp, Equiv.apply_symm_apply, map_pow, ← glEquiv_comp, Category.comp_id]

/-- The power map of `𝔸¹` as a map over `Spec ℤ`. -/
def powAO (k : ℕ) : AffOver ZB 1 ⟶ AffOver ZB 1 := Over.homMk (powA k) (toZB_eq _ _)

/-- **The power map of `𝔸¹` on `T`-points is the coordinatewise `k`-th power.** -/
theorem affEquiv_powAO {T : Over ZB} (k : ℕ) (x : T ⟶ AffOver ZB 1) :
    affEquiv T (x ≫ powAO k) = fun j => (affEquiv T x j) ^ k := by
  funext j
  rw [Subsingleton.elim j 0]
  change ((x ≫ powAO k).left).appTop (AffineSpace.coord ZB 0) = (x.left.appTop (AffineSpace.coord ZB 0)) ^ k
  rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change x.left.appTop ((powA k).appTop (AffineSpace.coord ZB 0)) = _
  rw [powA, AffineSpace.homOfVector_appTop_coord, map_pow]

/-- **The `GL₁`-action on `𝔸¹` is equivariant for the `k`-th powers**: `(x · g)^k = x^k · g^k`. -/
theorem glAct_pow {T : Over ZB} (k : ℕ) (x : T ⟶ AffOver ZB 1) (g : T ⟶ GLn ZB 1) :
    (lift x g ≫ glAct) ≫ powAO k = lift (x ≫ powAO k) (g ≫ glPow k) ≫ glAct := by
  apply (affEquiv T).injective
  rw [affEquiv_powAO, glAct_points, glAct_points, affEquiv_powAO, glPow_pt]
  funext j
  rw [Subsingleton.elim j 0]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Units.val_pow_eq_pow_val, mat1_pow, mul_pow]

end StableAdams.ArithmeticFractureSquare.PointNerve
