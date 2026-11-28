module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.ConeEquivariant
public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.PowerMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The torus coordinates and the full split action of `𝕊` under the integral Adams operation

* `monoGL_one_pow`: `M_1(t)^k = M_1(t^k)` for diagonal monomial matrices;
* **`torGL_pow`**: the coordinate maps `torGL j : T_n ⟶ GL₁` intertwine the torus power `torPow k`
  and `glPow k`;
* **`psi_actFull`**: the full split action `actFull` of `SAct` (through `actFull_coneActCompl`)
  is equivariant for `ψ^k` (`psiHom`) along `glPow k` (`psi_coneAct`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

lemma monoGL_one_pow {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) (k : ℕ) :
    monoGL (1 : Equiv.Perm (Fin n)) t ^ k = monoGL 1 fun j => t j ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (by simpa using (monoGL_one (R := R) (n := n)).symm)
  | succ k ih =>
    rw [pow_succ, ih, monoGL_mul]
    congr 1
    funext j
    rw [Equiv.Perm.one_apply, pow_succ]

/-- **The torus coordinates intertwine the torus and `GL₁` powers.** -/
theorem torGL_pow {n : ℕ} (k : ℕ) (j : Fin n) : torGL j ≫ glPow k = torPow ZB n k ≫ torGL j := by
  apply (glEquiv _).injective
  rw [glPow_pt, torGL_points]
  conv_rhs => rw [← Category.id_comp (torPow ZB n k), torPow_pt, Equiv.apply_symm_apply]
  conv_lhs => rw [← Category.id_comp (torGL j), torGL_points]
  rw [monoGL_one_pow]

variable (k : ℕ) (hk : 0 < k) (s : SimplexCategory)

/-- **The full split action of `𝕊` is equivariant for `ψ^k`.** -/
theorem psi_actFull :
    SplitSimplicial.actFull (K := sphereSplitS ZB) (glStr ZB 1) s ((SAct ZB).a s) ≫ ((psiHom k hk).app s).hom =
      pullback.map (strS s) (glStr ZB 1) (strS s) (glStr ZB 1) (psiS k hk s) (glPow k).left (𝟙 ZB)
        (by rw [Category.comp_id, psiS_str]) (toZB_eq _ _) ≫
        SplitSimplicial.actFull (K := sphereSplitS ZB) (glStr ZB 1) s ((SAct ZB).a s) := by
  have e : SplitSimplicial.actFull (K := sphereSplitS ZB) (glStr ZB 1) s ((SAct ZB).a s) = actS s :=
    actFull_coneActCompl (glStr ZB 1) (actU ZB 1) (triv1 ZB) s (Category.comp_id _)
  rw [e]
  exact psi_coneAct k hk s

end StableAdams.ArithmeticFractureSquare.PointNerve
