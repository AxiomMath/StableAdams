module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Minors of a rank-one projection and tensor-power representatives

* `LineLam.grass_minor`: the `2 × 2` minors of a rank-one projection vanish;
* `LineLam.powZ`, `powR`: the nested tensor-power representative of the power `[f]ᵐ` (`pow_mk`, the
  semiring power of `VectS`), with its values (`powR_val`) and its rank (`powR_rank`).
-/

noncomputable section

open Matrix Function Equiv StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace LineLam

/-! ### Rank one -/

theorem grass_minor {N : ℕ} (P : Grass 1 N) (a a' c c' : Fin N) :
    P.1 a c * P.1 a' c' = P.1 a c' * P.1 a' c := by
  by_contra hne
  have hdet : (P.1.submatrix ![a, a'] ![c, c']).det ≠ 0 := by
    rw [det_fin_two]
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sub_ne_zero.2 hne
  have h1 := rank_submatrix_le P.1 ![a, a'] ![c, c']
  have hr : P.1.rank = 1 := P.2.2
  rw [hr, rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))] at h1
  simp at h1

/-! ### Tensor powers -/

/-- The values of the nested tensor powers. -/
def powZ (A : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0 => lineG.1
  | m + 1 => tensZ (powZ A m) A

variable {k : ℕ}

end LineLam

open LineLam

/-! ### The classes -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The nested tensor-power representative. -/
def powR (f : C(X, MS)) : ℕ → C(X, MS)
  | 0 => lineS
  | m + 1 => tensS (powR f m) f

theorem pow_mk (f : C(X, MS)) : ∀ m, (⟦f⟧ : VectS X) ^ m = ⟦powR f m⟧
  | 0 => by rw [pow_zero]; rfl
  | m + 1 => by rw [pow_succ, pow_mk f m]; rfl

theorem powR_val (f : C(X, MS)) (x : X) : ∀ m, (powR f m x).2.1 = powZ (f x).2.1 m
  | 0 => rfl
  | m + 1 => by
    change tensZ (powR f m x).2.1 (f x).2.1 = _
    rw [powR_val f x m]; rfl

theorem powR_rank (f : C(X, MS)) (x : X) : ∀ m, (powR f m x).1 = (f x).1 ^ m
  | 0 => rfl
  | m + 1 => by
    change (powR f m x).1 * (f x).1 = _
    rw [powR_rank f x m, pow_succ]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
