module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.TreeDenominator
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy

@[expose] public section

/-!
# Telescoping products and the box parameters of a block tree

* `telescope`: `R_0 · ∏_i R_{i+1} / R_i = R_last` for positive `R`;
* `TreePar m`: the box parameters, one interval coordinate per edge of each leaf path (the path of
  the leaf `l` has `m l` edges).
-/

open Topology Filter unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-! ### Telescoping -/

section telescopeSec

/-- Telescoping (generic): `R_0 · ∏ R_{i+1}/R_i = R_last` for positive `R`. -/
theorem telescope : ∀ {k : ℕ} (R : Fin (k + 1) → ℝ), (∀ i, 0 < R i) →
    R 0 * ∏ i : Fin k, R i.succ / R i.castSucc = R (Fin.last k)
  | 0, R, _ => by simp
  | k + 1, R, hR => by
    rw [Fin.prod_univ_castSucc]
    have ih := telescope (R ∘ Fin.castSucc) (fun i => hR _)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    have e : ∀ i : Fin k, (i.castSucc : Fin (k + 1)).succ = i.succ.castSucc := fun i => rfl
    simp only [e] at ih ⊢
    rw [← mul_assoc, ih]
    have h := (hR (Fin.last k).castSucc).ne'
    field_simp
    rfl

end telescopeSec

/-! ### The box parameters -/

section tree

variable {X : Type*} [TopologicalSpace X] (c : C(X, OnePoint (Fin 1 → ℂ))) (r : C(X, I)) {n : ℕ}
  (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n))
  (hmem : ∀ l i, l ∈ C l i)

/-- The box parameters: one interval coordinate per edge of each leaf path. -/
abbrev TreePar := (l : Fin n) → Fin (m l) → I

variable (hmono : ∀ l (i : Fin (m l)), C l i.castSucc ⊆ C l i.succ) (hzero : ∀ l, C l 0 = {l})

include hmono hzero

end tree

end StableAdams.ArithmeticFractureSquare.Coherent
