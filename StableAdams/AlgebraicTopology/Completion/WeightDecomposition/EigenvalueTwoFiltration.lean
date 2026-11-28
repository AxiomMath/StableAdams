module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EigenvalueTwoRank
public import StableAdams.Algebra.Homology.ModuleCat.FieldDuality
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# `eig₂` is subadditive along invariant filtrations

For an endomorphism `T` preserving an increasing filtration `F_a` (`a : ℤ`) of `M`, the rank of
the eigenvalue-`2` subspace of `T` on `F_a` is at most that on `F_{a-1}` plus that of the induced
map on `F_a / F_{a-1}` (`rank_eig2_restrict_le`). Hence if `F_{-1} = 0` and `F_N = M`,
`rank eig₂ T ≤ Σ_{a ≤ N} rank eig₂ (gr_a T)` (`rank_eig2_le_sum_gr`).
-/

open Finset

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open StableAdams.ArithmeticFractureSquare.FieldDuality

variable {R : Type u} [Field R] {M : Type u} [AddCommGroup M] [Module R M]
  (T : Module.End R M) (F : ℤ → Submodule R M) (hT : ∀ a, ∀ x ∈ F a, T x ∈ F a)

/-- `T` restricted to `F_a`. -/
def resT (a : ℤ) : Module.End R (F a) := T.restrict (hT a)

/-- `T` on `F_a / F_{a-1}`. -/
def grT (a : ℤ) : Module.End R (SubQuot (F a) (F (a - 1))) :=
  Submodule.mapQ _ _ (resT T F hT a) fun x hx => by
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
    exact hT _ _ hx

variable {T F hT}

lemma rank_eig2_congr_F {a a' : ℤ} (h : a = a') :
    Module.rank R (eig2 (resT T F hT a)) = Module.rank R (eig2 (resT T F hT a')) := by
  subst h; rfl

variable (hmono : ∀ a, F (a - 1) ≤ F a)
include hmono

/-- **One filtration step.** -/
theorem rank_eig2_restrict_le (a : ℤ) :
    Module.rank R (eig2 (resT T F hT a)) ≤
      Module.rank R (eig2 (resT T F hT (a - 1))) + Module.rank R (eig2 (grT T F hT a)) := by
  -- the projection to the graded piece
  let π : F a →ₗ[R] SubQuot (F a) (F (a - 1)) := Submodule.mkQ _
  have hπ : ∀ x, π (resT T F hT a x) = grT T F hT a (π x) := fun x => rfl
  let g := eig2Map π hπ
  -- the inclusion of the previous step
  let ι : F (a - 1) →ₗ[R] F a := Submodule.inclusion (hmono a)
  have hι : ∀ x, ι (resT T F hT (a - 1) x) = resT T F hT a (ι x) := fun x => rfl
  have hker : LinearMap.ker g ≤ LinearMap.range (eig2Map ι hι) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : π x.1 = 0 := congrArg Subtype.val hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    let y : F (a - 1) := ⟨x.1.1, h0⟩
    have hy : y ∈ eig2 (resT T F hT (a - 1)) := by
      rw [mem_eig2]
      apply Subtype.ext
      have := congrArg Subtype.val (mem_eig2.mp x.2)
      exact this
    exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext rfl)⟩
  have h1 := LinearMap.rank_range_add_rank_ker g
  have h2 : Module.rank R (LinearMap.range g) ≤ Module.rank R (eig2 (grT T F hT a)) :=
    Submodule.rank_le _
  have h3 : Module.rank R (LinearMap.ker g) ≤ Module.rank R (eig2 (resT T F hT (a - 1))) :=
    (Submodule.rank_mono hker).trans (rank_range_le _)
  rw [← h1, add_comm]
  exact add_le_add h3 h2

/-- **Subadditivity along a finite filtration.** -/
theorem rank_eig2_le_sum_gr (hbot : F (-1) = ⊥) (N : ℕ) :
    Module.rank R (eig2 (resT T F hT N)) ≤
      ∑ a ∈ range (N + 1), Module.rank R (eig2 (grT T F hT a)) := by
  induction N with
  | zero =>
    have h := rank_eig2_restrict_le (T := T) (hT := hT) hmono 0
    have h0 : Module.rank R (eig2 (resT T F hT (0 - 1))) = 0 := by
      have : Subsingleton (F (0 - 1)) := by
        rw [show (0 : ℤ) - 1 = -1 by ring, hbot]
        infer_instance
      exact rank_subsingleton' _ _
    rw [h0, zero_add] at h
    simpa using h
  | succ N ih =>
    have h := rank_eig2_restrict_le (T := T) (hT := hT) hmono ((N + 1 : ℕ) : ℤ)
    rw [rank_eig2_congr_F (show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring)] at h
    rw [Finset.sum_range_succ]
    exact h.trans (add_le_add ih le_rfl)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
