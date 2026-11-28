module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.TensorProduct

@[expose] public section

/-!
# Ranks of eigenvalue-`2` subspaces

`eig2 f = ker (f - 2)` for an endomorphism `f`. Intertwining maps send `eig2` to `eig2`
(`eig2Map`); an injective intertwining map bounds ranks from below (`rank_eig2_le_of_injective`), a
surjective one from above provided `f` is annihilated by `(X - 2) S` with `S(2) ≠ 0`
(`rank_eig2_le_of_surjective`), and linear equivalences preserve them (`rank_eig2_eq_of_equiv`).
-/

open Polynomial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

variable {R : Type u} [Field R] {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- The eigenvalue-`2` subspace. -/
def eig2 (f : Module.End R M) : Submodule R M := LinearMap.ker (f - (2 : R) • 1)

lemma mem_eig2 {f : Module.End R M} {x : M} : x ∈ eig2 f ↔ f x = (2 : R) • x := by
  rw [eig2, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    sub_eq_zero]

variable {f : Module.End R M} {f' : Module.End R M'} (g : M →ₗ[R] M')
  (he : ∀ x, g (f x) = f' (g x))

/-- An intertwining map sends `eig2` to `eig2`. -/
def eig2Map : eig2 f →ₗ[R] eig2 f' :=
  g.restrict fun x hx => by
    rw [mem_eig2] at hx ⊢
    rw [← he, hx, map_smul]

include he in
theorem rank_eig2_le_of_injective (hg : Function.Injective g) :
    Module.rank R (eig2 f) ≤ Module.rank R (eig2 f') :=
  LinearMap.rank_le_of_injective (eig2Map g he)
    fun _ _ h => Subtype.ext (hg (congrArg Subtype.val h))

include he in
theorem rank_eig2_le_of_surj_on (hs : ∀ y ∈ eig2 f', ∃ x ∈ eig2 f, g x = y) :
    Module.rank R (eig2 f') ≤ Module.rank R (eig2 f) :=
  LinearMap.rank_le_of_surjective (eig2Map g he) fun ⟨y, hy⟩ => by
    obtain ⟨x, hx, hxy⟩ := hs y hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

include he in
/-- **A surjection onto a quotient does not increase the rank of `eig2`**, when `2` is a simple
root of an annihilating polynomial. -/
theorem rank_eig2_le_of_surjective (hg : Function.Surjective g) (S : R[X]) (hS : S.eval 2 ≠ 0)
    (hann : aeval f ((X - C 2) * S) = 0) : Module.rank R (eig2 f') ≤ Module.rank R (eig2 f) := by
  refine rank_eig2_le_of_surj_on g he fun y hy => ?_
  obtain ⟨x, rfl⟩ := hg y
  refine ⟨(S.eval 2)⁻¹ • aeval f S x, ?_, ?_⟩
  · rw [mem_eig2, map_smul, smul_comm (2 : R) (S.eval 2)⁻¹]
    congr 1
    have h := LinearMap.congr_fun hann x
    rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, LinearMap.zero_apply, sub_eq_zero] at h
    exact h
  · rw [map_smul, aeval_intertwine g he S x, aeval_apply_of_eq_smul (mem_eig2.mp hy) S, smul_smul,
      inv_mul_cancel₀ hS, one_smul]

/-- Linear equivalences preserve the rank of `eig2`. -/
theorem rank_eig2_eq_of_equiv (e : M ≃ₗ[R] M') (he' : ∀ x, e (f x) = f' (e x)) :
    Module.rank R (eig2 f) = Module.rank R (eig2 f') := by
  refine le_antisymm (rank_eig2_le_of_injective e.toLinearMap he' e.injective)
    (rank_eig2_le_of_surj_on e.toLinearMap he' fun y hy => ⟨e.symm y, ?_, by simp⟩)
  rw [mem_eig2] at hy ⊢
  apply e.injective
  rw [he', LinearEquiv.apply_symm_apply, hy, map_smul, LinearEquiv.apply_symm_apply]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
