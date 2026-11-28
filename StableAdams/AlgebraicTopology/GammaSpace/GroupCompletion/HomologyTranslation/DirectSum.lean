module

public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Assembling the translation clauses from graded pieces

Module algebra for the two translation clauses
`StableAdams.McDuffSegalGroupCompletion.translationSurjective` / `translationInjective` (used by
`nabla_stable_of_translation`; Kitchloo, proof of Theorem 5.12).

Setting: `a : M →ₗ M`, `b : N →ₗ N`, `u : M →ₗ N` with `u ∘ a = b ∘ u`.

* `eventuallyHit`, `eventuallyKilled`: the elements of `N` that land in `range u` after some power
  of `b`, and the elements of `M` killed by some power of `a`, form submodules.
* `exists_pow_eq_of_ker` (injective half from kernel death) and `ker_killed_of_graded`: if `⨁ k, M k → M` is surjective and `⨁ j, N j → N` injective, and `u` sends grade `k`
  into component `c k` (with `c` injective) by `uk k`, and on each grade an element whose `uk`-image vanishes is
  killed by a power of `a`, then two elements of `M` with the same `u`-image agree after a power of `a`.

This is the shape that combines a grade splitting of the source homology, the translation
as the grade-raising tensor map, a component splitting of the target, and the per-grade
stabilization core.
-/

namespace StableAdams.McDuffSegalGroupCompletion.TranslationGlue

open DirectSum

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (a : M →ₗ[R] M) (b : N →ₗ[R] N) (u : M →ₗ[R] N)

theorem pow_comm (hcomm : u ∘ₗ a = b ∘ₗ u) (j : ℕ) (x : M) : u ((a ^ j) x) = (b ^ j) (u x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    exact congrArg (b ^ j) (LinearMap.congr_fun hcomm x)

/-- The elements that land in `range u` after some power of `b` form a submodule. -/
def eventuallyHit (hcomm : u ∘ₗ a = b ∘ₗ u) : Submodule R N where
  carrier := {y | ∃ (j : ℕ) (x : M), (b ^ j) y = u x}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro y y' ⟨j, x, hx⟩ ⟨j', x', hx'⟩
    refine ⟨j + j', (a ^ j') x + (a ^ j) x', ?_⟩
    rw [map_add, map_add, pow_comm a b u hcomm, pow_comm a b u hcomm, ← hx, ← hx',
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm j' j]
  smul_mem' := by
    rintro r y ⟨j, x, hx⟩
    exact ⟨j, r • x, by rw [map_smul, map_smul, hx]⟩

/-- The elements killed by some power of `a` form a submodule. -/
def eventuallyKilled : Submodule R M where
  carrier := {z | ∃ j : ℕ, (a ^ j) z = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro z z' ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    have e1 : (a ^ (j + j')) z = (a ^ j') ((a ^ j) z) := by
      rw [add_comm, pow_add, Module.End.mul_apply]
    have e2 : (a ^ (j + j')) z' = (a ^ j) ((a ^ j') z') := by
      rw [pow_add, Module.End.mul_apply]
    rw [map_add, e1, e2, hj, hj', map_zero, map_zero, add_zero]
  smul_mem' := by
    rintro r z ⟨j, hj⟩
    exact ⟨j, by rw [map_smul, hj, smul_zero]⟩

/-- **Injective half from kernel death.** -/
theorem exists_pow_eq_of_ker (hK : ∀ z, u z = 0 → ∃ j : ℕ, (a ^ j) z = 0) (x x' : M) (h : u x = u x') :
    ∃ j : ℕ, (a ^ j) x = (a ^ j) x' := by
  obtain ⟨j, hj⟩ := hK (x - x') (by rw [map_sub, h, sub_self])
  exact ⟨j, by rw [map_sub, sub_eq_zero] at hj; exact hj⟩

variable {κ J : Type*} [DecidableEq κ] [DecidableEq J]
  {Mk : κ → Type*} [∀ k, AddCommGroup (Mk k)] [∀ k, Module R (Mk k)]
  {Nj : J → Type*} [∀ j, AddCommGroup (Nj j)] [∀ j, Module R (Nj j)]

/-- **Kernel death from gradings.** -/
theorem ker_killed_of_graded (eM : (⨁ k, Mk k) →ₗ[R] M) (hM : Function.Surjective eM)
    (eN : (⨁ j, Nj j) →ₗ[R] N) (hN : Function.Injective eN)
    (c : κ → J) (hc : Function.Injective c) (uk : ∀ k, Mk k →ₗ[R] Nj (c k))
    (hu : ∀ k (x : Mk k), u (eM (DirectSum.of Mk k x)) = eN (DirectSum.of Nj (c k) (uk k x)))
    (hI : ∀ k (x : Mk k), uk k x = 0 → ∃ j : ℕ, (a ^ j) (eM (DirectSum.of Mk k x)) = 0)
    (z : M) (hz : u z = 0) : ∃ j : ℕ, (a ^ j) z = 0 := by
  classical
  suffices hK : z ∈ eventuallyKilled a from hK
  obtain ⟨w, rfl⟩ := hM z
  -- the componentwise image map
  let Φ : (⨁ k, Mk k) →ₗ[R] (⨁ j, Nj j) :=
    DirectSum.toModule R κ (⨁ j, Nj j) fun k => DirectSum.lof R J Nj (c k) ∘ₗ uk k
  have hΦ : u ∘ₗ eM = eN ∘ₗ Φ :=
    DirectSum.linearMap_ext R fun k => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Φ, DirectSum.toModule_lof]
      rw [DirectSum.lof_eq_of, hu, DirectSum.lof_eq_of]
  have hcompk : ∀ k, DirectSum.component R J Nj (c k) ∘ₗ Φ =
      uk k ∘ₗ DirectSum.component R κ Mk k := by
    intro k
    refine DirectSum.linearMap_ext R fun k' => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Φ, DirectSum.toModule_lof]
    by_cases hk : k' = k
    · subst hk
      simp only [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of]
      have hck : c k' ≠ c k := fun e => hk (hc e)
      simp [hk, hck]
  have hcomp : ∀ k, uk k (w k) = 0 := by
    intro k
    have hw : Φ w = 0 := by
      apply hN
      have := LinearMap.congr_fun hΦ w
      simp only [LinearMap.comp_apply] at this
      rw [← this, hz, map_zero]
    have := LinearMap.congr_fun (hcompk k) w
    simp only [LinearMap.comp_apply, hw, map_zero] at this
    rw [← DirectSum.apply_eq_component] at this
    exact this.symm
  -- each graded piece is eventually killed, hence so is the sum
  rw [← DirectSum.sum_support_of w, map_sum]
  exact Submodule.sum_mem _ fun k _ => hI k (w k) (hcomp k)

end StableAdams.McDuffSegalGroupCompletion.TranslationGlue
