module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.Basic

/-!
# Stability of the transition maps in a two-column couple

Let `C` be a filtered couple whose `E²`-page vanishes outside the columns `0` and `n`.  This file
shows that a class of `H_N(F_a)` which dies in a later stage `H_N(F_b)` already dies in
`H_N(F_{a+1})`, as long as the columns in between vanish.  Consequently the projection
`H_{n+q}(X) → E²_{n,q}` of the Wang sequence is well defined.

* `tr_succ_eq_zero_of_isZero_E2`: one step of the stability argument.
* `tr_succ_eq_zero_of_isZero`: the stability statement along a range of vanishing columns.
* `exists_ι_eq_of_col`: every class of `H_{n+q}(X)` comes from `H_{n+q}(F_{n+1})`.
* `exists_d1_eq_of_ι_eq_zero`: a class of `H_{n+q}(F_{n+1})` dying in `H_{n+q}(X)` has image in
  `E¹_{n,q}` which is a `d¹`-boundary.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits

variable {R : Type u} [Ring R]

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R)

/-- One step of the stability argument: if `E²_{t+1,s} = 0` with `t + s = N` and the image of
`x ∈ H_N(F_t)` in `H_N(F_{t+2})` vanishes, then already its image in `H_N(F_{t+1})` vanishes. -/
theorem tr_succ_eq_zero_of_isZero_E2 {t s N : ℕ} (hN : t + s = N) (hz : IsZero (C.E2 (t + 1) s))
    (x : C.D t N)
    (hx : C.tr (Nat.le_succ (t + 1)) N (C.tr (Nat.le_succ t) N x) = 0) :
    C.tr (Nat.le_succ t) N x = 0 := by
  subst hN
  obtain ⟨w, hw⟩ := C.exact_tr (t + 1) (t + 1 + s) (t + s) (by omega) _ hx
  have hcyc : (C.E2cx (t + 1) s).g w = 0 := by
    show C.d1 t s w = 0
    rw [d1_apply, hw]
    exact C.j_tr t (t + s) x
  have h0 : cycleClass (C.E2cx (t + 1) s) ⟨w, hcyc⟩ = 0 := by
    have h := ModuleCat.subsingleton_of_isZero hz
    exact @Subsingleton.elim _ h _ _
  obtain ⟨v, hv⟩ : ∃ v : C.E1 (t + 1 + 1) s, C.d1 (t + 1) s v = w :=
    (cycleClass_eq_zero_iff (C.E2cx (t + 1) s) ⟨w, hcyc⟩).1 h0
  rw [← hw, ← hv, d1_apply]
  exact C.k_j _ _ _ _ _

/-- Stability: if `E²_{t,N+1-t} = 0` for `a < t < b` (and `b ≤ N + 2`), then an element of
`H_N(F_a)` whose image in `H_N(F_b)` vanishes already vanishes in `H_N(F_{a+1})`. -/
theorem tr_succ_eq_zero_of_isZero (N a b : ℕ) (hab : a ≤ b) (hb : b ≤ N + 2)
    (hz : ∀ t, a < t → t < b → IsZero (C.E2 t (N + 1 - t))) (y : C.D a N)
    (hy : C.tr hab N y = 0) : C.tr (Nat.le_succ a) N y = 0 := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [C.tr_refl_apply] at hy
    rw [hy, map_zero]
  | succ b hab ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact hy
    · obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
      have h1 : C.tr (Nat.le_succ (t + 1)) N (C.tr (Nat.le_succ t) N (C.tr (by omega : a ≤ t) N y))
          = 0 := by
        rw [C.tr_tr_apply, C.tr_tr_apply]
        exact hy
      have h2 := C.tr_succ_eq_zero_of_isZero_E2 (t := t) (s := N + 1 - (t + 1)) (N := N)
        (by omega) (hz (t + 1) hlt (by omega)) _ h1
      rw [C.tr_tr_apply] at h2
      exact ih (by omega) (fun t' h3 h4 => hz t' h3 (by omega)) h2

/-- In a couple whose `E²`-page is concentrated in the columns `0` and `n`, every class of
`H_{n+q}(X)` comes from `H_{n+q}(F_{n+1})`. -/
theorem exists_ι_eq_of_col {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q : ℕ)
    (h : C.H (n + q)) : ∃ y : C.D (n + 1) (n + q), C.ι (n + 1) (n + q) y = h := by
  have hle := C.Gs_le_of_isZero (n + q) (n + 1) (n + q + 1) (by omega) le_rfl
    (fun p hp _ => hcol p _ (by omega) (by omega))
  rw [C.Gs_succ_self] at hle
  exact (C.mem_Gs).1 (hle Submodule.mem_top)

/-- In a couple whose `E²`-page is concentrated in the columns `0` and `n`, if
`y ∈ H_{n+q}(F_{n+1})` dies in `H_{n+q}(X)`, then `j y ∈ E¹_{n,q}` is a `d¹`-boundary. -/
theorem exists_d1_eq_of_ι_eq_zero {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q))
    (q : ℕ) (y : C.D (n + 1) (n + q)) (hy : C.ι (n + 1) (n + q) y = 0) :
    ∃ w : C.E (n + 1) (n + 1 + q), C.d1 n q w = C.j n (n + q) y := by
  have h1 : C.tr (by omega : n + 1 ≤ n + q + 2) (n + q) y = 0 := by
    refine C.ι_inj (n + q) (n + q + 2) le_rfl _ ?_
    rw [C.ι_tr_apply]
    exact hy
  have h2 := C.tr_succ_eq_zero_of_isZero (n + q) (n + 1) (n + q + 2) (by omega) le_rfl
    (fun t ht ht' => hcol t _ (by omega) (by omega)) y h1
  obtain ⟨w, hw⟩ := C.exact_tr (n + 1) (n + 1 + q) (n + q) (by omega) y h2
  refine ⟨w, ?_⟩
  rw [d1_apply, hw]

end FilteredCouple

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
