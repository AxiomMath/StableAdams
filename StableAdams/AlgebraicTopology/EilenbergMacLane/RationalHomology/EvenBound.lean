module



public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.PathFibration
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.LoopSpace

/-!
# An upper bound for the rational homology of `K(ℤ, 2m)`

`evenEMBound_of_oddEM`: if `K(ℤ, 2m - 1)` has the rational homology of a sphere, then the rational
homology of `K(ℤ, 2m)` is at most one dimensional in degrees divisible by `2m` and zero in the
other degrees.  The proof uses the Serre spectral sequence of the path fibration over a
`K(ℤ, 2m)` space `Z` (simply connected), whose fibre is the loop space, a `K(ℤ, 2m - 1)`: the
`E²`-page has only the rows `q = 0` and `q = 2m - 1`, both isomorphic to `H_*(Z; ℚ)`, the total
space is contractible, and the edge comparison gives `dim H_p(Z) ≤ dim H_{p-2m}(Z)` for `p ≥ 1`.
-/

@[expose] public section

namespace StableAdams.OddSphereHomotopyType.Rational

open EM

/-- **Induction on the degree.**  Let `Z` be simply connected with base point `z₀`, and suppose the
loop space `Ω Z = Path z₀ z₀` has the rational homology of the sphere `S^{2m-1}`: finite dimensional
of dimension `1` in degrees `0` and `2m - 1` and `0` in the other degrees.  Then `H_p(Z; ℚ)` is
finite dimensional of dimension at most `1` if `2m ∣ p` and `0` otherwise.

By strong induction on `p`: `H_0(Z; ℚ) ≅ ℚ`, and for `p ≥ 1` the dimension count of the path
fibration gives `dim H_p(Z) ≤ ∑_{r=2}^{p} dim H_{p-r}(Z) · dim H_{r-1}(Ω Z)`, in which only the term
`r = 2m` survives (when `2m ≤ p`), so `dim H_p(Z) ≤ dim H_{p-2m}(Z)`, and the sum is empty for
`p < 2m`. -/
theorem finite_finrank_le_of_loop_kz {m : ℕ} (hm : 1 ≤ m) {Z : Type} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] (z₀ : Z)
    (hΩ : ∀ q, Module.Finite ℚ (HQ (Path z₀ z₀) q) ∧
      Module.finrank ℚ (HQ (Path z₀ z₀) q) = if q = 0 ∨ q = 2 * m - 1 then 1 else 0) (p : ℕ) :
    Module.Finite ℚ (HQ Z p) ∧ Module.finrank ℚ (HQ Z p) ≤ if 2 * m ∣ p then 1 else 0 := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain ⟨h1, h2⟩ := finrank_hq_zero (Z := Z)
      exact ⟨h1, by simp [h2]⟩
    · obtain ⟨hfin, hle⟩ := finite_finrank_le_of_loop_finite z₀ (fun q => (hΩ q).1) p hp
        (fun p' hp' => (ih p' hp').1)
      refine ⟨hfin, ?_⟩
      have hterm : ∀ r ∈ Finset.Icc 2 p,
          Module.finrank ℚ (HQ Z (p - r)) * Module.finrank ℚ (HQ (Path z₀ z₀) (r - 1)) =
            if r = 2 * m then Module.finrank ℚ (HQ Z (p - r)) else 0 := by
        intro r hr
        obtain ⟨h2, -⟩ := Finset.mem_Icc.1 hr
        rw [(hΩ (r - 1)).2]
        by_cases h : r = 2 * m
        · simp [h]
        · have h1 : r - 1 ≠ 0 := by omega
          have h2 : r - 1 ≠ 2 * m - 1 := by omega
          simp [h, h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hle
      by_cases hmem : 2 * m ∈ Finset.Icc 2 p
      · simp only [hmem, ↓reduceIte] at hle
        obtain ⟨-, hmp⟩ := Finset.mem_Icc.1 hmem
        have hih := (ih (p - 2 * m) (by omega)).2
        have hdvd : 2 * m ∣ p - 2 * m ↔ 2 * m ∣ p := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmp
          rw [Nat.add_sub_cancel_left, Nat.dvd_add_self_left]
        simp only [hdvd] at hih
        exact hle.trans hih
      · simp only [hmem, ↓reduceIte] at hle
        have hlt : p < 2 * m := by
          by_contra hcon
          exact hmem (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have hnd : ¬ 2 * m ∣ p := Nat.not_dvd_of_pos_of_lt hp hlt
        simp only [hnd, ↓reduceIte]
        exact hle

/-- **Even Eilenberg–MacLane spaces: the bound.**  If every `K(ℤ, 2m - 1)` space has the rational
homology of the sphere `S^{2m-1}`, then every `K(ℤ, 2m)` space has rational homology groups of
dimension at most `1` in degrees divisible by `2m` and `0` in all other degrees. -/
theorem evenEMBound_of_oddEM (m : ℕ) (hm : 1 ≤ m) : OddEM (2 * m - 1) → EvenEMBound (2 * m) := by
  intro hodd Z _ hZ p
  have : SimplyConnectedSpace Z := hZ.simplyConnectedSpace (by omega)
  have := hZ.pathConnectedSpace
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 2 := ⟨2 * m - 2, by omega⟩
  have hΩ : IsKZ (2 * m - 1) (Path z₀ z₀) := by
    have h := (hn ▸ hZ : IsKZ (n + 2) Z).loopSpace z₀
    rw [show 2 * m - 1 = n + 1 by omega]
    exact h
  exact finite_finrank_le_of_loop_kz hm z₀ (hodd (Path z₀ z₀) hΩ) p

end StableAdams.OddSphereHomotopyType.Rational
