module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.AdamsOperation
public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.EulerianIdempotent
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weight decomposition of `H_m(U G)` over a field of characteristic zero

Let `R` be a field of characteristic zero and `G` a simplicial `R`-module with `H_k(N G) = 0` for
`k ≤ c`. For `m < n₀ (c + 1)` the Adams operations `ψ^j` on `H_m(U G; R)` are multiplicative and
polynomial of degree `< n₀` (`psiEnd_mul`, `psiEnd_newton`), so the Eulerian components
`weightQ G m n₀ w` (`w < n₀`) are orthogonal idempotents summing to the identity with
`H_m(ψ^j) = Σ_{w < n₀} j^w • weightQ G m n₀ w` and `H_m(ψ^j) ∘ weightQ w = j^w • weightQ w`:
`H_m(U G; R)` is the direct sum of the weight spaces of weights `w` with `w (c + 1) ≤ m`.
-/

open CategoryTheory Finset

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights

open StableAdams.ArithmeticFractureSquare.SimplicialModel SSet StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable {R : Type u} [Field R] [CharZero R] (G : SimplicialObject (ModuleCat.{u} R))

/-- `H_m(ψ^j)` as an endomorphism of the `R`-module `H_m(U G; R)`. -/
abbrev psiEnd (m j : ℕ) :
    Module.End R (((U G).chainComplex (ModuleCat.of R R)).homology m) :=
  (hpsi G m j).hom

/-- The Newton coefficients `Δ^k H_m(ψ^•)(0)` as endomorphisms. -/
abbrev newtonEnd (m k : ℕ) :
    Module.End R (((U G).chainComplex (ModuleCat.of R R)).homology m) :=
  ((fwdDiff 1)^[k] (hpsi G m) 0).hom

/-- **The weight components** `Q_w` of `H_m(U G; R)` (relative to the degree bound `n₀`). -/
def weightQ (m n₀ w : ℕ) : Module.End R (((U G).chainComplex (ModuleCat.of R R)).homology m) :=
  eulerQ (R := R) n₀ (newtonEnd G m) w

omit [CharZero R] in
lemma psiEnd_mul (m j l : ℕ) : psiEnd G m j * psiEnd G m l = psiEnd G m (j * l) := by
  change (hpsi G m l ≫ hpsi G m j).hom = _
  rw [hpsi_comp, mul_comm]

omit [CharZero R] in
lemma psiEnd_one (m : ℕ) : psiEnd G m 1 = 1 := by
  change (hpsi G m 1).hom = _
  rw [hpsi_one]
  rfl

section Decomp

variable {c : ℕ} (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) {m n₀ : ℕ}
  (hm : m < n₀ * (c + 1))
include hG hm

omit [CharZero R] in
lemma psiEnd_newton (j : ℕ) :
    psiEnd G m j = ∑ k ∈ range n₀, (j.choose k) • newtonEnd G m k := by
  change (hpsi G m j).hom = _
  rw [hpsi_eq_sum_choose G c hG m n₀ hm j, ModuleCat.hom_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ModuleCat.hom_nsmul]

/-- **`H_m(ψ^j) = Σ_{w < n₀} j^w • Q_w`.** -/
theorem psiEnd_eq_sum_weightQ (j : ℕ) :
    psiEnd G m j = ∑ w ∈ range n₀, ((j : R) ^ w) • weightQ G m n₀ w :=
  eq_sum_pow_smul_eulerQ (R := R) n₀ _ _ (psiEnd_newton G hG hm) j

/-- **The weight components are orthogonal idempotents.** -/
theorem weightQ_mul_weightQ (w v : ℕ) (hw : w < n₀) (hv : v < n₀) :
    weightQ G m n₀ w * weightQ G m n₀ v = if v = w then weightQ G m n₀ w else 0 :=
  eulerQ_mul_eulerQ (R := R) n₀ _ _ (psiEnd_newton G hG hm) (psiEnd_mul G m) w v hw hv

/-- **The weight components sum to the identity.** -/
theorem sum_weightQ : ∑ w ∈ range n₀, weightQ G m n₀ w = 1 :=
  sum_eulerQ (R := R) n₀ _ _ (psiEnd_newton G hG hm) (psiEnd_one G m)

omit hm in
/-- **The stable range**: for `m < 2 (c + 1)`, `H_m(ψ^j) = Q_0 + j • Q_1`. -/
theorem psiEnd_stable (hm2 : m < 2 * (c + 1)) (j : ℕ) :
    psiEnd G m j = weightQ G m 2 0 + (j : R) • weightQ G m 2 1 := by
  rw [psiEnd_eq_sum_weightQ G hG hm2 j]
  simp [Finset.sum_range_succ]

/-- In positive degrees the weight-`0` component vanishes: `Q_0 = H_m(ψ^0) = 0`. -/
theorem weightQ_zero (hm0 : 0 < m) : weightQ G m n₀ 0 = 0 := by
  have h := psiEnd_eq_sum_weightQ G hG hm 0
  have h0 : psiEnd G m 0 = 0 := by
    change (hpsi G m 0).hom = 0
    rw [hpsi_zero_eq_zero G m hm0]
    rfl
  rw [h0] at h
  obtain ⟨n, rfl⟩ : ∃ n, n₀ = n + 1 := ⟨n₀ - 1, by
    rcases Nat.eq_zero_or_pos n₀ with h' | h'
    · subst h'; simp at hm
    · omega⟩
  rw [Finset.sum_range_succ'] at h
  simpa using h.symm

omit hm in
/-- **The stable range: `ψ^j = j` on `H_m(U G)` for `0 < m < 2 (c + 1)`.** -/
theorem psiEnd_stable_eq_smul (hm0 : 0 < m) (hm2 : m < 2 * (c + 1)) (j : ℕ) :
    psiEnd G m j = (j : R) • 1 := by
  have h1 := psiEnd_stable G hG hm2 1
  rw [psiEnd_one, weightQ_zero G hG hm2 hm0, zero_add, Nat.cast_one, one_smul] at h1
  rw [psiEnd_stable G hG hm2 j, weightQ_zero G hG hm2 hm0, zero_add, ← h1]

end Decomp

/-! ### Naturality -/

section Naturality

variable {G} {G' : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ G')

omit [CharZero R] in
lemma mulS_naturality (j : ℕ) : mulS G j ≫ f = f ≫ mulS G' j := by
  ext p x : 3
  change (f.app p).hom (j • x) = j • (f.app p).hom x
  exact map_nsmul _ _ _

end Naturality

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights
