module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MatchingFiberRetract
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.UniformBound
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Growth of the connectivity of the normalized pieces: every level

Assembles the ingredients below into the growth statement for every level.

Ingredients (all proved, no hypotheses beyond those displayed):

* `GrowthGen.homologyMap_totMap_eq_zero_of_stair` (idempotent staircase lemma for first-quadrant
  bicomplexes, any commutative ring);
* `GrowthGen.homologyMap_εC_eq_zero` (**multi-factor cross effects**, any commutative ring): for
  `E = ∏ᵢ Nᵢ` and a passive simplicial set `C`, the joint cross-effect projection of the
  coordinates `S` on the chains of `U E × C` is zero on `H_k` for `k < Σ_{i ∈ S} (bᵢ + 1)` when each
  `Nᵢ` (`i ∈ S`) is acyclic in degrees `≤ bᵢ` (Eilenberg–Zilber + Eilenberg minimal models +
  staircase, by induction on `S`);
* `GrowthGen.Qc_vanishing_of_bounds` (the joint kernel of coordinate restrictions on
  `R[U (∏ᵢ Nᵢ)]` splits into `kerS` of the free coordinates and multi-factor cross effects);
* `GrowthGen.Θiso` (**dual Dold–Kan coordinates** of the affine resolution:
  `M m ≅ ∏_{τ : [m] ↠ [k]} N^k`, codegeneracies acting by reindexing, `Θ_s`);
* `GrowthGen.ξN_ρN` (`N^{m+2}` is a retract of the joint kernel in these coordinates);
* `GrowthGen.le_sum_k_of_cover` (a family of surjections whose jumps cover `[m+1]` has
  `Σ k_τ ≥ m + 1`), and `kerS_vanishing_plus_two` (characteristic zero).

**Main result** (`[Field F] [CharZero F]`, `ℚ ↠ F`):

* **`normalizedGrowth_all`**: for every pointed `X` with reduced `F`-homology vanishing in degrees
  `≤ c` (`c ≥ 1`) and every `m`, `H_k(N^{m+1}) = 0` for `k ≤ c + 2(m+1)`.
-/

open CategoryTheory Simplicial AlgebraicTopology

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

/-- The numerical estimate for the surviving cross effects. -/
lemma growth_numeric {n c k : ℕ} (hc : 1 ≤ c) (hk : k ≤ c + 2 * (n + 1 + 1))
    (S : Finset (Surj (n + 1))) (hS : 2 ≤ S.card) (hD : ∀ j, ¬ S ⊆ Dset j) :
    k < ∑ τ ∈ S, (c + 2 * τ.k + 1) := by
  have hcov := le_sum_k_of_cover S hD
  have e : ∑ τ ∈ S, (c + 2 * τ.k + 1) = S.card * (c + 1) + 2 * ∑ τ ∈ S, τ.k := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hm : 2 * (c + 1) ≤ S.card * (c + 1) := Nat.mul_le_mul_right _ hS
  omega

/-- **The growth bound at every level** (characteristic zero, `ℚ ↠ F`): if the reduced
`F`-homology of `X` vanishes in degrees `≤ c` (`c ≥ 1`), then the matching fibre `N^{m+1}` of the
affine resolution has `H_k(N^{m+1}) = 0` for every `k ≤ c + 2(m+1)`, for every `m`. -/
theorem normalizedGrowth_all {F : Type u} [Field F] [CharZero F]
    (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c) (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k)) :
    ∀ m k, k ≤ c + 2 * (m + 1) →
      Subsingleton ((moore (normS (Lres (R := F) X x₀) m)).homology k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | n
  · exact normalizedGrowth_zero hF X x₀ c hc hX
  · have hNk : ∀ τ : Surj (n + 1), ∀ k ≤ c + 2 * τ.k,
        Subsingleton ((moore (Nk (R := F) X x₀ τ.k)).homology k) := by
      intro τ
      have hτ := τ.k_le
      generalize τ.k = t at hτ ⊢
      rcases t with _ | t
      · intro k hk
        exact normalized_zero_vanishing x₀ hX k (by omega)
      · intro k hk
        exact ih t (by omega) k (by omega)
    intro k hk
    have hQ := Qc_vanishing_of_bounds (Nfam (R := F) X x₀ n) Dset (fun τ => c + 2 * τ.k) hNk k
      (fun τ hτ => by
        obtain rfl := eq_idS_of_forall_not_mem τ hτ
        exact kerS_vanishing_plus_two hF (by omega : 1 ≤ c + 2 * (n + 1)) (ih n (by omega)) k
          (by omega))
      (fun S hS hD => growth_numeric hc hk S hS hD)
    exact subsingleton_homology_of_retract (ξN X x₀ n) (ρN X x₀ n) (ξN_ρN X x₀ n) k hQ

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
