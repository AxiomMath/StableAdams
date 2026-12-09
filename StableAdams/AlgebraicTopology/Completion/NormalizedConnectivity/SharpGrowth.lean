module

public import StableAdams.AlgebraicTopology.SimplexCategory.Surjection
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyDegreeThree
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.StableRange.MiddleRangeCharZero
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.UniformBound
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MatchingFiberRetract
public import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.HigherStageInjective
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.RelativeConnectivity
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sharp growth of the normalized pieces of the affine resolution

For `F` a field of characteristic zero with `ℚ ↠ F` and a pointed simplicial set `X` whose reduced
`F`-homology vanishes in degrees `≤ c`:

* `normalized_vanishing_stable`: every matching fibre `N^{m+1}` has `H_k = 0` for `k ≤ 2c + 1`
  (it is a retract of `kerS (V (A^m X))`, and the characteristic-zero stable range of `stableRange_charZero` applies to the `c`-acyclic `V (A^m X)`);
* **`normalizedGrowth_sharp`**: `H_k(N^{m+1}) = 0` for `k ≤ (m+1)(c+1) + c`, i.e. `N^{m+1}` is
  acyclic below `(m+2)(c+1)`. This sharpens `normalizedGrowth_all` (`k ≤ c + 2(m+1)`); the
  induction is the same (dual Dold–Kan coordinates, multi-factor cross effects), with the
  characteristic-zero stable range `2g + 1` for `kerS` of a `g`-acyclic module in place of `g + 2`.
-/

open CategoryTheory Simplicial AlgebraicTopology

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

variable {F : Type u} [Field F] [CharZero F] (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c)
include hF

/-- **Every matching fibre is `(2c+1)`-acyclic** (characteristic zero). -/
theorem normalized_vanishing_stable {X : SSet.{u}} (x₀ : X _⦋0⦌) {c : ℕ}
    (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k)) (m : ℕ) :
    ∀ k ≤ 2 * c + 1, Subsingleton ((moore (normS (Lres (R := F) X x₀) m)).homology k) :=
  fun k hk => subsingleton_homology_normS_of _ m (normToKerCodeg X x₀ m) (kerι _)
    (normToKerCodeg_comp X x₀ m) k (subsingleton_homology_of_iso (kerCodegIso m) k
      ((stableRange_charZero hF c _ (moore_V_pw_vanishing hF x₀ hX m)).2 k hk))

omit [CharZero F] hF in
/-- The numerical estimate for the surviving cross effects (sharp bounds). -/
lemma growth_numeric_sharp {n c k : ℕ} (hk : k ≤ (n + 2) * (c + 1) + c)
    (S : Finset (Surj (n + 1))) (hS : 2 ≤ S.card) (hD : ∀ j, ¬ S ⊆ Dset j) :
    k < ∑ τ ∈ S, (τ.k * (c + 1) + c + 1) := by
  have hcov := le_sum_k_of_cover S hD
  have e : ∑ τ ∈ S, (τ.k * (c + 1) + c + 1) = (c + 1) * (S.card + ∑ τ ∈ S, τ.k) := by
    rw [mul_add, Finset.mul_sum, mul_comm (c + 1) S.card, ← smul_eq_mul S.card,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [e]
  have h3 : (c + 1) * (n + 3) ≤ (c + 1) * (S.card + ∑ τ ∈ S, τ.k) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **The sharp growth of the matching fibres** (characteristic zero, `ℚ ↠ F`): if the reduced
`F`-homology of `X` vanishes in degrees `≤ c`, then `H_k(N^{m+1}) = 0` for every
`k ≤ (m+1)(c+1) + c`, for every `m`. -/
theorem normalizedGrowth_sharp (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k)) :
    ∀ m k, k ≤ (m + 1) * (c + 1) + c →
      Subsingleton ((moore (normS (Lres (R := F) X x₀) m)).homology k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | n
  · intro k hk
    exact normalized_vanishing_stable hF x₀ hX 0 k (by omega)
  · have hNk : ∀ τ : Surj (n + 1), ∀ k ≤ τ.k * (c + 1) + c,
        Subsingleton ((moore (Nk (R := F) X x₀ τ.k)).homology k) := by
      intro τ
      have hτ := τ.k_le
      generalize τ.k = t at hτ ⊢
      rcases t with _ | t
      · intro k hk
        exact normalized_zero_vanishing x₀ hX k (by omega)
      · intro k hk
        exact ih t (by omega) k hk
    intro k hk
    have hQ := Qc_vanishing_of_bounds (Nfam (R := F) X x₀ n) Dset (fun τ => τ.k * (c + 1) + c)
      hNk k
      (fun τ hτ => by
        obtain rfl := eq_idS_of_forall_not_mem τ hτ
        refine (stableRange_charZero hF ((n + 1) * (c + 1) + c) _ (ih n (by omega))).2 k ?_
        nlinarith)
      (fun S hS hD => growth_numeric_sharp hk S hS hD)
    exact subsingleton_homology_of_retract (ξN X x₀ n) (ρN X x₀ n) (ξN_ρN X x₀ n) k hQ

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

/-! ### Consequences for the `Qu`-resolution -/

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open CategoryTheory Limits Opposite HomotopicalAlgebra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
 StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

section Qu

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌) {c : ℕ}
  (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k))
include y₀ hY

/-- **`H_a(U (relMod N^{t+2} t); M) = 0` for `1 ≤ a ≤ (t+3)c + 1`** (sharp growth). -/
theorem subsingleton_homology_relMod_sharp_Qu (t : ℕ) (M : ModuleCat.{u} Qu.{u}) (a : ℕ)
    (ha1 : 1 ≤ a) (ha : a ≤ (t + 3) * c + 1) :
    Subsingleton (((UM (relMod (normS (LQ Y y₀) (t + 1)) t)).chainComplex M).homology a) :=
  subsingleton_homology_U _ ((t + 3) * c + 1) (fun k hk => subsingleton_moore_relMod _ t k
    (fun j hj => normalizedGrowth_sharp Qu_surj Y y₀ c hY (t + 1) j (by nlinarith))) M a ha1 ha

end Qu

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
