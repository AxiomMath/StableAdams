module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.FirstCodegeneracy
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the normalized cosimplicial pieces of the affine resolution

Let `R` be a commutative ring (a field of characteristic zero with `ℚ ↠ R` where stated),
`(X, x₀)` a pointed simplicial set, `Z = resolution (simplicialMonad R) X` (`Z^n = A_R^{n+1} X`) and
`L = linearStructure R X x₀` its linear structure (levels `M n = KMod R (A_R^n X)`, translated at
the iterated basepoint `η^n(x₀)`). The *matching fibre* `N^{m+1}` is the simplicial submodule
`normS L m = ⋂ᵢ ker sⁱ ⊆ M (m+1)`; its underlying simplicial set is the fibre over the basepoint
of the categorical matching map
`Z^{m+1} ⟶ matchF reedy Z ⦋m+1⦌ = matchObj Z (m+1)` (the map in the Tot-tower fibre square).

**Connectivity hypothesis (homological form).** `X` is `c`-connected in the form
`hX : ∀ k ≤ c, Subsingleton ((moore (V R X)).homology k)`: the reduced `R`-homology of `X`
(Moore homology of the augmentation ideal `V X = ker (R[X] → R)`) vanishes in degrees `≤ c`. This is
the form used by the stable-range theorems; deriving it from `π_k(X) = 0`
needs the Hurewicz input `PiToHomologyConnectivity`, which is not assumed here.

Main results (namespace `StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized`):

* `normalized_zero_vanishing`: `N^0 = M 0 ≅ V X` has `H_k = 0` for `k ≤ c`;
* `kerCodeg_vanishing_plus_two` (`ℚ`, `c ≥ 1`): `H_k(ker s⁰) = 0` for `k ≤ c + 2`;
* **`normalized_vanishing_plus_two`** (`ℚ`, `c ≥ 1`): `H_k(N^{m+1}) = 0` for `k ≤ c + 2`, every `m`;
* `normalizedGrowth_zero` (`ℚ`, `c ≥ 1`): the case `m = 0` in the form `k ≤ c + 2(m+1)`.

Route: `N^{m+1}` is a natural linear retract (dual Dold–Kan projection, `Normalized.normProj`) of
`ker s⁰`, and `ker s⁰ ≅ kerS (V (A_R^m X))` (`kerCodegIso`) where `V (A_R^m X)` is again
`c`-acyclic (`moore_V_pw_vanishing`); then `kerS_vanishing_plus_two`.

The growth bound `H_k(N^{m+1}) = 0` for `k ≤ c + 2(m+1)` and every `m` is `normalizedGrowth_all`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKRational

/-! ### Level zero -/

section Zero

variable {R : Type u} [CommRing R]

/-- **`N^0 = Z^0`**: the level-zero module `M 0 = KMod R X ≅ V X` is `c`-acyclic. -/
theorem normalized_zero_vanishing {X : SSet.{u}} (x₀ : X _⦋0⦌) {c : ℕ}
    (hX : ∀ k ≤ c, Subsingleton ((moore (V R X)).homology k)) :
    ∀ k ≤ c, Subsingleton ((moore ((Lres (R := R) X x₀).M 0)).homology k) := fun k hk =>
  subsingleton_homology_of_iso (kmodIso R X) k (hX k hk)

end Zero

/-! ### Characteristic zero: `N^{m+1}` is `(c+2)`-acyclic -/

section CharZero

variable {R : Type u} [Field R] [CharZero R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- `ker s⁰ ≅ kerS (V (A^m X))` is `(c+2)`-acyclic (`c ≥ 1`, characteristic zero). -/
theorem kerCodeg_vanishing_plus_two {X : SSet.{u}} (x₀ : X _⦋0⦌) {c : ℕ} (hc : 1 ≤ c)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V R X)).homology k)) (m : ℕ) :
    ∀ k ≤ c + 2, Subsingleton ((moore (kerCodeg (R := R) X x₀ m)).homology k) := fun k hk =>
  subsingleton_homology_of_iso (kerCodegIso m) k
    (kerS_vanishing_plus_two hR hc (moore_V_pw_vanishing hR x₀ hX m) k hk)

/-- **`N^{m+1}` is `(c+2)`-acyclic** (`c ≥ 1`, `R ≅ ℚ`): if the reduced `R`-homology of `X`
vanishes in degrees `≤ c`, then the matching fibre `N^{m+1}` of the affine resolution has
`H_k(N^{m+1}) = 0` for every `k ≤ c + 2` and every `m`. -/
theorem normalized_vanishing_plus_two {X : SSet.{u}} (x₀ : X _⦋0⦌) {c : ℕ} (hc : 1 ≤ c)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V R X)).homology k)) (m : ℕ) :
    ∀ k ≤ c + 2, Subsingleton ((moore (normS (Lres (R := R) X x₀) m)).homology k) :=
  fun k hk => subsingleton_homology_normS_of _ m (normToKerCodeg X x₀ m) (kerι _)
    (normToKerCodeg_comp X x₀ m) k (kerCodeg_vanishing_plus_two hR x₀ hc hX m k hk)

end CharZero

/-! ### The growth statement for `m = 0` -/

variable (R : Type u) [CommRing R]

/-- The growth bound `H_k(N^{m+1}) = 0` for `k ≤ c + 2(m+1)` at `m = 0` (characteristic zero). -/
theorem normalizedGrowth_zero {F : Type u} [Field F] [CharZero F]
    (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c) (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
    (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k)) :
    ∀ k, k ≤ c + 2 * (0 + 1) →
      Subsingleton ((moore (normS (Lres (R := F) X x₀) 0)).homology k) :=
  normalized_vanishing_plus_two hF x₀ hc hX 0

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
