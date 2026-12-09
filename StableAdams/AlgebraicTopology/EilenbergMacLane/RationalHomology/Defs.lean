module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Rational homology of Eilenberg–MacLane spaces `K(ℤ, N)`: the statements

For a space `Z : Type` write `HQ Z p = H_p(Sing Z; ℚ)` for its rational singular homology, a
`ℚ`-vector space.  A space `Z` is a **`K(ℤ, N)` space** (`IsKZ N Z`) if it is path connected,
`π_k(Z, z) = 0` for all `k ≥ 1` with `k ≠ N` and all `z`, and `π_N(Z, z) ≃* ℤ` for some `z`
(then for every `z`, `Z` being path connected).

* `OddEM N`: every `K(ℤ, N)` space `Z` has finite dimensional rational homology, of dimension `1`
  in degrees `0` and `N` and `0` in all other degrees (the rational homology of the sphere `S^N`
  for odd `N`).
* `EvenEMBound N`: every `K(ℤ, N)` space `Z` has finite dimensional rational homology, of
  dimension at most `1` in degrees divisible by `N` and `0` in all other degrees (an upper bound
  for the divided power algebra `ℚ[x]`, `|x| = N`, for even `N`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology Topology.Homotopy

namespace StableAdams.OddSphereHomotopyType.Rational

namespace EM

/-- `HQ Z p = H_p(Sing Z; ℚ)`: the `p`-th rational singular homology of the space `Z`, as a
`ℚ`-vector space (Mathlib's simplicial homology of the singular simplicial set of `Z` with
coefficients in the `ℚ`-module `ℚ`). -/
noncomputable abbrev HQ (Z : Type) [TopologicalSpace Z] (p : ℕ) : ModuleCat.{0} ℚ :=
  SSet.homology (TopCat.toSSet.obj (TopCat.of Z)) (ModuleCat.of ℚ ℚ) p

/-- **`K(ℤ, N)` spaces.**  `Z` is a `K(ℤ, N)` space if it is path connected, its homotopy groups
`π_k(Z, z)` vanish for all `k ≥ 1` with `k ≠ N` and all `z : Z`, and `π_N(Z, z) ≃* ℤ` (as groups,
`ℤ` written multiplicatively) for some base point `z` (`N = n + 1` is required to be positive, so
that `π_N` is a group).  Since `Z` is path connected the group isomorphism then holds at every base
point. -/
structure IsKZ (N : ℕ) (Z : Type) [TopologicalSpace Z] : Prop where
  /-- `Z` is path connected. -/
  pathConnectedSpace : PathConnectedSpace Z
  /-- `π_k(Z, z) = 0` for `k ≥ 1`, `k ≠ N`. -/
  subsingleton_pi : ∀ k, 1 ≤ k → k ≠ N → ∀ z : Z, Subsingleton (HomotopyGroup.Pi k Z z)
  /-- `π_N(Z, z) ≃* ℤ` for some base point `z`, where `N = n + 1`. -/
  exists_mulEquiv :
    ∃ (n : ℕ) (_ : N = n + 1) (z : Z), Nonempty (HomotopyGroup.Pi (n + 1) Z z ≃* Multiplicative ℤ)

namespace IsKZ

/-- **Constructor for `K(ℤ, N)` spaces.**  A path connected space with `π_k(Z, z) = 0` for `k ≥ 1`,
`k ≠ N`, at every base point, and `π_N(Z, z) ≃* ℤ` at one base point `z`, is a `K(ℤ, N)` space
(`N ≠ 0` provides the group structure on `π_N`). -/
theorem of_mulEquiv {N : ℕ} [NeZero N] {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z]
    (hpi : ∀ k, 1 ≤ k → k ≠ N → ∀ z : Z, Subsingleton (HomotopyGroup.Pi k Z z)) (z : Z)
    (e : HomotopyGroup.Pi N Z z ≃* Multiplicative ℤ) : IsKZ N Z := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  exact ⟨inferInstance, hpi, n, rfl, z, ⟨e⟩⟩

/-- In a `K(ℤ, n + 1)` space, `π_{n+1}(Z, z) ≃* ℤ` for some base point `z`. -/
theorem exists_mulEquiv_succ {n : ℕ} {Z : Type} [TopologicalSpace Z] (h : IsKZ (n + 1) Z) :
    ∃ z : Z, Nonempty (HomotopyGroup.Pi (n + 1) Z z ≃* Multiplicative ℤ) := by
  obtain ⟨n', hn', z, e⟩ := h.exists_mulEquiv
  obtain rfl : n' = n := by omega
  exact ⟨z, e⟩

/-- In a `K(ℤ, N)` space (`N ≠ 0`), `π_N(Z, z) ≃* ℤ` for some base point `z`. -/
theorem exists_mulEquiv_of_neZero {N : ℕ} [NeZero N] {Z : Type} [TopologicalSpace Z]
    (h : IsKZ N Z) : ∃ z : Z, Nonempty (HomotopyGroup.Pi N Z z ≃* Multiplicative ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  exact h.exists_mulEquiv_succ

end IsKZ

end EM

open EM

/-- **Rational homology of `K(ℤ, N)` for odd `N`** (the statement `OddEM N`): every `K(ℤ, N)` space
`Z : Type` has finite dimensional rational homology groups `H_p(Z; ℚ)`, of dimension `1` for
`p ∈ {0, N}` and `0` for all other `p` (the rational homology of the sphere `S^N`). -/
def OddEM (N : ℕ) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z], IsKZ N Z → ∀ p : ℕ,
    Module.Finite ℚ (HQ Z p) ∧ Module.finrank ℚ (HQ Z p) = if p = 0 ∨ p = N then 1 else 0

/-- **Upper bound for the rational homology of `K(ℤ, N)` for even `N`** (the statement
`EvenEMBound N`): every `K(ℤ, N)` space `Z : Type` has finite dimensional rational homology groups
`H_p(Z; ℚ)`, of dimension at most `1` if `N ∣ p` and `0` otherwise (the true value is `1` if
`N ∣ p`, the additive structure of the divided power algebra on a generator of degree `N`). -/
def EvenEMBound (N : ℕ) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z], IsKZ N Z → ∀ p : ℕ,
    Module.Finite ℚ (HQ Z p) ∧ Module.finrank ℚ (HQ Z p) ≤ if N ∣ p then 1 else 0

end StableAdams.OddSphereHomotopyType.Rational
