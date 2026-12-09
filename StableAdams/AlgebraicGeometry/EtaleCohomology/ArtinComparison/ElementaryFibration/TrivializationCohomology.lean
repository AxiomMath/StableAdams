module

public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spaces with a contraction are contractible

* `contractibleSpace_of_contr`: a space with a contraction `c` (`c (0, ·) = w₀`, `c (1, ·) = id`) is
  contractible.
-/

noncomputable section

open CategoryTheory unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- **A space with a contraction to a point is contractible.** -/
theorem contractibleSpace_of_contr {N : Type*} [TopologicalSpace N] (w₀ : N) (c : C(I × N, N))
    (hc0 : ∀ w, c (0, w) = w₀) (hc1 : ∀ w, c (1, w) = w) : ContractibleSpace N := by
  have : Nonempty N := ⟨w₀⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨w₀, ⟨?_⟩⟩
  exact ContinuousMap.Homotopy.symm
    { toFun := c
      continuous_toFun := c.continuous
      map_zero_left := hc0
      map_one_left := hc1 }

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
