module

public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Punctured affine space: complement of the zero section and concatenation restrictions
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0}) (n : ℕ)

lemma isUnit_of_ne_zero_Γ_Spec (K : Type) [Field K] {s : Γ(Spec (.of K), ⊤)} (hs : s ≠ 0) :
    IsUnit s := by
  let e := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  exact (isUnit_map_iff e s).mp (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e e.injective).mpr hs))

end StableAdams.AlgebraicPermutativeCategories
