module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A Kan fibration whose fibre inclusion is weak has trivial higher groups at the base point

For a Kan fibration `p : E ⟶ B` between Kan complexes and a vertex `e` of `E`, if the inclusion of the
fibre `F = p⁻¹(p e)` into `E` is a weak equivalence (`KanW`), then every homotopy group
`π_{n+1}(B, p e)` is trivial (`pi_succ_trivial_of_fibre_kanW`): with the long exact sequence,
`∂ x` dies in `π_n E`, so `∂ x = 1`; then `x = p_* z` and `z` comes from the fibre, so `p_* z = 1`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FibreLES

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

universe u

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [KanComplex E] (e : E _⦋0⦌)

/-- Injectivity of `ι_*` on `π_n` of the fibre, for every `n`, from `KanW ι`. -/
lemma injective_mapπ_ι (hw : KanW (fibre p (p.app _ e)).ι) (n : ℕ) :
    Function.Injective (KanCx.mapπ (n := n) (fibre p (p.app _ e)).ι
      (rfl : (fibre p (p.app _ e)).ι.app _ (fibreBase p e) = e)) := by
  cases n with
  | zero =>
    exact ((Milnor.bijective_mapπ_zero_iff (fibre p (p.app _ e)).ι rfl).2 hw.1).1
  | succ k => exact (hw.2 k (fibreBase p e)).1

/-- Surjectivity of `ι_*` on `π_n` of the fibre, for every `n`, from `KanW ι`. -/
lemma surjective_mapπ_ι (hw : KanW (fibre p (p.app _ e)).ι) (n : ℕ) :
    Function.Surjective (KanCx.mapπ (n := n) (fibre p (p.app _ e)).ι
      (rfl : (fibre p (p.app _ e)).ι.app _ (fibreBase p e) = e)) := by
  cases n with
  | zero =>
    exact ((Milnor.bijective_mapπ_zero_iff (fibre p (p.app _ e)).ι rfl).2 hw.1).2
  | succ k => exact (hw.2 k (fibreBase p e)).2

/-- **Trivial higher groups of the base.** If the fibre inclusion of the Kan fibration `p` at `e` is a
weak equivalence, then `π_{n+1}(B, p e)` is trivial for every `n`. -/
theorem pi_succ_trivial_of_fibre_kanW [KanComplex B] (hw : KanW (fibre p (p.app _ e)).ι) (n : ℕ)
    (x : KanCx.π B (n + 1) (p.app _ e)) : x = 1 := by
  have h1 : KanCx.mapπ (fibre p (p.app _ e)).ι rfl (connecting p e n x) = 1 :=
    (mapπ_ι_eq_one_iff (connecting p e n x)).2 ⟨x, rfl⟩
  have h2 : KanCx.mapπ (n := n) (fibre p (p.app _ e)).ι
      (rfl : (fibre p (p.app _ e)).ι.app _ (fibreBase p e) = e) 1 = 1 := by
    rw [KanCx.mapπ_one]
  have h3 : connecting p e n x = 1 := injective_mapπ_ι p e hw n (h1.trans h2.symm)
  obtain ⟨z, rfl⟩ := (connecting_eq_one_iff x).1 h3
  obtain ⟨y, rfl⟩ := surjective_mapπ_ι p e hw (n + 1) z
  exact (mapπ_p_eq_one_iff _).2 ⟨y, rfl⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.FibreLES
