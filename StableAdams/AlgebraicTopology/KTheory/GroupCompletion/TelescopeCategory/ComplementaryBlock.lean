module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The complementary block of a telescope arrow

For an arrow `f = (α, β, φ) : (m, n) → (M, N)` of `S⁻¹𝒰` lying in `𝒯` (`β = idV n`):

* **`telArr_phi_low`**: `φ` vanishes on the first `n` columns (from `φ β = 0`);
* **`telArr_phiStar_phi`**: `φ* φ = idV N − idV n`, the projector onto the complementary coordinates `[n, N)`
  (from `φ*φ + ββ* = idV N`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (f : SMor) (hβ : f.β = idV f.n)

include hβ in
/-- **`φ` vanishes on the first `n` columns.** -/
theorem telArr_phi_low (k l : ℕ) (hl : l < f.n) : f.φ k l = 0 := by
  have hnN := telArr_n_le f hβ
  have h := congrFun (congrFun f.e6 k) l
  rw [hβ] at h
  simp only [mmV, idV, Pi.zero_apply, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single l] at h
  · rwa [ite_eq_left ⟨rfl, hl⟩] at h
  · intro s _ hs; rw [ite_eq_right (fun e => hs e.1)]
  · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'

include hβ in
/-- **`φ*φ` is the projector onto `[n, N)`.** -/
theorem telArr_phiStar_phi : mmV f.M (ctV f.φ) f.φ = idV f.N - idV f.n := by
  have e3 := f.e3
  rw [hβ, ctV_idV, mmV_idV_left (rowS (RS_idV f.n)) le_rfl] at e3
  rw [← e3]; abel

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
