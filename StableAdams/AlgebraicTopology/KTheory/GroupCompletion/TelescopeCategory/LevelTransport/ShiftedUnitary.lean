module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitary
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.StageArrow
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LineAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transporting a telescope arrow to level `k`

For an arrow `f : (m, n) → (M, N)` of `𝒯` and any `k`, the **shifted unitary**
`shiftV f k = [α | φ|_{[n,N)}] ⊕ idV (k − N)` (block sum after `M` coordinates) has size `M + (k − N)`.

* **`telUnitV_RS`**, **`shiftV_RS`**: support;
* **`shiftV_mul_star`**, **`shiftV_star_mul`**: it is unitary;
* **`shiftUnit f hβ k : U (f.M + (k − f.N))`**, the corresponding unitary (`valU_shiftUnit`);
* **`shiftV_level`**: on a level-`k` arrow (`n = N = k`) the shifted unitary is `α` itself.

For `N ≤ k` the size is `m + (k − n)`, the first coordinate of the level-`k` object reached from `(m, n)` by
`k − n` stabilizations. This is the arrow assignment of the level-`k` transport.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (f : SMor) (hβ : f.β = idV f.n)

include hβ in
theorem telUnitV_RS : RS f.M f.M (telUnitV f) := by
  have hM := telArr_M_split f hβ
  intro k l h
  rcases h with h | h
  · unfold telUnitV
    split_ifs
    · exact rowS f.sα k l h
    · exact rowS f.sφ k _ h
  · exact telUnitV_high f hβ k l h

/-- **The shifted unitary** (value form). -/
def shiftV (k : ℕ) : ℕ → ℕ → ℂ := blk2 f.M f.M (telUnitV f) (idV (k - f.N))

include hβ in
theorem shiftV_RS (k : ℕ) : RS (f.M + (k - f.N)) (f.M + (k - f.N)) (shiftV f k) :=
  RS_blk2 (telUnitV_RS f hβ) (RS_idV _)

theorem mmV_idV_idV (a : ℕ) : mmV a (idV a) (idV a) = idV a := mmV_idV_left (rowS (RS_idV a)) le_rfl

include hβ in
theorem shiftV_mul_star (k : ℕ) :
    mmV (f.M + (k - f.N)) (shiftV f k) (ctV (shiftV f k)) = idV (f.M + (k - f.N)) := by
  unfold shiftV
  rw [ctV_blk2, ctV_idV, mmV_blk2, telUnitV_mul_star f hβ, mmV_idV_idV, ← idV_add_eq_blk2]

include hβ in
theorem shiftV_star_mul (k : ℕ) :
    mmV (f.M + (k - f.N)) (ctV (shiftV f k)) (shiftV f k) = idV (f.M + (k - f.N)) := by
  unfold shiftV
  rw [ctV_blk2, ctV_idV, mmV_blk2, telUnitV_star_mul f hβ, mmV_idV_idV, ← idV_add_eq_blk2]

/-- **The shifted unitary of a telescope arrow**, with `valU = shiftV` (`valU_shiftUnit`). -/
def shiftUnit (k : ℕ) : U (f.M + (k - f.N)) :=
  unitOfVal _ (ctV (shiftV f k)) (RS_ctV (shiftV_RS f hβ k))
    (by rw [ctV_ctV]; exact shiftV_mul_star f hβ k) (by rw [ctV_ctV]; exact shiftV_star_mul f hβ k)

theorem valU_shiftUnit (k : ℕ) : valU (shiftUnit f hβ k) = shiftV f k := by
  unfold shiftUnit; rw [valU_unitOfVal, ctV_ctV]

/-- **On a level-`k` arrow the shifted unitary is `α`.** -/
theorem shiftV_level {k : ℕ} (hf : f ∈ levelArr k) : shiftV f k = f.α := by
  have hN := levelArr_N f hf
  have hM := levelArr_M f hf
  have hlow : telUnitV f = f.α := by
    funext a l
    unfold telUnitV
    split_ifs with hl
    · rfl
    · rw [colS f.sφ a _ (by omega), colS f.sα a l (by omega)]
  unfold shiftV
  rw [hlow, show k - f.N = 0 by rw [hf.2.2]; omega]
  exact blk2_zero_right (by rw [hM]; exact levelArr_RS f hf) _ idV_zero_apply

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
