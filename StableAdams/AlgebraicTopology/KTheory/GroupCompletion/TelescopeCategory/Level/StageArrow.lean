module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LineAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-`k` arrows of the telescope subcategory

* **`levelArr k`**: arrows of `S⁻¹𝒰` with `β = idV n` and `n = N = k` (the level-`k` arrows of `𝒯`);
* **`stageArr k u = (stageF k).morMap u = uMorS u ⊗ id_{(0,k)}`** (`stageF_morMap`), a level-`k`
  arrow (**`stageArr_mem`**) with `α = ctV (valU u)` (`stageArr_alpha`);
* `levelArr_N`, `levelArr_M`, `levelArr_RS`: a level-`k` arrow `f : (m, n) → (M, N)` has `N = n`,
  `M = m`, and `α` supported on `[0, m) × [0, m)`.
-/

noncomputable section

open CategoryTheory Matrix StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- Level-`k` arrows of `𝒯`. -/
def levelArr (k : ℕ) : Set SMor := {f | f.β = idV f.n ∧ f.n = k ∧ f.N = k}

/-- The `k`-th stage on arrows. -/
def stageArr (k : ℕ) (u : UMor) : SMor := sTen (uMorS u) (sId (0, k))

theorem stageF_morMap (k : ℕ) (u : UMor) : (stageF k).morMap u = stageArr k u := rfl

theorem stageArr_mem (k : ℕ) (u : UMor) : stageArr k u ∈ levelArr k := by
  refine ⟨?_, Nat.zero_add k, Nat.zero_add k⟩
  change blk2 0 0 (0 : ℕ → ℕ → ℂ) (idV k) = idV (0 + k)
  rw [blk2_zero_left, Nat.zero_add]

theorem stageArr_alpha (k : ℕ) (u : UMor) : (stageArr k u).α = ctV (valU u.2) := by
  change blk2 u.1 u.1 (ctV (valU u.2)) (idV 0) = _
  exact blk2_zero_right (RS_ctV (valU_supp _)) _ idV_zero_apply

section Unit

variable {k : ℕ} (f : SMor) (hf : f ∈ levelArr k)

theorem levelArr_N (hf : f ∈ levelArr k) : f.N = f.n := hf.2.2.trans hf.2.1.symm

theorem levelArr_M (hf : f ∈ levelArr k) : f.M = f.m := telArr_M_eq f (levelArr_N f hf)

theorem levelArr_RS (hf : f ∈ levelArr k) : RS f.m f.m f.α := by
  have := f.sα; rwa [levelArr_M f hf] at this

end Unit

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
