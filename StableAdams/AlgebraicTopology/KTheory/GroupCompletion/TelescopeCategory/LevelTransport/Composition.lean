module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.ShiftedUnitary
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitaryComposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the level transport

For composable arrows `f : (m, n) → (M, N)`, `g : (M, N) → (M', N')` of `𝒯` and any target level `k ≥ N'`:

* **`shiftV_comp`**: `shiftV (g ∘ f) k = shiftV g k · shiftV f k` (product of size `M' + (k − N')`).

Together with `shiftV_level` (on level-`k` arrows the transport is `α`), this is the arrow part of the
functor from the part of `𝒯` below level `k` to level `k ≅ 𝒰`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (f g : SMor) (h : (f.M, f.N) = (g.m, g.n)) (hf : f.β = idV f.n) (hg : g.β = idV g.n)

include h hf hg in
/-- **The level transport is multiplicative.** -/
theorem shiftV_comp {k : ℕ} (hk : g.N ≤ k) :
    shiftV (sComp f g h) k = mmV (g.M + (k - g.N)) (shiftV g k) (shiftV f k) := by
  have hM : f.M = g.m := congrArg Prod.fst h
  have hN : f.N = g.n := congrArg Prod.snd h
  have hgn := telArr_n_le g hg
  have hgM := telArr_M_split g hg
  have hd : k - f.N = (g.N - g.n) + (k - g.N) := by omega
  have e1 : blk2 f.M f.M (telUnitV f) (idV (k - f.N)) =
      blk2 g.M g.M (blk2 g.m g.m (telUnitV f) (idV (g.N - g.n))) (idV (k - g.N)) := by
    rw [hd, idV_add_eq_blk2, hgM, hM, blk2_assoc]
  unfold shiftV
  change blk2 g.M g.M (telUnitV (sComp f g h)) (idV (k - g.N)) = _
  rw [telUnitV_comp f g h hf hg, e1, mmV_blk2, mmV_idV_idV]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
