module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ArrowUnitary
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ComplementaryBlock
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composition law for the unitary of telescope arrows

For composable arrows `f : (m, n) → (M, N)` and `g : (M, N) → (M', N')` of `𝒯`:

* **`sComp_beta`**: the composite lies in `𝒯`;
* **`telUnitV_comp`**: `telUnitV (g ∘ f) = telUnitV g · (telUnitV f ⊕ idV (N' − N))`, a product of size
  `M' = M + (N' − N)`. In words, the block unitary of the composite is the block unitary of `g` after the block
  unitary of `f` extended by the identity on the new complementary coordinates `[N, N')`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (f g : SMor) (h : (f.M, f.N) = (g.m, g.n)) (hf : f.β = idV f.n) (hg : g.β = idV g.n)

include h hf hg in
theorem sComp_beta : (sComp f g h).β = idV (sComp f g h).n := by
  change mmV g.n g.β f.β = idV f.n
  have hN : f.N = g.n := congrArg Prod.snd h
  have hz : ∀ k l, g.n ≤ k → f.β k l = 0 := fun k l hk => rowS f.sβ k l (by omega)
  rw [hg, mmV_idV_left hz le_rfl, hf]

include h hf hg in
/-- **The block unitary of a composite.** -/
theorem telUnitV_comp :
    telUnitV (sComp f g h) = mmV g.M (telUnitV g) (blk2 g.m g.m (telUnitV f) (idV (g.N - g.n))) := by
  have hM : f.M = g.m := congrArg Prod.fst h
  have hN : f.N = g.n := congrArg Prod.snd h
  have hfM := telArr_M_split f hf
  have hgM := telArr_M_split g hg
  have hfn := telArr_n_le f hf
  have hgn := telArr_n_le g hg
  have hβc := sComp_beta f g h hf hg
  funext i j
  rw [mmV_entry, hgM, Finset.sum_range_add]
  have s1 : ∀ s ∈ Finset.range g.m, telUnitV g i s * blk2 g.m g.m (telUnitV f) (idV (g.N - g.n)) s j =
      g.α i s * (if j < g.m then telUnitV f s j else 0) := fun s hs => by
    have := Finset.mem_range.1 hs
    simp only [telUnitV, blk2, ite_eq_left this]
  have s2 : ∀ t ∈ Finset.range (g.N - g.n), telUnitV g i (g.m + t) *
      blk2 g.m g.m (telUnitV f) (idV (g.N - g.n)) (g.m + t) j =
      g.φ i (t + g.n) * (if j < g.m then 0 else idV (g.N - g.n) t (j - g.m)) := fun t _ => by
    simp only [telUnitV, blk2, ite_eq_right (show ¬ g.m + t < g.m by omega)]
    rw [show g.m + t - g.m + g.n = t + g.n by omega, show g.m + t - g.m = t by omega]
  rw [Finset.sum_congr rfl s1, Finset.sum_congr rfl s2]
  have hX : ∀ a c, (mmV g.n (mmV g.m g.α f.φ) (ctV g.β)) a c = mmV g.m g.α f.φ a c := by
    intro a c
    rw [hg, ctV_idV, mmV_idV_right (fun k l hl => by
      simp only [mmV]
      exact Finset.sum_eq_zero fun s _ => by rw [colS f.sφ s l (by omega), mul_zero]) le_rfl]
  by_cases hj : j < g.m
  · simp only [hj, ite_true, ite_true, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hjm : j < f.m
    · change (if j < f.m then (mmV g.m g.α f.α) i j else _) = _
      rw [ite_eq_left hjm]
      simp only [mmV]
      exact Finset.sum_congr rfl fun s _ => by simp only [telUnitV, ite_eq_left hjm]
    · change (if j < f.m then _ else (mmV g.n (mmV g.m g.α f.φ) (ctV g.β) + g.φ) i (j - f.m + f.n)) = _
      rw [ite_eq_right hjm]
      simp only [Pi.add_apply]
      rw [hX, telArr_phi_low g hg i _ (by omega), add_zero]
      simp only [mmV]
      exact Finset.sum_congr rfl fun s _ => by simp only [telUnitV, ite_eq_right hjm]
  · simp only [hj, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hjM : j < g.m + (g.N - g.n)
    · rw [Finset.sum_eq_single (j - g.m)]
      · have hid : idV (g.N - g.n) (j - g.m) (j - g.m) = 1 := by
          unfold idV; exact ite_eq_left ⟨rfl, by omega⟩
        rw [hid, mul_one]
        change (if j < f.m then _ else (mmV g.n (mmV g.m g.α f.φ) (ctV g.β) + g.φ) i (j - f.m + f.n)) = _
        rw [ite_eq_right (by omega)]
        simp only [Pi.add_apply]
        rw [hX]
        have hz : mmV g.m g.α f.φ i (j - f.m + f.n) = 0 := by
          simp only [mmV]
          exact Finset.sum_eq_zero fun s _ => by rw [colS f.sφ s _ (by omega), mul_zero]
        rw [hz, zero_add, show j - f.m + f.n = j - g.m + g.n by omega]
      · intro t _ ht
        have h0 : idV (g.N - g.n) t (j - g.m) = 0 := by
          simp only [idV]; exact ite_eq_right (fun e => ht e.1)
        rw [h0, mul_zero]
      · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
    · rw [Finset.sum_eq_zero fun t ht => by
        have h0 : idV (g.N - g.n) t (j - g.m) = 0 := by
          simp only [idV]
          exact ite_eq_right (fun e => by have := Finset.mem_range.1 ht; omega)
        rw [h0, mul_zero]]
      exact telUnitV_high (sComp f g h) hβc i j (by change g.M ≤ j; omega)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
