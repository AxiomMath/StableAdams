module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Level.UnitaryOfArrow
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.ComplementaryBlock
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary of an arbitrary telescope arrow

For an arrow `f = (α, β, φ) : (m, n) → (M, N)` of `𝒯` (`β = idV n`), put
`telUnitV f k l = α k l` for `l < m` and `= φ k (l − m + n)` otherwise: the block matrix `[α | φ|_{[n,N)}]`.

* **`telArr_M_split`**: `M = m + (N − n)`;
* **`telUnitV_high`**: it is supported on `[0, M)²`;
* **`telUnitV_mul_star`**: `A A* = idV M`; **`telUnitV_star_mul`**: `A* A = idV M`.

So every arrow of `𝒯` determines a unitary of size `M`. This is the matrix used to transport arrows of `𝒯` to a
single level by stabilization.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The unitary `[α | φ|_{[n,N)}]` of a telescope arrow** (value form). -/
def telUnitV (f : SMor) : ℕ → ℕ → ℂ := fun k l => if l < f.m then f.α k l else f.φ k (l - f.m + f.n)

variable (f : SMor) (hβ : f.β = idV f.n)

include hβ in
theorem telArr_M_split : f.M = f.m + (f.N - f.n) := by
  have := f.hrank; have := telArr_n_le f hβ; omega

include hβ in
theorem telUnitV_high (k l : ℕ) (hl : f.M ≤ l) : telUnitV f k l = 0 := by
  have hM := telArr_M_split f hβ
  unfold telUnitV
  rw [ite_eq_right (by omega)]
  exact colS f.sφ k _ (by omega)

include hβ in
/-- **`A A* = idV M`.** -/
theorem telUnitV_mul_star : mmV f.M (telUnitV f) (ctV (telUnitV f)) = idV f.M := by
  have hM := telArr_M_split f hβ
  have hnN := telArr_n_le f hβ
  funext i j
  have e4 := congrFun (congrFun f.e4 i) j
  simp only [Pi.add_apply, mmV, ctV] at e4
  have hN : f.N = f.n + (f.N - f.n) := by omega
  rw [hN, Finset.sum_range_add] at e4
  have hz : ∑ s ∈ Finset.range f.n, f.φ i s * star (f.φ j s) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [telArr_phi_low f hβ i s (Finset.mem_range.1 hs), zero_mul]
  rw [hz, zero_add] at e4
  simp only [mmV, ctV]
  rw [hM, Finset.sum_range_add]
  have h1 : ∑ l ∈ Finset.range f.m, telUnitV f i l * star (telUnitV f j l) =
      ∑ l ∈ Finset.range f.m, f.α i l * star (f.α j l) :=
    Finset.sum_congr rfl fun l hl => by
      have := Finset.mem_range.1 hl
      simp only [telUnitV, ite_eq_left this]
  have h2 : ∑ t ∈ Finset.range (f.N - f.n), telUnitV f i (f.m + t) * star (telUnitV f j (f.m + t)) =
      ∑ t ∈ Finset.range (f.N - f.n), f.φ i (f.n + t) * star (f.φ j (f.n + t)) :=
    Finset.sum_congr rfl fun t _ => by
      simp only [telUnitV, ite_eq_right (show ¬ f.m + t < f.m by omega)]
      rw [show f.m + t - f.m + f.n = f.n + t by omega]
  rw [h1, h2, add_comm, e4, ← hM]

theorem mmV_entry (N : ℕ) (A B : ℕ → ℕ → ℂ) (i j : ℕ) :
    mmV N A B i j = ∑ k ∈ Finset.range N, A i k * B k j := rfl

include hβ in
/-- **`A* A = idV M`.** -/
theorem telUnitV_star_mul : mmV f.M (ctV (telUnitV f)) (telUnitV f) = idV f.M := by
  have hM := telArr_M_split f hβ
  have hnN := telArr_n_le f hβ
  have e1 : mmV f.M (ctV f.α) f.α = idV f.m := f.e1
  have e5 : mmV f.M (ctV f.α) f.φ = 0 := f.e5
  have e5' : mmV f.M (ctV f.φ) f.α = 0 := by
    have := congrArg ctV e5
    rwa [ctV_mmV, ctV_ctV, ctV_zero] at this
  have e3 := telArr_phiStar_phi f hβ
  funext i j
  rw [mmV_entry]
  simp only [ctV]
  by_cases hiM : f.M ≤ i
  · rw [Finset.sum_eq_zero fun k _ => by rw [telUnitV_high f hβ k i hiM, star_zero, zero_mul]]
    simp only [idV]; rw [ite_eq_right (by omega)]
  by_cases hjM : f.M ≤ j
  · rw [Finset.sum_eq_zero fun k _ => by rw [telUnitV_high f hβ k j hjM, mul_zero]]
    simp only [idV]; rw [ite_eq_right (by omega)]
  by_cases hi : i < f.m <;> by_cases hj : j < f.m
  · have h := congrFun (congrFun e1 i) j
    rw [mmV_entry] at h
    simp only [ctV] at h
    simp only [telUnitV, ite_eq_left hi, ite_eq_left hj]
    rw [h]; simp only [idV]
    by_cases hij : i = j
    · rw [ite_eq_left ⟨hij, hi⟩, ite_eq_left ⟨hij, by omega⟩]
    · rw [ite_eq_right (fun e => hij e.1), ite_eq_right (fun e => hij e.1)]
  · have h := congrFun (congrFun e5 i) (j - f.m + f.n)
    rw [mmV_entry] at h
    simp only [ctV, Pi.zero_apply] at h
    simp only [telUnitV, ite_eq_left hi, ite_eq_right hj]
    rw [h]; simp only [idV]; rw [ite_eq_right (by omega)]
  · have h := congrFun (congrFun e5' (i - f.m + f.n)) j
    rw [mmV_entry] at h
    simp only [ctV, Pi.zero_apply] at h
    simp only [telUnitV, ite_eq_right hi, ite_eq_left hj]
    rw [h]; simp only [idV]; rw [ite_eq_right (by omega)]
  · have h := congrFun (congrFun e3 (i - f.m + f.n)) (j - f.m + f.n)
    rw [mmV_entry] at h
    simp only [ctV, Pi.sub_apply] at h
    simp only [telUnitV, ite_eq_right hi, ite_eq_right hj]
    rw [h]; simp only [idV]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩, sub_zero]
    · rw [ite_eq_right (fun e => hij (by omega)), ite_eq_right (fun e => hij (by omega)), ite_eq_right (fun e => hij e.1), sub_zero]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
