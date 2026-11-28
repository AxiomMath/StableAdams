module

public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryGammaSpace
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary of a level arrow of the telescope subcategory

For an arrow `f : (m, n) → (M, N)` of `S⁻¹𝒰` with `β = idV n` (an arrow of `𝒯`):

* **`telArr_n_le`**: `n ≤ N`, so arrows of `𝒯` never decrease the second index;
* **`telArr_phi_zero`**: if `N = n`, then `φ = 0` (`φ*φ = 0`, a sum of squared norms);
* **`telArr_M_eq`**: if `N = n`, then `M = m`;
* **`unitOfVal`**: a value matrix `A` supported on `[0, m) × [0, m)` with `A* A = A A* = idV m`
  gives a unitary in `U(m)`, with `valU (unitOfVal …) = ctV A` (`valU_unitOfVal`).
-/

noncomputable section

open CategoryTheory Matrix StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (f : SMor)

/-- **Arrows of `𝒯` do not decrease the second index.** -/
theorem telArr_n_le (hβ : f.β = idV f.n) : f.n ≤ f.N := by
  by_contra h
  have h1 := rowS f.sβ f.N f.N le_rfl
  rw [hβ] at h1
  simp [idV] at h1
  omega

theorem sum_normSq_zero {M : ℕ} {g : ℕ → ℂ} (h : ∑ s ∈ Finset.range M, star (g s) * g s = 0) :
    ∀ s < M, g s = 0 := by
  intro s hs
  have h2 : ((∑ t ∈ Finset.range M, Complex.normSq (g t) : ℝ) : ℂ) = 0 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have h3 : ∑ t ∈ Finset.range M, Complex.normSq (g t) = 0 := by exact_mod_cast h2
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Complex.normSq_nonneg (g t))).1 h3 s
    (Finset.mem_range.2 hs)
  exact Complex.normSq_eq_zero.1 this

/-- **On a level of `𝒯`, `φ = 0`.** -/
theorem telArr_phi_zero (hβ : f.β = idV f.n) (hN : f.N = f.n) : f.φ = 0 := by
  have e3 := f.e3
  rw [hβ, ctV_idV, mmV_idV_left (rowS (RS_idV f.n)) le_rfl, ← hN] at e3
  have hz : mmV f.M (ctV f.φ) f.φ = 0 := by
    have := congrArg (· - idV f.N) e3
    simpa using this
  funext s l
  by_cases hs : s < f.M
  · have h := congrFun (congrFun hz l) l
    simp only [mmV, ctV, Pi.zero_apply] at h
    exact sum_normSq_zero (g := fun t => f.φ t l) h s hs
  · exact rowS f.sφ s l (by omega)

theorem telArr_M_eq (hN : f.N = f.n) : f.M = f.m := by have := f.hrank; omega

/-- The matrix `ctV α` restricted to `[0, m)²`. -/
def matOfVal (m : ℕ) (A : ℕ → ℕ → ℂ) : Mat m := fun a b => star (A b a)

theorem mext_matOfVal {m : ℕ} {A : ℕ → ℕ → ℂ} (hA : RS m m A) : mext (matOfVal m A) = ctV A := by
  funext k l
  simp only [mext, matOfVal, ctV]
  split_ifs with h
  · rfl
  · rw [hA l k (by omega), star_zero]

theorem mext_star_matOfVal {m : ℕ} {A : ℕ → ℕ → ℂ} (hA : RS m m A) : mext (star (matOfVal m A)) = A := by
  funext k l
  simp only [mext, matOfVal, Matrix.star_apply, star_star]
  split_ifs with h
  · rfl
  · rw [hA k l (by omega)]

/-- **The unitary of a level arrow.** -/
def unitOfVal (m : ℕ) (A : ℕ → ℕ → ℂ) (hA : RS m m A) (h1 : mmV m (ctV A) A = idV m)
    (h2 : mmV m A (ctV A) = idV m) : U m :=
  ⟨matOfVal m A, by
    refine Unitary.mem_iff.2 ⟨mext_injective m ?_, mext_injective m ?_⟩
    · rw [mext_mul, mext_star_matOfVal hA, mext_matOfVal hA, h2, mext_one]
    · rw [mext_mul, mext_star_matOfVal hA, mext_matOfVal hA, h1, mext_one]⟩

theorem valU_unitOfVal (m : ℕ) (A : ℕ → ℕ → ℂ) (hA : RS m m A) (h1 : mmV m (ctV A) A = idV m)
    (h2 : mmV m A (ctV A) = idV m) : valU (unitOfVal m A hA h1 h2) = ctV A := mext_matOfVal hA

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
