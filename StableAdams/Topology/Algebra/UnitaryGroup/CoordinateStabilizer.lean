module

public import StableAdams.Topology.Algebra.UnitaryGroup.SphereAction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stabilizer of a coordinate vector

For `i₀ ∈ ι` and `κ = {i // i ≠ i₀}`, the stabilizer of `e_{i₀}` in `U(ι)` (acting on the sphere by
`x · g = g⋆ x`) is the image of the block embedding `extU : U(κ) →* U(ι)`, `M ↦ diag(1, M)`, and
`extU` is a homeomorphism onto it (`stabEquiv`).  The block embedding carries the torus of `κ`
into the torus of `ι`.
-/

noncomputable section

open Matrix

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- The complement of `i₀`. -/
abbrev Kap : Type := {i : ι // i ≠ i₀}

/-- `diag(1, M)`. -/
def extMat (M : Matrix (Kap i₀) (Kap i₀) ℂ) : Matrix ι ι ℂ := fun i j =>
  if hi : i = i₀ then (if j = i₀ then 1 else 0) else if hj : j = i₀ then 0 else M ⟨i, hi⟩ ⟨j, hj⟩

variable {i₀}

theorem extMat_apply_kap (M : Matrix (Kap i₀) (Kap i₀) ℂ) (a b : Kap i₀) :
    extMat i₀ M a b = M a b := by
  simp [extMat, a.2, b.2]

theorem extMat_row (M : Matrix (Kap i₀) (Kap i₀) ℂ) (j : ι) :
    extMat i₀ M i₀ j = if j = i₀ then 1 else 0 := by
  simp [extMat]

theorem extMat_col (M : Matrix (Kap i₀) (Kap i₀) ℂ) (i : ι) :
    extMat i₀ M i i₀ = if i = i₀ then 1 else 0 := by
  by_cases h : i = i₀
  · subst h; simp [extMat]
  · simp [extMat, h]

/-- A matrix fixing the row and column of `i₀` is a block matrix. -/
theorem eq_extMat {g : Matrix ι ι ℂ} (hr : ∀ j, g i₀ j = if j = i₀ then 1 else 0)
    (hc : ∀ i, g i i₀ = if i = i₀ then 1 else 0) :
    g = extMat i₀ (g.submatrix Subtype.val Subtype.val) := by
  ext i j
  unfold extMat
  split_ifs with hi hj hj
  · subst hi; subst hj; simp [hr]
  · subst hi; simpa [hj] using hr j
  · subst hj; simpa [hi] using hc i
  · rfl

theorem sum_split (f : ι → ℂ) : ∑ k, f k = f i₀ + ∑ k : Kap i₀, f k :=
  Fintype.sum_eq_add_sum_subtype_ne f i₀

theorem extMat_mul (M N : Matrix (Kap i₀) (Kap i₀) ℂ) :
    extMat i₀ (M * N) = extMat i₀ M * extMat i₀ N := by
  ext i j
  rw [Matrix.mul_apply, sum_split (i₀ := i₀)]
  have hk : ∀ k : Kap i₀, (k : ι) ≠ i₀ := fun k => k.2
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i
    · subst hj; simp [extMat, hk]
    · simp [extMat, hk, hj]
  · by_cases hj : j = i₀
    · subst hj; simp [extMat, hk, hi]
    · simp [extMat, hi, hj, hk, Matrix.mul_apply]

theorem extMat_one : extMat i₀ (1 : Matrix (Kap i₀) (Kap i₀) ℂ) = 1 := by
  ext i j
  unfold extMat
  split_ifs with hi hj hj
  · subst hi; subst hj; simp
  · subst hi; simp [Ne.symm hj, Matrix.one_apply]
  · subst hj; simp [hi, Matrix.one_apply]
  · simp [Matrix.one_apply, Subtype.ext_iff]

theorem star_extMat (M : Matrix (Kap i₀) (Kap i₀) ℂ) : star (extMat i₀ M) = extMat i₀ (star M) := by
  ext i j
  rw [star_apply]
  unfold extMat
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · by_cases hj : j = i₀
    · subst hj; simp [hi]
    · simp [hi, hj, star_apply]

theorem extMat_mem_unitary {M : Matrix (Kap i₀) (Kap i₀) ℂ} (hM : M ∈ unitary _) :
    extMat i₀ M ∈ unitary (Matrix ι ι ℂ) :=
  Unitary.mem_iff.2 ⟨by rw [star_extMat, ← extMat_mul, Unitary.star_mul_self_of_mem hM, extMat_one],
    by rw [star_extMat, ← extMat_mul, Unitary.mul_star_self_of_mem hM, extMat_one]⟩

variable (i₀)

/-- The block embedding `U(κ) →* U(ι)`. -/
def extU : UG (Kap i₀) →* UG ι where
  toFun M := ⟨extMat i₀ M.1, extMat_mem_unitary M.2⟩
  map_one' := Subtype.ext extMat_one
  map_mul' M N := Subtype.ext (extMat_mul M.1 N.1)

theorem extU_coe (M : UG (Kap i₀)) : (extU i₀ M : Matrix ι ι ℂ) = extMat i₀ M.1 := rfl

theorem continuous_extMat : Continuous (extMat i₀) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold extMat
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply _).comp (continuous_apply _)

theorem continuous_extU : Continuous (extU i₀) := by
  change Continuous fun M : UG (Kap i₀) => (⟨extMat i₀ M.1, extMat_mem_unitary M.2⟩ : UG ι)
  exact Continuous.subtype_mk ((continuous_extMat i₀).comp continuous_subtype_val) _

variable {i₀}

theorem mulVec_single_apply (g : Matrix ι ι ℂ) (i : ι) : (g *ᵥ Pi.single i₀ 1) i = g i i₀ := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem stab_row {g : UG ι} (hg : g ∈ sphereStab i₀) (j : ι) :
    (g : Matrix ι ι ℂ) i₀ j = if j = i₀ then 1 else 0 := by
  have h := congrFun (show star (g : Matrix ι ι ℂ) *ᵥ Pi.single i₀ 1 = Pi.single i₀ 1 from hg) j
  rw [mulVec_single_apply, star_apply, Pi.single_apply] at h
  have := congrArg star h
  rw [star_star] at this
  rw [this]
  split_ifs <;> simp

theorem stab_col {g : UG ι} (hg : g ∈ sphereStab i₀) (i : ι) :
    (g : Matrix ι ι ℂ) i i₀ = if i = i₀ then 1 else 0 := by
  have h : ((g : Matrix ι ι ℂ) * star (g : Matrix ι ι ℂ)) i i₀ = (1 : Matrix ι ι ℂ) i i₀ := by
    rw [Unitary.mul_star_self_of_mem g.2]
  rw [Matrix.mul_apply, sum_split (i₀ := i₀)] at h
  have hz : ∀ k : Kap i₀, (g : Matrix ι ι ℂ) i k * star (g : Matrix ι ι ℂ) k i₀ = 0 := fun k => by
    rw [star_apply, stab_row hg, ite_eq_right k.2, star_zero, mul_zero]
  rw [Finset.sum_eq_zero fun k _ => hz k, add_zero, star_apply, stab_row hg, ite_eq_left rfl, star_one,
    mul_one, Matrix.one_apply] at h
  exact h

theorem extU_mem_stab (M : UG (Kap i₀)) : extU i₀ M ∈ sphereStab i₀ := by
  show star (extMat i₀ M.1) *ᵥ Pi.single i₀ 1 = Pi.single i₀ 1
  ext i
  rw [mulVec_single_apply, star_extMat, extMat_col, Pi.single_apply]

theorem stab_eq_extMat (g : sphereStab i₀) :
    (g.1 : Matrix ι ι ℂ) = extMat i₀ ((g.1 : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val) :=
  eq_extMat (stab_row g.2) (stab_col g.2)

theorem extMat_injective : Function.Injective (extMat i₀) := by
  intro M N h
  ext a b
  rw [← extMat_apply_kap M a b, ← extMat_apply_kap N a b, h]

theorem submatrix_mem_unitary (g : sphereStab i₀) :
    (g.1 : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val ∈ unitary (Matrix (Kap i₀) (Kap i₀) ℂ) := by
  set M := (g.1 : Matrix ι ι ℂ).submatrix (Subtype.val : Kap i₀ → ι) Subtype.val
  have h := stab_eq_extMat g
  refine Unitary.mem_iff.2 ⟨extMat_injective ?_, extMat_injective ?_⟩
  · rw [extMat_mul, ← star_extMat, ← h, extMat_one]
    exact Unitary.star_mul_self_of_mem g.1.2
  · rw [extMat_mul, ← star_extMat, ← h, extMat_one]
    exact Unitary.mul_star_self_of_mem g.1.2

/-- The restriction of a stabilizing unitary to `κ`. -/
def restrU (g : sphereStab i₀) : UG (Kap i₀) :=
  ⟨(g.1 : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val, submatrix_mem_unitary g⟩

variable (i₀)

/-- **The stabilizer of `e_{i₀}` is `U(κ)`.** -/
def stabEquiv : UG (Kap i₀) ≃* sphereStab i₀ where
  toFun M := ⟨extU i₀ M, extU_mem_stab M⟩
  invFun := restrU
  left_inv M := by
    apply Subtype.ext
    ext a b
    exact extMat_apply_kap _ a b
  right_inv g := by
    apply Subtype.ext; apply Subtype.ext
    exact (stab_eq_extMat g).symm
  map_mul' M N := Subtype.ext ((extU i₀).map_mul M N)

theorem continuous_stabEquiv : Continuous (stabEquiv i₀) :=
  (continuous_extU i₀).subtype_mk _

theorem continuous_stabEquiv_symm : Continuous (stabEquiv i₀).symm := by
  change Continuous fun g : sphereStab i₀ => restrU g
  exact Continuous.subtype_mk ((continuous_id.matrix_submatrix _ _).comp
    (continuous_subtype_val.comp continuous_subtype_val)) _

theorem stabEquiv_coe (M : UG (Kap i₀)) : ((stabEquiv i₀ M : sphereStab i₀) : UG ι) = extU i₀ M :=
  rfl

/-! ### The torus -/

theorem extMat_isDiag {M : Matrix (Kap i₀) (Kap i₀) ℂ} (hM : M.IsDiag) : (extMat i₀ M).IsDiag := by
  intro i j hij
  by_cases hi : i = i₀
  · subst hi; rw [extMat_row, ite_eq_right (Ne.symm hij)]
  · by_cases hj : j = i₀
    · subst hj; rw [extMat_col, ite_eq_right hi]
    · change extMat i₀ M (⟨i, hi⟩ : Kap i₀) (⟨j, hj⟩ : Kap i₀) = 0
      rw [extMat_apply_kap]
      exact hM fun h => hij (congrArg Subtype.val h)

/-- The block embedding of tori. -/
def extT : torusU (Kap i₀) →* torusU ι :=
  ((extU i₀).comp (torusU (Kap i₀)).subtype).codRestrict (torusU ι) fun t =>
    (mem_torusU_iff _).2 (extMat_isDiag i₀ ((mem_torusU_iff _).1 t.2))

theorem continuous_extT : Continuous (extT i₀) :=
  Continuous.subtype_mk ((continuous_extU i₀).comp continuous_subtype_val) _

theorem extT_subtype : (torusU ι).subtype.comp (extT i₀) = (extU i₀).comp (torusU (Kap i₀)).subtype :=
  MonoidHom.ext fun _ => rfl

end StableAdams.ConnectiveComplexKTheory
