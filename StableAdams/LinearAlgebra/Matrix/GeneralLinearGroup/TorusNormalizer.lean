module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalizer of the diagonal torus

The full normalizer of the invertible diagonal torus in `(Matrix ι ι ℂ)ˣ` is the monomial group,
and the normalizer of the compact torus in the unitary group is the unitary monomial group, whose
nonzero entries have modulus one. The argument is the coordinate-eigenline one: each column of a
normalizing matrix is a common eigenvector of a family of diagonal matrices separating any two
coordinates, hence has exactly one nonzero entry.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Monomial matrices conjugate the torus into itself. -/
theorem conj_mem_torus {a h : MatGL ι} (ha : a ∈ monomial ι) (hh : h ∈ torus ι) :
    a * h * a⁻¹ ∈ torus ι := by
  obtain ⟨σ, hσ⟩ := ha
  have := (hσ.mul hh).mul (SupportedOn.inv a hσ)
  rw [mul_one, mul_inv_cancel] at this
  show SupportedOn 1 _
  rwa [Units.val_mul, Units.val_mul]

/-! ### The compact torus and its normalizer -/

/-- The compact torus `T_ι^c = T_ι ∩ U(ι)`, as a subgroup of the unitary group. -/
def torusU (ι : Type u) [Fintype ι] [DecidableEq ι] : Subgroup (UG ι) :=
  (torus ι).comap Unitary.toUnits

/-- The unitary monomial group `N_ι^c = N_ι ∩ U(ι)`, as a subgroup of the unitary group. -/
def monomialU (ι : Type u) [Fintype ι] [DecidableEq ι] : Subgroup (UG ι) :=
  (monomial ι).comap Unitary.toUnits

theorem mem_torusU_iff (u : UG ι) : u ∈ torusU ι ↔ (u : Matrix ι ι ℂ).IsDiag :=
  mem_torus_iff _

theorem mem_monomialU_iff (u : UG ι) :
    u ∈ monomialU ι ↔ ∃ σ : Equiv.Perm ι, SupportedOn σ (u : Matrix ι ι ℂ) := Iff.rfl

theorem torusU_le_monomialU : torusU ι ≤ monomialU ι := fun _ h => torus_le_monomial h

/-! ### Unit-modulus entries -/

theorem monomialMatrix_mem_unitary_iff (σ : Equiv.Perm ι) (d : ι → ℂ) :
    monomialMatrix σ d ∈ unitary (Matrix ι ι ℂ) ↔ ∀ j, ‖d j‖ = 1 := by
  have hgram : star (monomialMatrix σ d) * monomialMatrix σ d =
      diagonal fun j => (starRingEnd ℂ) (d j) * d j := by
    ext j j'
    rw [star_eq_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · by_cases h : j = j'
      · subst h; simp [monomialMatrix_apply, conjTranspose_apply]
      · have : σ j ≠ σ j' := fun h' => h (σ.injective h')
        simp [monomialMatrix_apply, conjTranspose_apply, h, this]
    · intro k _ hk; simp [conjTranspose_apply, monomialMatrix_apply, hk]
    · simp
  change _ ∈ Matrix.unitaryGroup ι ℂ ↔ _
  rw [Matrix.mem_unitaryGroup_iff', hgram, ← diagonal_one, diagonal_eq_diagonal_iff]
  refine forall_congr' fun j => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow]
  constructor
  · intro h
    have h' : ‖d j‖ ^ 2 = 1 := by exact_mod_cast h
    have := norm_nonneg (d j)
    nlinarith [sq_nonneg (‖d j‖ - 1), sq_nonneg (‖d j‖ + 1)]
  · intro h; simp [h]

/-- The unitary monomial matrices are exactly the matrices supported on a permutation with
unit-modulus entries there. -/
theorem exists_monomialU_iff (A : Matrix ι ι ℂ) :
    (∃ u ∈ monomialU ι, (u : Matrix ι ι ℂ) = A) ↔
      ∃ σ : Equiv.Perm ι, SupportedOn σ A ∧ ∀ j, ‖A (σ j) j‖ = 1 := by
  constructor
  · rintro ⟨u, ⟨σ, hσ⟩, rfl⟩
    change SupportedOn σ (u : Matrix ι ι ℂ) at hσ
    refine ⟨σ, hσ, ?_⟩
    have hu := u.2
    rw [(supportedOn_iff_eq_monomialMatrix σ _).mp hσ] at hu
    exact (monomialMatrix_mem_unitary_iff σ _).mp hu
  · rintro ⟨σ, hσ, hnorm⟩
    have hA : A ∈ unitary (Matrix ι ι ℂ) := by
      rw [(supportedOn_iff_eq_monomialMatrix σ A).mp hσ]
      exact (monomialMatrix_mem_unitary_iff σ _).mpr hnorm
    exact ⟨⟨A, hA⟩, ⟨σ, hσ⟩, rfl⟩

end StableAdams.ConnectiveComplexKTheory
