module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Classes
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
# Diagonal and monomial matrices

For a finite index type `ι`, a matrix is supported on a permutation `σ` when its entries vanish
off the graph `{(σ j, j)}`. The invertible diagonal matrices form the torus `T_ι` and the
invertible matrices supported on some permutation form the monomial group `N_ι`, both subgroups
of `(Matrix ι ι ℂ)ˣ` with the units topology.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix

variable {ι : Type u} [DecidableEq ι]

/-- The units of the finite complex matrix algebra. -/
abbrev MatGL (ι : Type u) [Fintype ι] [DecidableEq ι] := (Matrix ι ι ℂ)ˣ

/-- The unitary group of the finite complex matrix algebra. -/
abbrev UG (ι : Type u) [Fintype ι] [DecidableEq ι] := unitary (Matrix ι ι ℂ)

/-- `A` vanishes off the graph of `σ`: `A i j = 0` unless `i = σ j`. -/
def SupportedOn (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, i ≠ σ j → A i j = 0

/-- The monomial matrix with entries `d j` at `(σ j, j)`. -/
def monomialMatrix (σ : Equiv.Perm ι) (d : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = σ j then d j else 0

theorem monomialMatrix_apply (σ : Equiv.Perm ι) (d : ι → ℂ) (i j : ι) :
    monomialMatrix σ d i j = if i = σ j then d j else 0 := rfl

theorem supportedOn_monomialMatrix (σ : Equiv.Perm ι) (d : ι → ℂ) :
    SupportedOn σ (monomialMatrix σ d) := fun i j h => by simp [monomialMatrix_apply, h]

theorem supportedOn_iff_eq_monomialMatrix (σ : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    SupportedOn σ A ↔ A = monomialMatrix σ fun j => A (σ j) j := by
  refine ⟨fun h => ?_, fun h => h ▸ supportedOn_monomialMatrix _ _⟩
  ext i j
  by_cases hij : i = σ j
  · subst hij; simp [monomialMatrix_apply]
  · simp [monomialMatrix_apply, hij, h i j hij]

theorem monomialMatrix_one (d : ι → ℂ) : monomialMatrix 1 d = diagonal d := by
  ext i j
  by_cases h : i = j <;> simp [monomialMatrix_apply, h]

variable [Fintype ι]

theorem monomialMatrix_mul (σ τ : Equiv.Perm ι) (d e : ι → ℂ) :
    monomialMatrix σ d * monomialMatrix τ e =
      monomialMatrix (σ * τ) fun j => d (τ j) * e j := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [monomialMatrix_apply, h]
  · intro k _ hk; simp [monomialMatrix_apply, hk]
  · simp

omit [DecidableEq ι] [Fintype ι] in
theorem supportedOn_one_iff (A : Matrix ι ι ℂ) : SupportedOn 1 A ↔ A.IsDiag :=
  ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

theorem SupportedOn.mul {σ τ : Equiv.Perm ι} {A B : Matrix ι ι ℂ}
    (hA : SupportedOn σ A) (hB : SupportedOn τ B) : SupportedOn (σ * τ) (A * B) := by
  rw [supportedOn_iff_eq_monomialMatrix] at hA hB
  rw [hA, hB, monomialMatrix_mul]
  exact supportedOn_monomialMatrix _ _

omit [Fintype ι] in
theorem supportedOn_one_one : SupportedOn (1 : Equiv.Perm ι) (1 : Matrix ι ι ℂ) :=
  (supportedOn_one_iff _).mpr isDiag_one

/-- Product of an invertible matrix with its inverse, entry `(j, j)` on the diagonal. -/
private theorem inv_mul_diag_entry {σ : Equiv.Perm ι} (a : MatGL ι)
    (ha : SupportedOn σ (a : Matrix ι ι ℂ)) (l j : ι) :
    ((a⁻¹ : MatGL ι) : Matrix ι ι ℂ) l (σ j) * (a : Matrix ι ι ℂ) (σ j) j =
      (1 : Matrix ι ι ℂ) l j := by
  rw [← a.inv_mul, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · intro k _ hk; rw [ha k j hk, mul_zero]
  · simp

theorem SupportedOn.apply_ne_zero {σ : Equiv.Perm ι} (a : MatGL ι)
    (ha : SupportedOn σ (a : Matrix ι ι ℂ)) (j : ι) : (a : Matrix ι ι ℂ) (σ j) j ≠ 0 := by
  intro h
  have := inv_mul_diag_entry a ha j j
  rw [h, mul_zero, one_apply_eq] at this
  exact zero_ne_one this

theorem SupportedOn.inv {σ : Equiv.Perm ι} (a : MatGL ι) (ha : SupportedOn σ (a : Matrix ι ι ℂ)) :
    SupportedOn σ⁻¹ ((a⁻¹ : MatGL ι) : Matrix ι ι ℂ) := by
  intro l m hlm
  have hm : σ (σ⁻¹ m) = m := by simp
  have hne : l ≠ σ⁻¹ m := hlm
  have := inv_mul_diag_entry a ha l (σ⁻¹ m)
  rw [hm, one_apply_ne hne] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (by simpa [hm] using ha.apply_ne_zero a (σ⁻¹ m))

theorem SupportedOn.perm_eq {σ τ : Equiv.Perm ι} (a : MatGL ι)
    (hσ : SupportedOn σ (a : Matrix ι ι ℂ)) (hτ : SupportedOn τ (a : Matrix ι ι ℂ)) : σ = τ := by
  ext j
  by_contra h
  exact hσ.apply_ne_zero a j (hτ _ _ h)

/-! ### The torus and the monomial group -/

/-- The diagonal torus `T_ι`: invertible diagonal matrices. -/
def torus (ι : Type u) [Fintype ι] [DecidableEq ι] : Subgroup (MatGL ι) where
  carrier := {a | SupportedOn 1 (a : Matrix ι ι ℂ)}
  mul_mem' {a b} ha hb := by
    simpa using (show SupportedOn (1 * 1) _ from SupportedOn.mul ha hb)
  one_mem' := supportedOn_one_one
  inv_mem' {a} ha := by simpa using SupportedOn.inv a ha

/-- The monomial group `N_ι`: invertible matrices supported on some permutation. -/
def monomial (ι : Type u) [Fintype ι] [DecidableEq ι] : Subgroup (MatGL ι) where
  carrier := {a | ∃ σ : Equiv.Perm ι, SupportedOn σ (a : Matrix ι ι ℂ)}
  mul_mem' := fun ⟨σ, ha⟩ ⟨τ, hb⟩ => ⟨σ * τ, SupportedOn.mul ha hb⟩
  one_mem' := ⟨1, supportedOn_one_one⟩
  inv_mem' := fun {a} ⟨σ, ha⟩ => ⟨σ⁻¹, SupportedOn.inv a ha⟩

theorem mem_torus_iff (a : MatGL ι) : a ∈ torus ι ↔ (a : Matrix ι ι ℂ).IsDiag :=
  supportedOn_one_iff _

theorem mem_torus_iff_eq_diagonal (a : MatGL ι) :
    a ∈ torus ι ↔ (a : Matrix ι ι ℂ) = diagonal fun j => (a : Matrix ι ι ℂ) j j := by
  change SupportedOn 1 _ ↔ _
  rw [supportedOn_iff_eq_monomialMatrix, monomialMatrix_one]
  rfl

theorem mem_monomial_iff (a : MatGL ι) :
    a ∈ monomial ι ↔ ∃ σ : Equiv.Perm ι, SupportedOn σ (a : Matrix ι ι ℂ) := Iff.rfl

theorem torus_le_monomial : torus ι ≤ monomial ι := fun _ ha => ⟨1, ha⟩

/-- The permutation of a monomial matrix. -/
def permOf (a : MatGL ι) : Equiv.Perm ι :=
  open Classical in if h : a ∈ monomial ι then Classical.choose h else 1

theorem supportedOn_permOf {a : MatGL ι} (ha : a ∈ monomial ι) :
    SupportedOn (permOf a) (a : Matrix ι ι ℂ) := by
  simp only [permOf, ha, ↓reduceDIte]
  exact Classical.choose_spec ha

theorem permOf_eq {a : MatGL ι} {σ : Equiv.Perm ι} (ha : SupportedOn σ (a : Matrix ι ι ℂ)) :
    permOf a = σ :=
  (supportedOn_permOf ⟨σ, ha⟩).perm_eq a ha

theorem permOf_mul {a b : MatGL ι} (ha : a ∈ monomial ι) (hb : b ∈ monomial ι) :
    permOf (a * b) = permOf a * permOf b :=
  permOf_eq ((supportedOn_permOf ha).mul (supportedOn_permOf hb))

theorem permOf_eq_one {a : MatGL ι} (ha : a ∈ torus ι) : permOf a = 1 := permOf_eq ha

/-! ### Permutation units -/

/-- The permutation matrix sending `e_j` to `e_{σ j}`. -/
def permUnitary (σ : Equiv.Perm ι) : UG ι :=
  ⟨monomialMatrix σ 1, by
    show _ ∈ Matrix.unitaryGroup ι ℂ
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [star_eq_conjTranspose, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp [monomialMatrix_apply]
      · have : σ i ≠ σ j := fun h' => h (σ.injective h')
        simp [monomialMatrix_apply, conjTranspose_apply, h, this]
    · intro k _ hk; simp [conjTranspose_apply, monomialMatrix_apply, hk]
    · simp⟩

theorem permUnitary_val (σ : Equiv.Perm ι) :
    (permUnitary σ : Matrix ι ι ℂ) = monomialMatrix σ 1 := rfl

/-- Permutations as unitary matrices, a group homomorphism. -/
def permUnitaryHom (ι : Type u) [Fintype ι] [DecidableEq ι] : Equiv.Perm ι →* UG ι where
  toFun := permUnitary
  map_one' := by
    apply Subtype.ext
    rw [permUnitary_val, monomialMatrix_one]
    exact diagonal_one
  map_mul' σ τ := by
    apply Subtype.ext
    change monomialMatrix (σ * τ) 1 = monomialMatrix σ 1 * monomialMatrix τ 1
    rw [monomialMatrix_mul]
    congr 1
    funext j
    simp

/-- Permutations as units. -/
def permUnit (ι : Type u) [Fintype ι] [DecidableEq ι] : Equiv.Perm ι →* MatGL ι :=
  Unitary.toUnits.comp (permUnitaryHom ι)

theorem permUnit_val (σ : Equiv.Perm ι) :
    (permUnit ι σ : Matrix ι ι ℂ) = monomialMatrix σ 1 := rfl

theorem supportedOn_permUnit (σ : Equiv.Perm ι) :
    SupportedOn σ (permUnit ι σ : Matrix ι ι ℂ) := supportedOn_monomialMatrix _ _

theorem permUnit_mem_monomial (σ : Equiv.Perm ι) : permUnit ι σ ∈ monomial ι :=
  ⟨σ, supportedOn_permUnit σ⟩

theorem permOf_permUnit (σ : Equiv.Perm ι) : permOf (permUnit ι σ) = σ :=
  permOf_eq (supportedOn_permUnit σ)

/-! ### Diagonal units -/

/-- The invertible diagonal matrix with entries `c`. -/
def diagUnit (c : ι → ℂˣ) : MatGL ι where
  val := diagonal fun j => (c j : ℂ)
  inv := diagonal fun j => ((c j)⁻¹ : ℂˣ)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

end StableAdams.ConnectiveComplexKTheory
