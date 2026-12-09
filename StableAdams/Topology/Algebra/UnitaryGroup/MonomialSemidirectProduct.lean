module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.TorusNormalizer
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological semidirect-product description of the monomial groups

For a group `H` with a homomorphism `ρ : H →* (Matrix ι ι ℂ)ˣ` and a lift `p` of the permutation
matrices, the preimage `N_H` of the monomial group is the semidirect product of the preimage
`T_H` of the torus with `Equiv.Perm ι`, acting by conjugation with `p`. When `H` is a topological
group and `ρ` is continuous, the permutation of a monomial matrix is locally constant (its support
pattern is relatively open), and the decomposition is a homeomorphism onto `Σ _ : Perm ι, T_H`,
i.e. `T_H × Perm ι` with the discrete topology on the second factor.

Both `H = (Matrix ι ι ℂ)ˣ` and `H = unitary (Matrix ι ι ℂ)` are instances.
-/

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory

open Matrix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A group mapping to the matrix units together with a lift of the permutation matrices. -/
structure PermLift (ι : Type u) [Fintype ι] [DecidableEq ι] (H : Type v) [Group H] where
  ρ : H →* MatGL ι
  p : Equiv.Perm ι →* H
  ρ_p : ∀ σ, ρ (p σ) = permUnit ι σ

namespace PermLift

variable {H : Type v} [Group H] (L : PermLift ι H)

/-- The preimage of the torus. -/
def T : Subgroup H := (torus ι).comap L.ρ

/-- The preimage of the monomial group. -/
def N : Subgroup H := (monomial ι).comap L.ρ

theorem p_mem_N (σ : Equiv.Perm ι) : L.p σ ∈ L.N := by
  change L.ρ (L.p σ) ∈ monomial ι
  rw [L.ρ_p]; exact permUnit_mem_monomial σ

/-- The permutation of an element of `N_H`. -/
def perm (h : H) : Equiv.Perm ι := permOf (L.ρ h)

theorem perm_mul {a b : H} (ha : a ∈ L.N) (hb : b ∈ L.N) : L.perm (a * b) = L.perm a * L.perm b := by
  simp only [perm, map_mul]; exact permOf_mul ha hb

theorem conj_mem_T (σ : Equiv.Perm ι) {D : H} (hD : D ∈ L.T) : L.p σ * D * (L.p σ)⁻¹ ∈ L.T := by
  change L.ρ _ ∈ torus ι
  rw [map_mul, map_mul, map_inv]
  exact conj_mem_torus (L.p_mem_N σ) hD

/-- Conjugation by the lifted permutation matrices, as automorphisms of `T_H`. -/
def conjAction : Equiv.Perm ι →* MulAut L.T where
  toFun σ :=
    { toFun := fun D => ⟨L.p σ * D * (L.p σ)⁻¹, L.conj_mem_T σ D.2⟩
      invFun := fun D => ⟨(L.p σ)⁻¹ * D * L.p σ, by
        simpa [mul_assoc] using L.conj_mem_T σ⁻¹ D.2⟩
      left_inv := fun D => by ext; simp [mul_assoc]
      right_inv := fun D => by ext; simp [mul_assoc]
      map_mul' := fun D E => by ext; simp [mul_assoc] }
  map_one' := by ext D; simp
  map_mul' σ τ := by ext D; simp [mul_assoc, MulAut.mul_apply]

theorem conjAction_apply (σ : Equiv.Perm ι) (D : L.T) :
    ((L.conjAction σ D : L.T) : H) = L.p σ * D * (L.p σ)⁻¹ := rfl

section Topology

variable [TopologicalSpace H] [IsTopologicalGroup H] (hρ : Continuous L.ρ)
include hρ

omit [IsTopologicalGroup H] in
theorem continuous_entry (i j : ι) :
    Continuous fun h : H => ((L.ρ h : MatGL ι) : Matrix ι ι ℂ) i j :=
  (Units.continuous_val.comp hρ : Continuous fun h : H => ((L.ρ h : MatGL ι) : Matrix ι ι ℂ)).matrix_elem i j

omit [IsTopologicalGroup H] in
/-- Each support pattern is relatively open in `N_H`. -/
theorem isOpen_perm_fiber (τ : Equiv.Perm ι) : IsOpen {h : L.N | L.perm h = τ} := by
  have : {h : L.N | L.perm h = τ} =
      ⋂ j, {h : L.N | (L.ρ h : Matrix ι ι ℂ) (τ j) j ≠ 0} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro rfl j; exact (supportedOn_permOf h.2).apply_ne_zero _ j
    · intro hne
      ext j
      by_contra hj
      exact hne j (supportedOn_permOf h.2 _ _ (Ne.symm hj))
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_ne_fun ((L.continuous_entry hρ _ _).comp continuous_subtype_val) continuous_const

omit [IsTopologicalGroup H] in
theorem isLocallyConstant_perm : IsLocallyConstant fun h : L.N => L.perm h :=
  (IsLocallyConstant.iff_isOpen_fiber).mpr fun τ => L.isOpen_perm_fiber hρ τ

end Topology

end PermLift

/-! ### The general-linear and unitary instances -/

/-- The unitary instance. -/
def uLift (ι : Type u) [Fintype ι] [DecidableEq ι] : PermLift ι (UG ι) where
  ρ := Unitary.toUnits
  p := permUnitaryHom ι
  ρ_p _ := rfl

theorem uLift_T : (uLift ι).T = torusU ι := rfl
theorem uLift_N : (uLift ι).N = monomialU ι := rfl


theorem continuous_uLift : Continuous (uLift ι).ρ :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

end StableAdams.ConnectiveComplexKTheory
