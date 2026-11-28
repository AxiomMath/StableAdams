module

public import StableAdams.Topology.Algebra.UnitaryGroup.MonomialSemidirectProduct
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weyl group and torus coordinates

The permutation of a monomial matrix is a surjective homomorphism `N → Σ_ι` with kernel the torus,
so the Weyl group `N/T` (equivalently `normalizer T / T`) is `Σ_ι`, for both the general-linear and
the unitary forms. The Weyl action on the torus permutes the diagonal coordinates. The diagonal
entries identify `T_ι` with `ι → ℂˣ` and `T_ι^c` with `ι → unitary ℂ` as topological groups.
-/

noncomputable section

universe u v

namespace StableAdams.ConnectiveComplexKTheory

open Matrix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace PermLift

variable {H : Type v} [Group H] (L : PermLift ι H)

/-- The permutation homomorphism `N_H → Σ_ι`. -/
def permHom : L.N →* Equiv.Perm ι where
  toFun h := L.perm h
  map_one' := by simpa [perm] using permOf_eq_one (torus ι).one_mem
  map_mul' a b := L.perm_mul a.2 b.2

theorem ker_permHom : L.permHom.ker = L.T.subgroupOf L.N := by
  ext h
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h1
    have := supportedOn_permOf h.2
    change permOf (L.ρ h) = 1 at h1
    rw [h1] at this
    exact this
  · intro hT
    exact permOf_eq hT

instance : (L.T.subgroupOf L.N).Normal := L.ker_permHom ▸ L.permHom.normal_ker

end PermLift

/-! ### The Weyl action permutes torus coordinates -/

theorem monomialMatrix_conj_diagonal (σ : Equiv.Perm ι) (d : ι → ℂ) :
    monomialMatrix σ 1 * diagonal d * monomialMatrix σ⁻¹ 1 = diagonal fun i => d (σ⁻¹ i) := by
  rw [← monomialMatrix_one, monomialMatrix_mul, monomialMatrix_mul, mul_one, mul_inv_cancel,
    monomialMatrix_one]
  congr 1
  funext i
  simp

theorem permUnit_conj_diagonal (σ : Equiv.Perm ι) (D : MatGL ι) (hD : D ∈ torus ι) :
    ((permUnit ι σ * D * (permUnit ι σ)⁻¹ : MatGL ι) : Matrix ι ι ℂ) =
      diagonal fun i => (D : Matrix ι ι ℂ) (σ⁻¹ i) (σ⁻¹ i) := by
  rw [Units.val_mul, Units.val_mul, ← map_inv, permUnit_val, permUnit_val,
    (mem_torus_iff_eq_diagonal D).mp hD, monomialMatrix_conj_diagonal]
  simp

/-! ### Torus coordinates -/

/-- The compact torus coordinates have unit modulus. -/
theorem norm_torusU_entry (u : torusU ι) (j : ι) : ‖((u : UG ι) : Matrix ι ι ℂ) j j‖ = 1 := by
  obtain ⟨σ, hσ, hn⟩ := (exists_monomialU_iff ((u : UG ι) : Matrix ι ι ℂ)).mp
    ⟨_, torusU_le_monomialU u.2, rfl⟩
  have h1 : σ = 1 := (SupportedOn.perm_eq (Unitary.toUnits (u : UG ι)) hσ u.2)
  simpa [h1] using hn j

theorem mem_unitary_complex_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z ∈ unitary ℂ := by
  have h : (starRingEnd ℂ) z * z = 1 := by rw [Complex.conj_mul', hz]; simp
  refine Unitary.mem_iff.mpr ⟨h, ?_⟩
  rwa [mul_comm]

private theorem diagonal_mem_torusU (c : ι → unitary ℂ) :
    diagonal (fun j => ((c j : unitary ℂ) : ℂ)) ∈ unitary (Matrix ι ι ℂ) := by
  rw [← monomialMatrix_one, monomialMatrix_mem_unitary_iff]
  intro j
  exact CStarRing.norm_of_mem_unitary (c j).2

/-- `T_ι^c ≅ (unitary ℂ)^ι` as topological groups. -/
def torusUContinuousMulEquiv : torusU ι ≃ₜ* (ι → unitary ℂ) where
  toFun u j := ⟨((u : UG ι) : Matrix ι ι ℂ) j j, mem_unitary_complex_of_norm (norm_torusU_entry u j)⟩
  invFun c := ⟨⟨diagonal fun j => ((c j : unitary ℂ) : ℂ), diagonal_mem_torusU c⟩,
    (mem_torus_iff _).mpr (isDiag_diagonal _)⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    exact ((mem_torus_iff_eq_diagonal _).mp u.2).symm
  right_inv c := by
    funext j; apply Subtype.ext
    simp
  map_mul' u v := by
    funext j; apply Subtype.ext
    change ((u * v : UG ι) : Matrix ι ι ℂ) j j = ((u : UG ι) : Matrix ι ι ℂ) j j *
      ((v : UG ι) : Matrix ι ι ℂ) j j
    have hu := (mem_torus_iff_eq_diagonal _).mp u.2
    have hv := (mem_torus_iff_eq_diagonal _).mp v.2
    change ((u : UG ι) : Matrix ι ι ℂ) = _ at hu
    change ((v : UG ι) : Matrix ι ι ℂ) = _ at hv
    rw [Submonoid.coe_mul, hu, hv, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq,
      diagonal_apply_eq]
  continuous_toFun := continuous_pi fun j =>
    (((continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun u : torusU ι => ((u : UG ι) : Matrix ι ι ℂ)).matrix_elem j j)).subtype_mk _
  continuous_invFun :=
    (((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j) :
      Continuous fun c : ι → unitary ℂ => fun j => ((c j : unitary ℂ) : ℂ)).matrix_diagonal).subtype_mk
        _).subtype_mk _

end StableAdams.ConnectiveComplexKTheory
