module

import all TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Unit complex columns form a simply connected sphere above dimension one
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitColumnSphere

open Matrix
open scoped Matrix InnerProductSpace

/-- Complex columns normalized by their Hermitian dot product. -/
abbrev UnitColumns (n : ℕ) : Type :=
  {v : Fin (1 + n) → ℂ // star v ⬝ᵥ v = 1}

private theorem unitColumn_iff_norm (n : ℕ)
    (v : Fin (1 + n) → ℂ) :
    star v ⬝ᵥ v = 1 ↔
      ‖(EuclideanSpace.equiv (Fin (1 + n)) ℂ).symm v‖ = 1 := by
  let w : EuclideanSpace ℂ (Fin (1 + n)) :=
    (EuclideanSpace.equiv (Fin (1 + n)) ℂ).symm v
  have hinner : ⟪w, w⟫_ℂ = star v ⬝ᵥ v := by
    change v ⬝ᵥ star v = star v ⬝ᵥ v
    exact dotProduct_comm _ _
  constructor
  · intro hv
    have hsq : ‖w‖ ^ 2 = 1 := by
      calc
        _ = RCLike.re ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq w).symm
        _ = 1 := by rw [hinner, hv]; norm_num
    change ‖w‖ = 1
    nlinarith [norm_nonneg w]
  · intro hv
    change ‖w‖ = 1 at hv
    rw [← hinner]
    exact inner_self_eq_one_of_norm_eq_one hv

/-- The Hermitian-unit columns are homeomorphic to the complex Euclidean
unit sphere in the same finite dimension. -/
def unitColumnSphereHomeomorph (n : ℕ) :
    UnitColumns n ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1 := by
  let e := EuclideanSpace.equiv (Fin (1 + n)) ℂ
  refine
    { toFun := fun v => ⟨e.symm v.1,
        mem_sphere_zero_iff_norm.mpr ((unitColumn_iff_norm n v.1).mp v.2)⟩
      invFun := fun w => ⟨e w.1, (unitColumn_iff_norm n (e w.1)).mpr (by
        simpa [e] using (mem_sphere_zero_iff_norm.mp w.2))⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro v
    apply Subtype.ext
    exact e.apply_symm_apply v.1
  · intro w
    apply Subtype.ext
    exact e.symm_apply_apply w.1
  · apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val
  · apply Continuous.subtype_mk
    exact e.continuous.comp continuous_subtype_val

/-- The sphere of complex columns of dimension at least two is simply
connected, by the checked real-rank greater-than-two sphere theorem. -/
theorem simplyConnectedSpace_unitColumns (n : ℕ) (hn : 1 ≤ n) :
    SimplyConnectedSpace (UnitColumns n) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (1 + n))) =
      2 * (1 + n) := by
    rw [finrank_real_of_complex]
    simp
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℂ (Fin (1 + n))) := by
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 2 < 2 * (1 + n))
  exact (unitColumnSphereHomeomorph n).toHomotopyEquiv.simplyConnectedSpace
    (hY := TauCeti.simplyConnectedSpace_sphere hrank 0 zero_le_one)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUUnitColumnSphere
