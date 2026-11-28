module

public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.UnitaryGroup.CentralizerPath
import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Unitary paths in a finite complex projection stabilizer

Polar normalization turns an invertible path commuting with a fixed
orthogonal projection into a unitary path commuting with that projection.
The endpoints remain unchanged when they are already unitary.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Unitary finite matrices commuting with a fixed projection. -/
abbrev UnitaryCentralizer {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :=
  {U : Matrix (Fin n) (Fin n) ℂ //
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * R = R * U}

/-- The identity unitary belongs to every centralizer. -/
def unitaryCentralizerOne {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    UnitaryCentralizer R := by
  refine ⟨1, ?_⟩
  simp

private def invertibleCentralizerOne {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : InvertibleCentralizer R := by
  refine ⟨1, ?_⟩
  simp

private def UnitaryCentralizer.toInvertible {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℂ} (U : UnitaryCentralizer R) :
    InvertibleCentralizer R :=
  ⟨U.1, Matrix.isUnit_det_of_right_inverse U.2.2.1, U.2.2.2⟩

/-- The polar factor fixes a matrix that is already unitary. -/
theorem polarUnitary_eq_self_of_unitary {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    polarUnitary U = U := by
  simp [polarUnitary, hU, CFC.sqrt_one]

/-- Every unitary in the centralizer of a finite orthogonal projection is
joined to the identity through unitaries in the same centralizer. -/
theorem unitaryCentralizer_joined {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : IsStarProjection R)
    (U : UnitaryCentralizer R) :
    Joined (unitaryCentralizerOne R) U := by
  obtain ⟨γ⟩ := invertibleCentralizer_joined R
    (invertibleCentralizerOne R) U.toInvertible
  let F : unitInterval → UnitaryCentralizer R := fun t =>
    ⟨polarUnitary (γ t).1,
      ⟨polarUnitary_conjTranspose_mul _ (γ t).2.1,
       polarUnitary_mul_conjTranspose _ (γ t).2.1,
       polarUnitary_mul_projection _ R R (γ t).2.1 hR hR (γ t).2.2⟩⟩
  have hF : Continuous F := by
    have hγ : Continuous (fun t => ((γ t : InvertibleCentralizer R) :
        Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_subtype_val.comp γ.continuous
    exact Continuous.subtype_mk
      (continuous_polarUnitary _ hγ (fun t => (γ t).2.1)) _
  refine ⟨Path.mk ⟨F, hF⟩ ?_ ?_⟩
  · apply Subtype.ext
    change polarUnitary ((γ 0).1) = 1
    rw [γ.source]
    exact polarUnitary_eq_self_of_unitary 1 (by simp)
  · apply Subtype.ext
    change polarUnitary ((γ 1).1) = U.1
    rw [γ.target]
    exact polarUnitary_eq_self_of_unitary U.1 U.2.1

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
