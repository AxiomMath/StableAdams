module

public import StableAdams.Topology.Algebra.UnitaryGroup.Determinant
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Determinant-one finite unitary matrices and Mathlib special unitary matrices

The local subtype used by literal S² clutching loops has both adjoint
inverse equations. Mathlib's special unitary group uses one of those
conditions and determinant one. These define homeomorphic matrix subtypes.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

/-- The determinant-one subtype of the finite unitary matrices used for
literal equatorial clutching. -/
abbrev DeterminantOneUnitaryMatrices (n : ℕ) : Type :=
  {U : UnitaryMatrices n // U.detCircle = 1}

/-- Forget the redundant second unitary equation and view a local
unitary matrix as an element of Mathlib's special unitary group. -/
def determinantOneToSpecialUnitary (n : ℕ)
    (U : DeterminantOneUnitaryMatrices n) :
    Matrix.specialUnitaryGroup (Fin n) ℂ := by
  refine ⟨U.1.1, (Matrix.mem_specialUnitaryGroup_iff).2 ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff'.2
    simpa only [Matrix.star_eq_conjTranspose] using U.1.2.1
  · have h := congrArg (fun z : Circle => (z : ℂ)) U.2
    exact h

/-- Retain both adjoint inverse equations when moving from Mathlib's
special unitary subtype to the local finite-unitary subtype. -/
def specialUnitaryToDeterminantOne (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    DeterminantOneUnitaryMatrices n := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp U.2)
  refine ⟨⟨U.1, ?_⟩, ?_⟩
  · constructor
    · simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp h.1)
    · simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp h.1)
  · apply Circle.ext
    exact h.2

/-- The two determinant-one finite-unitary subtypes are homeomorphic. -/
def determinantOneUnitaryHomeomorph (n : ℕ) :
    DeterminantOneUnitaryMatrices n ≃ₜ
      Matrix.specialUnitaryGroup (Fin n) ℂ where
  toFun := determinantOneToSpecialUnitary n
  invFun := specialUnitaryToDeterminantOne n
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv U := by
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
