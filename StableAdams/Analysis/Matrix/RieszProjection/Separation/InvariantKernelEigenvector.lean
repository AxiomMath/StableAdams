module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# An ordinary eigenvector inside a nonzero invariant matrix kernel

If complex matrices commute and one is singular, the latter's kernel
contains an ordinary eigenvector of the former. This avoids a generalized
eigenspace decomposition in the nonnormal Riesz separation argument.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open scoped Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A singular matrix commuting with `A` has a nonzero kernel vector that
is also an ordinary eigenvector of `A`. -/
theorem exists_eigenvector_in_commuting_kernel
    (A B : Matrix κ κ ℂ)
    (hAB : A * B = B * A) (hB : ¬ IsUnit B) :
    ∃ (a : ℂ) (v : κ → ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = 0 := by
  let K : Submodule ℂ (κ → ℂ) := LinearMap.ker B.mulVecLin
  have hK : K ≠ ⊥ := by
    intro hzero
    have hinj : Function.Injective B.mulVecLin :=
      LinearMap.ker_eq_bot.mp hzero
    exact hB (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  have hcomm : ∀ v : κ → ℂ, B *ᵥ (A *ᵥ v) = A *ᵥ (B *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hAB]
  have hinv : ∀ v ∈ K, A.mulVecLin v ∈ K := by
    intro v hv
    change B *ᵥ (A *ᵥ v) = 0
    change B *ᵥ v = 0 at hv
    rw [hcomm, hv, Matrix.mulVec_zero]
  let f : Module.End ℂ K := A.mulVecLin.restrict hinv
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  let v : κ → ℂ := w.val
  have hv0 : v ≠ 0 := by
    intro hzero
    apply hw.2
    apply Subtype.ext
    exact hzero
  have hAv : A *ᵥ v = a • v := by
    have heq := congrArg (fun y : K => (y : κ → ℂ)) hw.apply_eq_smul
    simpa [f, v] using heq
  have hBv : B *ᵥ v = 0 := w.property
  exact ⟨a, v, hv0, hAv, hBv⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
