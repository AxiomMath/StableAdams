module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.Contractible
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.UnitColumnComplement
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unstabilized complement frames for unit columns on a contractible base

Over a compact contractible space, the orthogonal complement of any
continuous complex unit-column family is actually isomorphic to its
fixed complement at an arbitrary chosen point, in the original finite
matrix size. This supplies the partial isometry needed to lift a disk
filling of a unit-column loop to a unitary matrix filling.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped Matrix

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ContractibleSpace X]

/-- The complement of a continuous unit-column family has an actual
unstabilized finite frame over a compact contractible base. -/
theorem unitColumnComplement_nonemptyProjectionIso (n : ℕ)
    (f : C(X, Fin (1 + n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1)
    (x₀ : X) :
    Nonempty (ProjectionIso
      ((unitColumnComplement n f hf).constantAt x₀)
      (unitColumnComplement n f hf)) :=
  ProjectionFamily.nonempty_projectionIso_constantAt
    (unitColumnComplement n f hf) x₀

/-- Matrix form of the unstabilized frame: the partial isometry has
constant initial projection and the varying complement as final
projection. -/
theorem unitColumnComplement_exists_frame (n : ℕ)
    (f : C(X, Fin (1 + n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1)
    (x₀ : X) :
    ∃ W : X → Matrix (Fin (1 + n)) (Fin (1 + n)) ℂ,
      Continuous W ∧
      (∀ x, (W x)ᴴ * W x =
        1 - Matrix.vecMulVec (f x₀) (star (f x₀))) ∧
      (∀ x, W x * (W x)ᴴ =
        1 - Matrix.vecMulVec (f x) (star (f x))) := by
  obtain ⟨e⟩ := unitColumnComplement_nonemptyProjectionIso n f hf x₀
  exact ⟨e.hom, e.continuous_hom,
    fun x => (e.adjoint_mul x).trans (by simp),
    fun x => (e.mul_adjoint x).trans (by simp)⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
