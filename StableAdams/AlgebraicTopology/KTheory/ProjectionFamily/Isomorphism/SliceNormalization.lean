module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.ContractibleFactor
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalize a finite projection frame at a parameter slice

When a projection over `X × Y` restricts at `y₀` to `R` over `X`, any
isomorphism from it to the pullback of `R` can be postcomposed with its
own inverse at `y₀`. The resulting frame is the identity partial isometry
on `R` at the selected slice. This is a finite matrix construction and
requires no chosen basis for the image of `R`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso

open scoped Matrix

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {n : ℕ}

/-- An isomorphism from a family to its chosen slice restricts to an
automorphism of the slice projection. -/
def atParameterSlice
    {P : ProjectionFamily (X × Y) (Fin n)}
    {R : ProjectionFamily X (Fin n)}
    (y₀ : Y) (hP : ∀ x : X, P (x, y₀) = R x)
    (e : ProjectionIso P
      (R.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Y)))) :
    ProjectionIso R R where
  hom x := e.hom (x, y₀)
  continuous_hom :=
    e.continuous_hom.comp (continuous_id.prodMk continuous_const)
  adjoint_mul x := by
    rw [e.adjoint_mul]
    exact hP x
  mul_adjoint x := by
    simpa [ProjectionFamily.parameterFirst, ProjectionFamily.pullback_apply]
      using e.mul_adjoint (x, y₀)

/-- Correct a frame by its basepoint automorphism so that its restriction
at `y₀` is the identity on the slice projection. -/
def normalizeAtParameterSlice
    {P : ProjectionFamily (X × Y) (Fin n)}
    {R : ProjectionFamily X (Fin n)}
    (y₀ : Y) (hP : ∀ x : X, P (x, y₀) = R x)
    (e : ProjectionIso P
      (R.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Y)))) :
    ProjectionIso P
      (R.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Y))) :=
  e.trans ((atParameterSlice y₀ hP e).symm.pullback
    (ProjectionFamily.parameterFirst (X := X) (Y := Y)))

/-- The corrected frame is literally the identity partial isometry on the
chosen finite projection at the selected parameter slice. -/
theorem normalizeAtParameterSlice_apply_basepoint
    {P : ProjectionFamily (X × Y) (Fin n)}
    {R : ProjectionFamily X (Fin n)}
    (y₀ : Y) (hP : ∀ x : X, P (x, y₀) = R x)
    (e : ProjectionIso P
      (R.pullback (ProjectionFamily.parameterFirst (X := X) (Y := Y))))
    (x : X) :
    (normalizeAtParameterSlice y₀ hP e).hom (x, y₀) = R x := by
  change ((atParameterSlice y₀ hP e).hom x)ᴴ * e.hom (x, y₀) = R x
  exact (atParameterSlice y₀ hP e).adjoint_mul x

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.ProjectionIso
