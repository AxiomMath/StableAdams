module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# An adapter interface for the singular Čech object

Let `X : SimplicialObject (Over Spec ℂ)` have locally noetherian terms.
`SingularCechIdentification X T ρT τT` packages an isomorphism `e : analyticSc ≅ T` intertwining
the component maps and the augmentations. `SingularCechIdentification.μ'_τ` and
`SingularCechIdentification.μ'_ρ` prove that the comparison
`μ ≫ cover₀ ⋙ e.hom : S_h ⟶ cover₀ ⋙ T` commutes with `ρT` and `τT`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌)) (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

variable {X x₀ hx₀}

/-! ### The adapter interface to a singular Čech object -/

variable (X)

/-- **An identification of the singular Čech middle object** with a given functor `T`,
intertwining the component maps and the augmentations. -/
structure SingularCechIdentification (T : SimplicialRigidCover ℂ (Xs X) ⥤ SSet.{0})
    (ρT : T ⟶ SimplicialRigidCover.rigidCechType ℂ (Xs X))
    (τT : T ⟶ (Functor.const _).obj (singX ptFunctor X)) where
  /-- The identification. -/
  e : analyticSc ℂ X ≅ T
  hρ : e.hom ≫ ρT = analyticρc ℂ X
  hτ : e.hom ≫ τT = analyticτc ℂ X

variable {X}

namespace SingularCechIdentification

variable {T : SimplicialRigidCover ℂ (Xs X) ⥤ SSet.{0}}
  {ρT : T ⟶ SimplicialRigidCover.rigidCechType ℂ (Xs X)}
  {τT : T ⟶ (Functor.const _).obj (singX ptFunctor X)} (A : SingularCechIdentification X T ρT τT)

/-- The comparison into the identified object. -/
def μ' : analyticSh ℂ X ⟶ SimplicialRigidHypercover.cover₀ ⋙ T :=
  analyticμ ℂ X ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀ A.e.hom

/-- **The transported comparison commutes with the augmentations.** -/
theorem μ'_τ : A.μ' ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀ τT = analyticτh ℂ X := by
  rw [μ', Category.assoc, ← Functor.whiskerLeft_comp, A.hτ]
  exact analyticμ_τ ℂ X

/-- **The transported comparison commutes with the component maps.** -/
theorem μ'_ρ : A.μ' ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀ ρT =
    analyticρh ℂ X ≫ SimplicialRigidHypercover.toCech ℂ (Xs X) := by
  rw [μ', Category.assoc, ← Functor.whiskerLeft_comp, A.hρ]
  exact analyticμ_ρ ℂ X

end SingularCechIdentification

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
