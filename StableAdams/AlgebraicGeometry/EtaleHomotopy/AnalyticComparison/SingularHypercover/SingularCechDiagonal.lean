module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.ProObject
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular Čech middle object is the singular Čech diagonal

For a simplicial scheme `X` over `Spec ℂ` and a field `Ω`, the analytic singular Čech middle object
`analyticSc Ω X` (`U ↦ (k ↦ Sing_k (C_k(U)^{an}))`) and `singCech Ω X` are built from the
same `(k+1)`-fold wide pullback of the degree-`k` total cover over `X_k`, lying over `Spec ℂ`
through `WidePullback.base`.

* `scSingCechIso`: the natural isomorphism `analyticSc Ω X ≅ singCech Ω X`.
* `scSingCechIso_comp`: it intertwines the component maps. The two component maps evaluate a
  singular simplex at different points of the simplex, and `simplexComp_eq` shows that this does
  not change the component.
* `scSingCechIso_aug`: it intertwines the augmentations to `diag Sing (X^{an})`.
* `scAdapter`: the resulting `SingularCechIdentification` at `Ω = ℂ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (Ω : Type) [Field Ω] (X : SimplicialObject (Over SpecC))
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **The two singular Čech middle objects agree**: `analyticSc Ω X ≅ singCech Ω X`. -/
def scSingCechIso : analyticSc Ω X ≅ SimplicialRigidCover.singCech Ω X :=
  NatIso.ofComponents (fun U => Iso.refl ((analyticSc Ω X).obj U)) (fun f => rfl)

/-- **The identification intertwines the component maps.** -/
theorem scSingCechIso_comp :
    (scSingCechIso Ω X).hom ≫ SimplicialRigidCover.singCechComp = analyticρc Ω X := by
  ext U k σ
  exact StableAdams.AlgebraicPermutativeCategories.simplexComp_eq _ k σ ⟨Convexity.StdSimplex.single 0⟩

/-- **The identification intertwines the augmentations.** -/
theorem scSingCechIso_aug :
    (scSingCechIso Ω X).hom ≫ SimplicialRigidCover.singCechAug = analyticτc Ω X := by
  ext U k σ
  rfl

/-- **The singular Čech adapter** for the singular Čech diagonal. -/
def scAdapter : SingularCechIdentification X (SimplicialRigidCover.singCech ℂ X) SimplicialRigidCover.singCechComp
    SimplicialRigidCover.singCechAug where
  e := scSingCechIso ℂ X
  hρ := scSingCechIso_comp ℂ X
  hτ := scSingCechIso_aug ℂ X

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
