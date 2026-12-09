module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic hypercover middle object for complex simplicial schemes

The generic construction `StableAdams.EtaleHomotopyType.AnalyticMiddle` is applied to the analytic
point-space functor `StableAdams.AlgebraicPermutativeCategories.ptFunctor : Over Spec ℂ ⥤ TopCat`. In that functor the points of
`Y ⟶ Spec ℂ` are the `ℂ`-points `Spec ℂ ⟶ Y` with the analytic topology.

* `ptToScheme`: a `ℂ`-point goes to its image point. This is continuous from the analytic to the
  Zariski topology (from `StableAdams.AlgebraicPermutativeCategories.isOpen_setOf_mem`) and natural (`ptκ`).
* `analyticSh X`: Friedlander's middle object `S_h(X)(V)_k = Sing_k (V_{k,k}^{an})` on pointed
  rigid hypercoverings `V` of `X_• ⋙ Over.forget`.
* `analyticSc X`: the singular Čech middle object `Sing_k (C_k(U)^{an})`, where
  `C_k(U) = U_k ×_{X_k} ⋯ ×_{X_k} U_k` has `k + 1` factors.
* `analyticτh`, `analyticτc`: the analytic augmentations to `singX = diag Sing (X^{an})`.
  `singX_eq` shows `singX` is `(singBisimp ⋙ bisimplicialDiag).obj X`.
* `analyticρh`, `analyticρc`: the component maps to the rigid hypercover and rigid Čech types.
* `analyticμ`, with `analyticμ_τ` and `analyticμ_ρ`: the natural comparison of the two middle
  objects, commuting with both the augmentations and the component maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

/-- The image point of a `ℂ`-point. -/
def ptToScheme (Y : Over SpecC) : C(ptFunctor.obj Y, Y.left) where
  toFun x := (x : Pt Y.hom).1 default
  continuous_toFun := by
    rw [continuous_def]
    intro O hO
    exact isOpen_setOf_mem Y.hom ⟨O, hO⟩

/-- **The natural continuous point map** from analytic points to the Zariski space. -/
def ptκ : ptFunctor ⟶ Over.forget SpecC ⋙ Scheme.forgetToTop where
  app Y := TopCat.ofHom (ptToScheme Y)
  naturality Y Y' f := by
    ext x
    change ((x : Pt Y.hom).1 ≫ f.left) default = f.left ((x : Pt Y.hom).1 default)
    rfl

variable (Ω : Type) [Field Ω] (X : SimplicialObject (Over SpecC))
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **Friedlander's analytic hypercover middle object** `V ↦ (k ↦ Sing_k (V_{k,k}^{an}))`. -/
abbrev analyticSh : SimplicialRigidHypercover Ω (Xs X) ⥤ SSet.{0} := Sh ptFunctor Ω X

/-- **The analytic singular Čech middle object** `U ↦ (k ↦ Sing_k (C_k(U)^{an}))`. -/
abbrev analyticSc : SimplicialRigidCover Ω (Xs X) ⥤ SSet.{0} := Sc ptFunctor Ω X

/-- The target of the augmentations is the diagonal singular simplicial set of `X`. -/
theorem singX_eq : singX ptFunctor X = (singBisimp ⋙ bisimplicialDiag).obj X := rfl

/-- **The analytic augmentation** `τ : S_h(V) ⟶ diag Sing (X^{an})`. -/
abbrev analyticτh := τh ptFunctor Ω X

/-- The analytic augmentation of the singular Čech middle object. -/
abbrev analyticτc := τc ptFunctor Ω X

/-- **The component map** `ρ : S_h(V) ⟶ π₀(diag V)`. -/
abbrev analyticρh := ρh Ω X ptκ

/-- The component map of the singular Čech middle object. -/
abbrev analyticρc := ρc Ω X ptκ

/-- **The comparison of the analytic middle objects.** -/
abbrev analyticμ := μ ptFunctor Ω X

theorem analyticμ_τ : analyticμ Ω X ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀
    (analyticτc Ω X) = analyticτh Ω X := μ_τ ptFunctor Ω X

theorem analyticμ_ρ : analyticμ Ω X ≫ Functor.whiskerLeft SimplicialRigidHypercover.cover₀
    (analyticρc Ω X) = analyticρh Ω X ≫ SimplicialRigidHypercover.toCech Ω (Xs X) :=
  μ_ρ Ω X ptκ

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
