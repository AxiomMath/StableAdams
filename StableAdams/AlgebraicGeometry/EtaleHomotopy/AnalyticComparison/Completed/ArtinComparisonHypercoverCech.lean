module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.SingularCechModel
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.CechRow
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowHypercover
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech component map on pointed rigid hypercovers

Over the pointed rigid hypercovers `V` of `X`:

* `ρ_V : S_h(V) ⟶ π₀ diag V` (the component map);
* `τ : π₀ diag V ⟶ π₀ C(rep G₀ V)`, the hypercover/Čech comparison, whose ♮-tower map is
  Proposition 8.2 (`τPro`);
* `μS_V : S_h(V) ⟶ Sing C(G₀ V)^{an}`, the comparison of middle objects;
* the Čech component map restricted along `G₀`, `compMid`.

These satisfy `μS ≫ compMid = ρ ≫ τ` (`μS_comp`). Every `μS_V` is a weak equivalence
(`isWeak_μS_app`). `augMid` is the augmentation of the singular Čech object, restricted along `G₀`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim SimplicialZigzag SimplicialRigidHypercover

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- The augmentation of the singular Čech object restricted to `HRRₚ(X)`. -/
def augMid : G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X ⟶
    (Functor.const (SimplicialRigidHypercover ℂ (Xs X))).obj ((singBisimp ⋙ bisimplicialDiag).obj X) where
  app S := (SimplicialRigidCover.singCechAug (Ω := ℂ) (Xo := X)).app ((fromSkeleton _).obj ((G₀ ℂ (Xs X)).obj S))
  naturality _ _ _ := (SimplicialRigidCover.singCechAug (Ω := ℂ) (Xo := X)).naturality _

/-- The Čech component map restricted to `HRRₚ(X)` (the map whose `holim` is `alphaMid`). -/
abbrev compMid : G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X ⟶ G₀ ℂ (Xs X) ⋙ retS ℂ (Xs X) :=
  Functor.whiskerLeft (G₀ ℂ (Xs X)) (compPS X)

/-- **The comparison of middle objects is an objectwise weak equivalence.** -/
theorem isWeak_μS_app (V : SimplicialRigidHypercover ℂ (Xs X)) :
    SSetW.IsWeakEquivalence ((μS X).app V) := by
  have h : SSetW.IsWeakEquivalence ((μS X).app V ≫
      (SimplicialRigidCover.singCechAug (Ω := ℂ) (Xo := X)).app ((fromSkeleton _).obj ((G₀ ℂ (Xs X)).obj V))) := by
    have := congrArg (fun φ => NatTrans.app φ V) (μS_aug X)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at this
    rw [this]
    exact analyticDescentWE X V
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeak_singCechAug X _) h

variable (p : ℕ) [Fact p.Prime]

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
