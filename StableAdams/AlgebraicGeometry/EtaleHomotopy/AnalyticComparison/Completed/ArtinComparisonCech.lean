module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech component map on the poset of simplicial rigid covers

Let `X` be a simplicial scheme over `Spec ℂ` with locally noetherian terms. The poset model `PS` of
its simplicial rigid covers is cofiltered (`isCofiltered_PS`). `compPS X` is the component map
`singCechComp` of the singular Čech object, with components `Sing(C(U)^{an}) ⟶ π₀ C(U)`, restricted
to `PS` along `fromSkeleton`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim SimplicialRigidHypercover

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

instance isCofiltered_PS : IsCofiltered (PS ℂ (Xs X)) :=
  have : ∀ n : SimplexCategory, IsLocallyNoetherian ((Xs X).obj (op n)) := fun _ => inferInstance
  IsCofiltered.of_equivalence (skeletonEquivalence _).symm

/-- The component map of the singular Čech object on the poset model. -/
abbrev compPS : fromSkeleton _ ⋙ SimplicialRigidCover.singCech ℂ X ⟶
    fromSkeleton _ ⋙ SimplicialRigidCover.rigidCechType ℂ (Xs X) :=
  Functor.whiskerLeft (fromSkeleton _) SimplicialRigidCover.singCechComp

variable (p : ℕ) [Fact p.Prime]

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
