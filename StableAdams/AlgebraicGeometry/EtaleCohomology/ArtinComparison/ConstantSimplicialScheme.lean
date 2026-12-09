module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Constant
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant simplicial scheme of a complex scheme

Let `Y` be a locally noetherian scheme over `Spec ℂ`.

* `cY Y`: the constant simplicial scheme on `Y`, with locally noetherian terms
  (`cY_isLocallyNoetherian`);
* `cE Y : HRRₚ(Y) ⥤ HRRₚ(cY)`, the functor of the equivalence
  `SimplicialRigidHypercover.constEquiv`.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable (k : Type) [Field k] (Y : Over StableAdams.AlgebraicPermutativeCategories.SpecC) [IsLocallyNoetherian Y.left]
  (hres : ∀ z : Y.left, Nonempty (Y.left.residueField z ⟶ CommRingCat.of ℂ))

/-- The constant simplicial scheme over `Spec ℂ`. -/
abbrev cY : SimplicialObject (Over StableAdams.AlgebraicPermutativeCategories.SpecC) :=
  (SimplicialObject.const (Over StableAdams.AlgebraicPermutativeCategories.SpecC)).obj Y

instance cY_isLocallyNoetherian (n : SimplexCategoryᵒᵖ) :
    IsLocallyNoetherian ((LiftOver.Xs (cY Y)).obj n) :=
  inferInstanceAs (IsLocallyNoetherian Y.left)

/-- `HRRₚ(Y) ⥤ HRRₚ(cY)`. -/
abbrev cE : PointedRigidHypercover ℂ Y.left ⥤ SimplicialRigidHypercover ℂ (LiftOver.Xs (cY Y)) :=
  (SimplicialRigidHypercover.constEquiv ℂ Y.left).functor

attribute [local instance] HasExt.standard

end SheafCech

end StableAdams.EtaleHomotopyType
