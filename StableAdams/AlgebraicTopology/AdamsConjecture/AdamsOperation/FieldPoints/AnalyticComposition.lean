module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionReduction
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The coordinate isomorphisms of the analytic nerve space

For a rigid nerve `(J, S)`, with analytic nerve space `topDiag (anAct J S)`:

* `ΘIso`: the model coordinates `Θ`, as an isomorphism from the underlying points of the analytic
  nerve space to the point diagram `ptDiag (oSimpData ℂ J S)` (`isIso_Θ`);
* `anSecIso`: the section coordinates, an isomorphism from the analytic rigid section
  `E0an.obj (rigC PZ CT hRT J S)` to the singular diagonal `diagSing (topDiag (anAct J S))`
  (`E0anRigIso`, `anRigTopIso`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The analytic model coordinates as an isomorphism. -/
abbrev ΘIso : topDiag (anAct J S) ⋙ forget TopCat ≅ ptDiag (oSimpData ℂ J S) :=
  @asIso _ _ _ _ (Θ J S).ptDiagHom (isIso_Θ J S)

/-- The analytic section coordinates as an isomorphism. -/
abbrev anSecIso : E0an.obj (rigC PZ CT hRT J S) ≅ diagSing (topDiag (anAct J S)) :=
  E0anRigIso J S ≪≫ bisimplicialDiag.mapIso (Functor.isoWhiskerRight (anRigTopIso J S) TopCat.toSSet)

end StableAdams.ArithmeticFractureSquare.PointNerve
