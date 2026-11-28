module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategoryNaturality
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.IsoOfHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reset functor of the forward-May rigid sections

For a graded topological permutative category `P` with pointed labels, under the value-unit
inversion condition, and pointed subsets `S`, `R` of `𝐧`, the rigid reset functor
`resetMayF : rigidMay P n I S ⟶ rigidMay P n I R` is the coordinate retraction `cRetrF` transported
along the coordinate functors `mayCoordFunctor` of the two rigid sections: singleton coordinates
outside `R` are reset to the basepoint, higher coordinates and labels are kept.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.RigidSubset CategoryTheory MonoidalCategory
  Finset

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### The reset functor -/

section Functor

variable (P : GradedTPC.{0}) {n : ℕ} (I : JJ n → ℕ)
  (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels P) (hWY : IsWeakHausdorff (YP P n I)) (hWM : IsWeakHausdorff (MP P n I))

/-- **The rigid reset functor** `𝒜_I^S(𝐧) ⟶ 𝒜_I^R(𝐧)` on forward-May rigid sections: singleton
coordinates outside `R` reset to the basepoint, higher coordinates and all labels retained. -/
def resetMayF (S R : RigidSubset (Fin (n + 1)) 0) : ContArrowFunctor (rigidMay P n I S) (rigidMay P n I R) :=
  ((mayCoordFunctor (S := S) hV hpt hWY hWM).comp (cRetrF n I P hpt hWY hWM S R)).comp
    (inverseOf (mayCoordFunctor (S := R) hV hpt hWY hWM) (obHomeo hV) (morHomeo hV hpt)
      (fun _ => rfl) (fun _ => rfl))

end Functor

end StableAdams.ConnectiveComplexKTheory.Graded
