module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RigidSectionSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.Grade
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit point of a constant simplicial space and the rank-one grading

* `constPt H X`: the constant map from a simplicial space `X` onto the unit point of the constant
  simplicial space `constTop H` of a topological group `H`;
* `Jr = vecI rankOneGrade`: the grading at rank one.
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.RankOneFiberDegree
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
open StableAdams.EtaleHomotopyType.AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.ModP.Et

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal

set_option maxHeartbeats 4000000

/-- The constant map onto the unit point of the constant simplicial space `constTop H`. -/
def constPt (H : Type) [TopologicalSpace H] [Group H] (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) : X ⟶ constTop H where
  app _ := TopCat.ofHom ⟨fun _ => 1, continuous_const⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The grading and support at rank one. -/
abbrev Jr : Fin 1 → ℕ := vecI rankOneGrade

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
