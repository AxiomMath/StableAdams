module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SingularComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.SharpRetractive

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SingularQuotient

variable {m n : ℕ} (F : RS m ⥤ SSet.{u})
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

def totalComparison :
    SSet.toTop.obj (quotient (singularDiagram F) d I U) ⟶
      SSet.toTop.obj (quotient F d I U) :=
  SSet.toTop.map (quotientComparison F d I U) ≫
    sSetTopAdj.counit.app (SSet.toTop.obj (quotient F d I U))

theorem totalComparison_weak :
    IsWeakHomotopyEquivalence (totalComparison F d I U).hom :=
  (KanQuillen.isWeakHomotopyEquivalence_counit _).comp (weak_quotientComparison F d I U)

theorem totalComparison_projection :
    totalComparison F d I U ≫ SSet.toTop.map (quotientProjection F d I U) =
      SSet.toTop.map (quotientProjection (singularDiagram F) d I U) ≫
        sSetTopAdj.counit.app (SSet.toTop.obj (F.obj (zeroRS m))) := by
  have hn := sSetTopAdj.counit.naturality (SSet.toTop.map (quotientProjection F d I U))
  change SSet.toTop.map (singReal.map (quotientProjection F d I U)) ≫
    sSetTopAdj.counit.app (SSet.toTop.obj (F.obj (zeroRS m))) =
      sSetTopAdj.counit.app (SSet.toTop.obj (quotient F d I U)) ≫
        SSet.toTop.map (quotientProjection F d I U) at hn
  rw [totalComparison, Category.assoc, ← hn,
    ← Category.assoc, ← SSet.toTop.map_comp, quotientComparison_projection]

theorem totalComparison_quotientMap :
    SSet.toTop.map (quotientMap (singularDiagram F) d I U) ≫ totalComparison F d I U =
      sSetTopAdj.counit.app (SSet.toTop.obj (F.obj U)) ≫
        SSet.toTop.map (quotientMap F d I U) := by
  rw [totalComparison, ← Category.assoc, ← SSet.toTop.map_comp, quotientMap_comparison]
  exact sSetTopAdj.counit.naturality _

theorem totalComparison_section :
    SSet.toTop.map (quotientSection (singularDiagram F) d I U) ≫ totalComparison F d I U =
      sSetTopAdj.counit.app (SSet.toTop.obj (F.obj (zeroRS m))) ≫
        SSet.toTop.map (quotientSection F d I U) := by
  rw [totalComparison, ← Category.assoc, ← SSet.toTop.map_comp, quotientSection_comparison]
  exact sSetTopAdj.counit.naturality _

end StableAdams.ArithmeticFractureSquare.SingularQuotient
