module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RetractivePushoutFiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Basic
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient.Rigid

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

def diagram : Diagram.{u} where
  L := SSet.toTop.obj (rUnion X d I U : SSet.{u})
  E := SSet.toTop.obj ((X.sec m I).obj U)
  B := SSet.toTop.obj ((X.sec m I).obj (zeroRS m))
  Q := SSet.toTop.obj (rQuot X d I U)
  i := SSet.toTop.map (rUnion X d I U).ι
  r := SSet.toTop.map (rUnionRetr X d I U)
  q := SSet.toTop.map (rQuotMap X d I U)
  s := SSet.toTop.map (rQuotSec X d I U)
  pE := SSet.toTop.map (rretr X I U)
  pQ := SSet.toTop.map (rQuotProj X d I U)
  pushout := (IsPushout.of_hasPushout (rUnion X d I U).ι (rUnionRetr X d I U)).map SSet.toTop
  q_proj := by rw [← Functor.map_comp, rQuotMap_proj]
  s_proj := by rw [← Functor.map_comp, rQuotSec_proj, CategoryTheory.Functor.map_id]

instance : T2Space (diagram X d I U).B :=
  StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space _

theorem incl_injective : Function.Injective (diagram X d I U).i :=
  (StableAdams.ArithmeticFractureSquare.RealizationIntersections.isClosedEmbedding_toTop_ι (rUnion X d I U)).injective

variable {G' : GradedGamma.{u}} {Y : RigS G'}

end StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient.Rigid
