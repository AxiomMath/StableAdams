module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RetractivePushoutFiberCollapse
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.RealizedDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Pieces
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.SlicedSubcomplex
open StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

def fibrePushoutHomeoOfEq (D : Diagram.{u}) [T2Space D.B] (b : D.B)
    (hi : Function.Injective D.i) (S : Set (D.FE b)) (hS : S = fibreCollapseSet D b) :
    pushP (collapseAttach _ S) ≃ₜ D.FQ b := by
  subst hS
  exact fibrePushoutHomeo D b hi

theorem fibrePushoutHomeoOfEq_left (D : Diagram.{u}) [T2Space D.B] (b : D.B)
    (hi : Function.Injective D.i) (S : Set (D.FE b)) (hS : S = fibreCollapseSet D b)
    (x : D.FE b) : (fibrePushoutHomeoOfEq D b hi S hS (Pushout.inB _ x)).1 = D.q x.1 := by
  subst hS
  rfl

theorem fibrePushoutHomeoOfEq_point (D : Diagram.{u}) [T2Space D.B] (b : D.B)
    (hi : Function.Injective D.i) (S : Set (D.FE b)) (hS : S = fibreCollapseSet D b) :
    (fibrePushoutHomeoOfEq D b hi S hS (Pushout.inX _ PUnit.unit)).1 = D.s b := by
  subst hS
  rfl

variable {G : GradedGamma.{u}} (X : RigS G) {m n k : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
  (σ : ((X.sec m I).obj (zeroRS m)).nonDegenerate k)
  (b : stdSimplex ℝ (Fin (k + 1))) (hb : ∀ j, 0 < b j)

include hb in
theorem actualCollapseSet_eq :
    (SharpRetractive.collapseIdx d I U).sup
      (fun c => carrier (rretr X I U) σ b (SharpRetractive.piece (X.sec m I) U c)) =
      fibreCollapseSet (Rigid.diagram X d I U) (RealizationPiZero.simplex σ.1 b) := by
  rw [← slicedCarrier_finset_sup _ (rretr X I U) σ b hb]
  rw [← SharpRetractive.rUnion_eq_sup d I U X]
  rfl

def actualTargetHomeo :
    pushP (collapseAttach (ActualFibre (rretr X I U) σ b)
      ((SharpRetractive.collapseIdx d I U).sup
        (fun c => carrier (rretr X I U) σ b (SharpRetractive.piece (X.sec m I) U c)))) ≃ₜ
      ActualFibre (rQuotProj X d I U) σ b := by
  exact fibrePushoutHomeoOfEq (Rigid.diagram X d I U) (RealizationPiZero.simplex σ.1 b)
    (Rigid.incl_injective X d I U) _ (actualCollapseSet_eq X d I U σ b hb)

theorem actualTargetHomeo_left (x : ActualFibre (rretr X I U) σ b) :
    (actualTargetHomeo X d I U σ b hb (Pushout.inB _ x)).1 =
      SSet.toTop.map (rQuotMap X d I U) x.1 := by
  exact fibrePushoutHomeoOfEq_left (Rigid.diagram X d I U) (RealizationPiZero.simplex σ.1 b)
    (Rigid.incl_injective X d I U) _ (actualCollapseSet_eq X d I U σ b hb) x

theorem actualTargetHomeo_point :
    (actualTargetHomeo X d I U σ b hb (Pushout.inX _ PUnit.unit)).1 =
      SSet.toTop.map (rQuotSec X d I U) (RealizationPiZero.simplex σ.1 b) := by
  exact fibrePushoutHomeoOfEq_point (Rigid.diagram X d I U) (RealizationPiZero.simplex σ.1 b)
    (Rigid.incl_injective X d I U) _ (actualCollapseSet_eq X d I U σ b hb)

def actualFibreCollapseComparison :=
  ((actualTargetHomeo X d I U σ b hb) : C(_, ActualFibre (rQuotProj X d I U) σ b)).comp
    (slicedCollapseCounit (SharpRetractive.collapseIdx d I U) (rretr X I U) σ b hb
      (SharpRetractive.piece (X.sec m I) U))

theorem actualFibreCollapseComparison_weak :
    IsWeakHomotopyEquivalence (actualFibreCollapseComparison X d I U σ b hb) :=
  (isWeak_of_homeomorph _).comp
    (slicedCollapseCounit_weak (SharpRetractive.collapseIdx d I U) (rretr X I U) σ b hb
      (SharpRetractive.piece (X.sec m I) U))

theorem actualFibreCollapseComparison_left
    (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (ActualFibre (rretr X I U) σ b)))) :
    (actualFibreCollapseComparison X d I U σ b hb (Pushout.inB _ x)).1 =
      SSet.toTop.map (rQuotMap X d I U)
        (sSetTopAdj.counit.app (TopCat.of (ActualFibre (rretr X I U) σ b)) x).1 := by
  change (actualTargetHomeo X d I U σ b hb
    (slicedCollapseCounit (SharpRetractive.collapseIdx d I U) (rretr X I U) σ b hb
      (SharpRetractive.piece (X.sec m I) U) (Pushout.inB _ x))).1 = _
  rw [slicedCollapseCounit_left, actualTargetHomeo_left]

theorem actualFibreCollapseComparison_point :
    (actualFibreCollapseComparison X d I U σ b hb (Pushout.inX _ PUnit.unit)).1 =
      SSet.toTop.map (rQuotSec X d I U) (RealizationPiZero.simplex σ.1 b) := by
  change (actualTargetHomeo X d I U σ b hb
    (slicedCollapseCounit (SharpRetractive.collapseIdx d I U) (rretr X I U) σ b hb
      (SharpRetractive.piece (X.sec m I) U) (Pushout.inX _ PUnit.unit))).1 = _
  rw [slicedCollapseCounit_point, actualTargetHomeo_point]

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
