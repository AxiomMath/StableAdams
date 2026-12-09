module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeToSphereBar
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.ZeroSection
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.ZigzagHomotopyEquivalence
public import StableAdams.Topology.CWComplex.Whitehead.MappingCylinderDeformation
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CWType
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.RankOneFiberDegree StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private def glRealEquiv {A B : SSet.{1}} (f : C(SSet.toTop.obj A, SSet.toTop.obj B))
    (hf : IsCubicalWeakEquivalence f) :=
  (BasedHomotopyInvariance.whitehead_cwType (RealizationCWType.hasCWType_toTop A) (RealizationCWType.hasCWType_toTop B) f hf).choose

/-- The unary marked zero section compared with the singular matrix bar at its actual rank. -/
def placMarkedGLZero_matrixBarEquiv (I : Vec 1) (hc : I ≠ zv (FinPt.of 1)) :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (markedGLSection 1 I (zeroRS 1)))
      (SSet.toTop.obj (singBar (MatrixUnits (Iv I 0)))) :=
  let e₁ := glRealEquiv (topGLMayToGU I hc (zeroRS 1)) (topGLMayToGU_weak I hc (zeroRS 1))
  let e₂ := glRealEquiv (topGLMayToRigid I (zeroRS 1)) (topGLMayToRigid_weak I (zeroRS 1))
  let e₃ := (MixedVarianceBarComparison.ULiftReal.realULiftHomeo.{1,0}
    (rigidGL 1 (Iv I) (Sv (zeroRS 1))).actionCat.singNerve).toHomotopyEquiv
  let e₄ := (ClassicalAdams.Stable.realized_heq _ (RigidGLSphereBundle.isWeakEquivalence_higherRetr (K := GLPlus 1 (Iv I)) (rigidFam 1 (Iv I) (Sv (zeroRS 1))).piβ (continuous_piAction _ _))).choose
  letI := isIso_toPtGL I
  let e₅ := (ClassicalAdams.Stable.realized_heq (toPtGL I).singNerveMap (SSetW.isWeakEquivalence_of_isIso _)).choose
  (((e₁.symm.trans e₂).trans e₃).trans e₄).trans e₅

private abbrev glReal (I : Vec 1) := SSet.toTop.obj (markedGLSection 1 I (zeroRS 1))

/-- Transport a point of the realized singular replacement to the matrix bar. -/
def placMarkedGLZero_matrixBarPt (I : Vec 1) (hc : I ≠ zv (FinPt.of 1))
    (x : SSet.toTop.obj (SR.obj (markedGLSection 1 I (zeroRS 1)))) :=
  (placMarkedGLZero_matrixBarEquiv I hc).toFun ((sSetTopAdj.counit.app (glReal I)).hom x)

/-- Homotopy groups of the replaced marked section at every basepoint, in degrees at least two. -/
def placMarkedGLZero_matrixBarPiEquiv (I : Vec 1) (hc : I ≠ zv (FinPt.of 1))
    (k : ℕ) (x : SSet.toTop.obj (SR.obj (markedGLSection 1 I (zeroRS 1)))) :
    HomotopyGroup (Fin (k + 2)) _ x ≃*
      HomotopyGroup (Fin (k + 2)) _ (placMarkedGLZero_matrixBarPt I hc x) :=
  (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (sSetTopAdj.counit.app (glReal I)).hom (rfl : (sSetTopAdj.counit.app (glReal I)).hom x = _))
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit (glReal I)).2.2 (k + 2) x)).trans
    (homotopyEquivHomotopyGroupMulEquiv (placMarkedGLZero_matrixBarEquiv I hc) _ (k + 2))

end StableAdams.PLocalStableAdamsConjecture
