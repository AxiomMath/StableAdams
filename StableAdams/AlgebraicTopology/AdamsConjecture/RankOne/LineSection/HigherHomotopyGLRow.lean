module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeToSphereBar
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.MatrixBar
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.LineBarHigherHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.MatrixBarDeterminant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.RankOneFiberDegree
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

theorem matrixBarRankOne_piHigher_subsingleton (m k : ℕ) (hm : m = 1)
    (x : SSet.toTop.obj (singBar (MatrixUnits m))) :
    Subsingleton (HomotopyGroup (Fin (k+3)) _ x) := by
  subst m
  let e := (TopCat.homeoOfIso (SSet.toTop.mapIso matrixBarDet_rankOneIso)).toHomotopyEquiv
  let h := singBarUnitsPiHigher_subsingleton k (e.toFun x)
  exact (homotopyEquivHomotopyGroupMulEquiv e x (k+3)).injective.subsingleton

theorem placMarkedGLZero_rankOne_piHigher_subsingleton (J : Vec 1) (hJ : Iv J 0 = 1)
    (k : ℕ) (x : SSet.toTop.obj (SR.obj (markedGLSection 1 J (zeroRS 1)))) :
    Subsingleton (HomotopyGroup (Fin (k+3)) _ x) := by
  have hj : J ≠ zv (FinPt.of 1) := by
    rintro rfl
    exact Nat.zero_ne_one hJ
  let y := placMarkedGLZero_matrixBarPt J hj x
  have := matrixBarRankOne_piHigher_subsingleton _ k hJ y
  exact (placMarkedGLZero_matrixBarPiEquiv J hj (k+1) x).injective.subsingleton

end StableAdams.PLocalStableAdamsConjecture
