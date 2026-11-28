module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.MatrixBar
public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.MatrixBarComparison
public import StableAdams.Tactic.Extensions

@[expose] public section
open StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
open StableAdams.RankOneFiberDegree StableAdams.ConnectiveComplexKTheory.GammaBar
namespace StableAdams.PLocalStableAdamsConjecture

theorem placMarkedGLZero_piTwo_torsionFree (J : Vec 1) (hc : J ≠ GradedPermCat.zv (FinPt.of 1))
    (hm : 1 ≤ Iv J 0) (x : SSet.toTop.obj (SR.obj (markedGLSection 1 J (zeroRS 1)))) :
    ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin 2) _ x), s • v = 0 → v = 0 := by
  intro s hs v hv
  let e := (placMarkedGLZero_matrixBarPiEquiv J hc 0 x).toAdditive
  apply e.injective
  rw [map_zero]
  apply placMatrixBar_piTwo_torsionFree _ hm _ s hs
  rw [← map_zsmul, hv, map_zero]

end StableAdams.PLocalStableAdamsConjecture
