module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.MatrixBar
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.CoefficientGroups
public import StableAdams.AlgebraicTopology.KTheory.BU.SingularColimit
public import StableAdams.AlgebraicTopology.KTheory.Telescope.LowHomotopyGroup
public import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi1MulEquiv
public import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.MatrixBarComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.KTheory.BU.PathConnected
public import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyStableRange
public import StableAdams.AlgebraicTopology.KTheory.Telescope.HomotopyGroupComponent
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.RankOneFiberDegree
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

variable (I : Vec 1) (hc : I ≠ zv (FinPt.of 1))
  (x : SSet.toTop.obj (SR.obj (markedGLSection 1 I (zeroRS 1))))

def placMarkedGLZero_stagePt : Ginf (Iv I 0) :=
  (sSetTopAdj.counit.app (TopCat.of (Ginf (Iv I 0)))).hom
    ((placMatrixBarToGrassmannian (Iv I 0)).toFun (placMarkedGLZero_matrixBarPt I hc x))

def placMarkedGLZero_stablePiEquiv (k : ℕ) (hk : k + 2 ≤ 2 * Iv I 0) :
    HomotopyGroup (Fin (k + 2)) _ x ≃*
      HomotopyGroup (Fin (k + 2)) BUst (stgSC _ (placMarkedGLZero_stagePt I hc x)) :=
  let m := Iv I 0
  let y := placMarkedGLZero_matrixBarPt I hc x
  let e := placMatrixBarToGrassmannian m
  let b := placMarkedGLZero_stagePt I hc x
  let ε := (sSetTopAdj.counit.app (TopCat.of (Ginf m))).hom
  (((placMarkedGLZero_matrixBarPiEquiv I hc k x).trans
    (homotopyEquivHomotopyGroupMulEquiv e y (k + 2))).trans
    (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k+2)) ε (rfl : ε (e.toFun y) = _))
      ((SingularCounitTriad.isCubicalWeakEquivalence_counit _).2.2 (k+2) _))).trans
    (mapMulEquiv (stgSC m) b (bijective_pi_stgS_stable m (k+1) (by omega) b))

def placMarkedGLZero_kuGeomPiEquiv (k : ℕ) (hk : k + 2 ≤ 2 * Iv I 0) :
    Additive (HomotopyGroup (Fin (k + 2)) _ x) ≃+ kuGeom.stableHomotopyGroup ((k : ℤ) + 2) := by
  let t := telPt (show FrOb from frBase)
  let b := stgSC _ (placMarkedGLZero_stagePt I hc x)
  let e := basepointChangeMulEquiv (PathConnectedSpace.joined b (toStable t)).somePath (k+2)
  let f := mapMulEquiv (N := Fin (k+2)) (ofStableC (vrankC t)) (toStable t)
    (bijective_pi_ofStable (vrankC t) (k+1) (toStable t))
  exact (((((placMarkedGLZero_stablePiEquiv I hc x k hk).trans e).trans f).trans
    (pointMulEquiv (N := Fin (k+2)) (ofStable_toStable t))).toAdditive).trans (kuPiTel k).symm

def placMarkedGLZero_piEvenInt (k : ℕ) (hk : k + 1 ≤ Iv I 0) :
    Additive (HomotopyGroup (Fin (2*k+2)) _ x) ≃+ ℤ :=
  (placMarkedGLZero_kuGeomPiEquiv I hc x (2*k) (by omega)).trans (kuPiEvenInt k)

include hc
theorem placMarkedGLZero_piEven_torsionFree (k : ℕ) (hk : k + 1 ≤ Iv I 0)
    (s : ℤ) (hs : s ≠ 0) (v : Additive (HomotopyGroup (Fin (2*k+2)) _ x))
    (hv : s • v = 0) : v = 0 := by
  let e := placMarkedGLZero_piEvenInt I hc x k hk
  apply e.injective
  rw [map_zero]
  have h := congrArg e hv
  rw [map_zsmul, map_zero, zsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hs

end StableAdams.PLocalStableAdamsConjecture
