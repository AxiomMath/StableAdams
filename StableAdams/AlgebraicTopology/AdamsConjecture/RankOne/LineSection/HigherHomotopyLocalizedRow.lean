module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.HomotopyInjective
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HigherHomotopyGLRow
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.RankOneFiberDegree
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Serre

open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.RigidReedyU
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture

private abbrev gl := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex
private abbrev loc (p : ℕ) [Fact p.Prime] (n : ℕ) (J : Vec n) (S : RS n) :=
  SSet.toTop.obj (((componentwisePLocalization p gl).X.sec n J).obj S)

private abbrev glVertex (n : ℕ) (J : Vec n) (S : RS n) :=
  ((tauTop analyticBaseVertex analyticBaseVertex n J).app S).app _ (topENVtx analyticBaseVertex n J S)

private abbrev glPoint (n : ℕ) (J : Vec n) (S : RS n) :=
  (sSetTopAdj.unit.app (markedGLSection n J S)).app _ (glVertex n J S)

private def localizedTensorAt (p : ℕ) [Fact p.Prime] (K : SSet.{1}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y))
    (hfg : ∀ i, FGπ K x i) (k : ℕ) (z : SSet.toTop.obj (TopCat.toSSet.obj (PUp p K))) :
    Additive (HomotopyGroup (Fin (k+2)) _ z) ≃+
      TensorProduct ℤ (Additive (HomotopyGroup (Fin (k+2)) _ (realPt K x))) (PLocal.R p) := by
  let _ := simplyConnected_PU p K x h0 h1 hfg
  let c := (sSetTopAdj.counit.app (PUp p K)).hom
  let e := MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k+2)) c (rfl : c z = _))
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit _).2.2 (k+2) z)
  let path := PathConnectedSpace.somePath (X := PUp p K) (c z) ((thetaPU p K).hom (realPt K x))
  exact (e.trans (basepointChangeMulEquiv path (k+2))).toAdditive.trans
    (pU_pi p K x h0 h1 hfg k).choose.symm

private def rowTensorAt (p : ℕ) [Fact p.Prime] (G : RigSObj.{1}) (n : ℕ) (J : Vec n) (S : RS n)
    (x : (SR.obj ((G.X.sec n J).obj S)) _⦋0⦌)
    (h0 : Subsingleton (SR.obj ((G.X.sec n J).obj S)).π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π (SR.obj ((G.X.sec n J).obj S)) 1 y))
    (hfg : ∀ i, FGπ (SR.obj ((G.X.sec n J).obj S)) x i) (k : ℕ) :
    ∀ z : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj S),
    Additive (HomotopyGroup (Fin (k+2)) _ z) ≃+
      TensorProduct ℤ (Additive (HomotopyGroup (Fin (k+2)) _ (realPt _ x))) (PLocal.R p) := by
  rw [componentwisePLocalization_sec]
  exact localizedTensorAt p _ x h0 h1 hfg k

set_option maxHeartbeats 2000000 in
def placMarkedGLPLSection_piTensorEquiv (p : ℕ) [Fact p.Prime] (n : ℕ) (J : Vec n) (S : RS n)
    (k : ℕ) (z : loc p n J S) :
    Additive (HomotopyGroup (Fin (k+2)) _ z) ≃+
      TensorProduct ℤ (Additive (HomotopyGroup (Fin (k+2)) _ (realPt _ (glPoint n J S)))) (PLocal.R p) := by
  let Y := SSet.toTop.obj (markedGLSection n J S)
  let K := TopCat.toSSet.obj Y
  let x := glPoint n J S
  have hX := SerreLocal.sc_fin_sec_any analyticBaseVertex J S ⟨glVertex n J S⟩
  let _ : SimplyConnectedSpace Y := hX.1
  let _ := PlTop.sc_sing Y
  have h01 := PlTop.pi01_of_sc K
  have hfg := PlTop.fgπ_sing Y hX.2 x
  exact rowTensorAt p gl n J S x h01.1 h01.2 hfg k z

theorem placMarkedGLPLSection_rankOne_piHigher_subsingleton (p : ℕ) [Fact p.Prime]
    (J : Vec 1) (hJ : Iv J 0 = 1) (k : ℕ) (z : loc p 1 J (zeroRS 1)) :
    Subsingleton (Additive (HomotopyGroup (Fin (k+3)) _ z)) := by
  have := placMarkedGLZero_rankOne_piHigher_subsingleton J hJ k (realPt _ (glPoint 1 J (zeroRS 1)))
  exact (placMarkedGLPLSection_piTensorEquiv p 1 J (zeroRS 1) (k+1) z).injective.subsingleton

end StableAdams.PLocalStableAdamsConjecture
