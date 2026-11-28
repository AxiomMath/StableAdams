module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.CoefficientGroups
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.KTheory.BU.PathConnected
import StableAdams.AlgebraicTopology.KTheory.Telescope.LowHomotopyGroup
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.Pi1MulEquiv
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomotopyGroupComponent
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

noncomputable section

namespace StableAdams.RankOneFiberDegree

private def stableBUPiKu (k : ℕ) (b : BUst) :
    Additive (HomotopyGroup (Fin (k + 2)) BUst b) ≃+
      kuGeom.stableHomotopyGroup ((k : ℤ) + 2) := by
  let t := telPt (show FrOb from frBase)
  let path := (PathConnectedSpace.joined b (toStable t)).somePath
  let e := basepointChangeMulEquiv path (k + 2)
  let f := mapMulEquiv (N := Fin (k + 2)) (ofStableC (vrankC t)) (toStable t)
    (bijective_pi_ofStable (vrankC t) (k + 1) (toStable t))
  exact (((e.trans f).trans (pointMulEquiv (N := Fin (k + 2)) (ofStable_toStable t))).toAdditive).trans
    (kuPiTel k).symm

/-- Every positive even homotopy group of the actual stable Grassmannian is infinite cyclic. -/
def stableBUPi_evenInt (k : ℕ) (b : BUst) :
    HomotopyGroup (Fin (2 * k + 2)) BUst b ≃* Multiplicative ℤ :=
  ((stableBUPiKu (2 * k) b).trans (kuPiEvenInt k)).toMultiplicative

/-- Every positive odd homotopy group above degree one of the stable Grassmannian is trivial. -/
theorem stableBUPi_odd_subsingleton (k : ℕ) (b : BUst) :
    Subsingleton (HomotopyGroup (Fin (2 * k + 1 + 2)) BUst b) := by
  let e := stableBUPiKu (2 * k + 1) b
  refine ⟨fun x y => Additive.ofMul.injective (e.injective ?_)⟩
  exact (kuPi_odd_eq_zero k _).trans (kuPi_odd_eq_zero k _).symm

private abbrev stableBUTop : TopCat.{0} := TopCat.of BUst
private abbrev stableBUReal := SSet.toTop.obj (TopCat.toSSet.obj stableBUTop)

private def realizedSingStableBUPi (d : ℕ) (b : stableBUReal) :
    HomotopyGroup (Fin (d + 2)) stableBUReal b ≃*
      HomotopyGroup (Fin (d + 2)) BUst ((sSetTopAdj.counit.app stableBUTop) b) :=
  MulEquiv.ofBijective
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (d + 2)) (sSetTopAdj.counit.app stableBUTop).hom rfl)
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit stableBUTop).2.2 (d + 2) b)

/-- The counit identifies the even coefficient input on the CW realization of the singular stable Grassmannian. -/
def realizedSingStableBUPi_evenInt (k : ℕ) (b : stableBUReal) :
    HomotopyGroup (Fin (2 * k + 2)) stableBUReal b ≃* Multiplicative ℤ :=
  (realizedSingStableBUPi (2 * k) b).trans (stableBUPi_evenInt k _)

/-- The realized singular stable Grassmannian has trivial odd homotopy above degree one. -/
theorem realizedSingStableBUPi_odd_subsingleton (k : ℕ) (b : stableBUReal) :
    Subsingleton (HomotopyGroup (Fin (2 * k + 1 + 2)) stableBUReal b) :=
  let _ := stableBUPi_odd_subsingleton k ((sSetTopAdj.counit.app stableBUTop) b)
  (realizedSingStableBUPi (2 * k + 1) b).injective.subsingleton

end StableAdams.RankOneFiberDegree
