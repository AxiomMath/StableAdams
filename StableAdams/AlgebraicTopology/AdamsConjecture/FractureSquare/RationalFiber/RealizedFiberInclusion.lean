module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.RankOneFiberDegree

theorem realized_zero_of_const {KF KE KB : SSet.{u}} (j : KF ⟶ KE) (p : KE ⟶ KB)
    (b : KB _⦋0⦌) (hz : j ≫ p = SSet.const b) :
    ∀ x, SSet.toTop.map p (SSet.toTop.map j x) = vertex b := by
  intro x
  change (SSet.toTop.map j ≫ SSet.toTop.map p) x = _
  rw [← Functor.map_comp, hz]
  exact StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.toTop_const_eq b x

def realizedConstFibreInclusion {KF KE KB : SSet.{u}} (j : KF ⟶ KE) (p : KE ⟶ KB)
    (b : KB _⦋0⦌) (hz : j ≫ p = SSet.const b) :
    C(SSet.toTop.obj KF, fiber (endpointMap (SSet.toTop.map p).hom) (vertex b)) :=
  cmp₀ (SSet.toTop.map j).hom (SSet.toTop.map p).hom (vertex b)
    (realized_zero_of_const j p b hz)

end StableAdams.RankOneFiberDegree
