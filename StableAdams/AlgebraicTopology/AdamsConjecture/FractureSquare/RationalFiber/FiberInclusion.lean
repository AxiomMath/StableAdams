module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.BasePoint
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def rationalSourceFibreInclusion {KF KE KB : SSet.{u}} (j : KF ⟶ KE) (p : KE ⟶ KB)
    (b : KB _⦋0⦌) (hz : j ≫ p = SSet.const b) :
    C(rationalSourceRealization.obj KF,
      fiber (endpointMap (rationalSourceRealization.map p).hom) (rationalSourcePoint KB b)) :=
  cmp₀ (rationalSourceRealization.map j).hom (rationalSourceRealization.map p).hom
    (rationalSourcePoint KB b) (rationalSource_zero_of_const j p b hz)

theorem rationalSourceFibreInclusion_total {KF KE KB : SSet.{u}} (j : KF ⟶ KE) (p : KE ⟶ KB)
    (b : KB _⦋0⦌) (hz : j ≫ p = SSet.const b) (z : rationalSourceRealization.obj KF) :
    (rationalSourceFibreInclusion j p b hz z).val.val.1 = rationalSourceRealization.map j z := rfl

end StableAdams.RankOneFiberDegree
