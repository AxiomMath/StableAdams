module

import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.ConnectiveComplexKTheory.KGeom
open scoped Topology.Homotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

open private liftSSet buLocal from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

private abbrev singBU : SSet.{0} := TopCat.toSSet.obj (TopCat.of BUst)

/-- The CGWH realization of the stable unitary classifying space in the universe of Theorem 5.12. -/
abbrev placRealBU : CGWH.{1} := realCGWH.obj (liftSSet.obj singBU)

private theorem map_realizedULift {K L : SSet.{0}} (f : K ⟶ L) :
    (SSet.toTop.{1}.map (liftSSet.map f)).hom =
      ((realULiftHomeo.{1, 0} L).symm : C(_, _)).comp
        ((SSet.toTop.map f).hom.comp (realULiftHomeo.{1, 0} K : C(_, _))) := by
  ext x
  apply (realULiftHomeo.{1, 0} L).injective
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, Homeomorph.apply_symm_apply]
  have h := congrArg (fun φ => (ConcreteCategory.hom φ) x) (realULiftIso_naturality.{1, 0} f)
  simp only [ConcreteCategory.comp_apply] at h
  change ((realULiftIso L).hom _).down = (SSet.toTop.map f) ((realULiftIso K).hom x).down
  rw [h]
  rfl

end StableAdams.PLocalStableAdamsConjecture
