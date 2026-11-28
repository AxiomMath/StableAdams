module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.GrassmannianStage
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.TensorPower
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.GrassmannianStage
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.ProjectiveTensorPowerRoof

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
open private vn from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective

/-- The actual geometric tautological line, pulled back from localized ku to the integral projective stage. -/
def placKuStableProjectiveEntrance (p : ℕ) [Fact p.Prime] :=
  liftedHo.map ((varthetaNat p).app (TopCat.toSSet.obj (TopCat.of (Ginf 1)))) ≫
    placKuGrassmannianStage p 0 1 ≫ (kuZeroSpaceIso p).hom

theorem placKuStableProjectiveTensorPower_adams (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e) :
    liftedHo.map (TopCat.toSSet.map (TopCat.ofHom (stableProjectiveTensorPower q))) ≫
      placKuStableProjectiveEntrance p = placKuStableProjectiveEntrance p ≫ placLocalBUAdams p q e := by
  obtain ⟨a,ha⟩ := placStableGrassOne_markedLine_toLocalBU p q e he
  let v := liftedHo.map ((varthetaNat p).app (TopCat.toSSet.obj (TopCat.of (Ginf 1))))
  have hs := placStableProjectiveTensor_markedRoof p q hpq (vn 1) (by rfl) (v ≫ a)
  have factor : (v ≫ a) ≫ placMarkedUnary_toLocalBU p q e (vn 1) = placKuStableProjectiveEntrance p := by
    rw [Category.assoc,ha]
    rfl
  rw [← factor,← Category.assoc]
  have square := congrArg (· ≫ placMarkedUnary_toLocalBU p q e (vn 1)) hs
  refine square.trans ?_
  simp only [Category.assoc,placMarkedUnary_toLocalBU_adams]

end StableAdams.PLocalStableAdamsConjecture
