module

public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.GrassmannianStage
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.FrameBundleChart
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.GeometricFiberToGroupCompletion

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private markedFracture from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
open private liftWeakIso liftSSet integerSS from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private framedPositiveStage from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage
open private vi vn L from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev grade := vn 1
private abbrev markedLine := ((RF.obj (markedFracture p q)).X.sec 1 grade).obj (zeroRS 1)
private abbrev source := liftSSet.obj ((L p).obj (TopCat.toSSet.obj (TopCat.of (Ginf 1))))

private abbrev markedGrade (m : ℕ) := ((RF.obj (markedFracture p q)).X.sec 1 (vn m)).obj (zeroRS 1)
private abbrev stableSource (m : ℕ) := liftSSet.obj ((L p).obj (TopCat.toSSet.obj (TopCat.of (Ginf m))))

theorem placStableGrass_markedGradeIso_toLocalBU (m : ℕ) (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e) :
    ∃ a : toHo.obj (stableSource p m) ≅ toHo.obj (markedGrade p q m),
      a.hom ≫ placMarkedUnary_toLocalBU p q e (vn m) = placKuGrassmannianStage p 0 m ≫ (kuZeroSpaceIso p).hom := by
  obtain ⟨u,hu⟩ := placGeometricUnary_markedLine_toVirtual p q e he (vn m)
  let edge := liftWeakIso ((L p).map (rightLeg m)) (weak_pU_map p _ (isWeakEquivalence_rightLeg' m))
  let c := Localization.isoOfHom toHo SSetW.weakEquivalences _ (placFrame_geometricChart_weak p m)
  refine ⟨edge.symm ≪≫ c ≪≫ u,?_⟩
  change (edge.inv ≫ toHo.map (placFrame_geometricChart p m) ≫ u.hom) ≫ _ = _
  simp only [Category.assoc,hu,← Functor.map_comp_assoc,placFrame_geometricChart_virtual]
  change edge.inv ≫ liftedHo.map (placFrame_virtualUnary p m) ≫ kuRankLocalVirtualUnaryUnit p ≫
    (kuRankLocalVirtualZeroIso p).hom = _
  rw [← Category.assoc (liftedHo.map _),placFrame_virtualEntrance]
  simp only [placKuGrassmannianStage,Category.assoc]
  change edge.inv ≫ liftedHo.map ((L p).map (framedPositiveStage m)) ≫
      placKuFramedFiberUnit p (vi m) ≫ (kuZeroSpaceIso p).hom =
    edge.inv ≫ liftedHo.map ((L p).map (placFrameStageFiber 0 m)) ≫
      placKuFramedFiberUnit p (vecOneEquiv.symm ((m:ℤ)-0)) ≫ (kuZeroSpaceIso p).hom
  rw [kuZeroSpaceIso_framedFiber_product,kuZeroSpaceIso_framedFiber_product]
  rfl

theorem placStableGrass_markedGrade_toLocalBU (m : ℕ) (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e) :
    ∃ a : toHo.obj (stableSource p m) ⟶ toHo.obj (markedGrade p q m),
      a ≫ placMarkedUnary_toLocalBU p q e (vn m) = placKuGrassmannianStage p 0 m ≫ (kuZeroSpaceIso p).hom := by
  obtain ⟨a,ha⟩ := placStableGrass_markedGradeIso_toLocalBU p q m e he
  exact ⟨a.hom,ha⟩

theorem placStableGrassOne_markedLine_toLocalBU (e : sourceComparison p q) (he : IsZeroSectionZigzag _ _ e) :
    ∃ a : toHo.obj (source p) ⟶ toHo.obj (markedLine p q),
      a ≫ placMarkedUnary_toLocalBU p q e grade = placKuGrassmannianStage p 0 1 ≫ (kuZeroSpaceIso p).hom := placStableGrass_markedGrade_toLocalBU p q 1 e he

end StableAdams.PLocalStableAdamsConjecture
