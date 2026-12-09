module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.FrameBundleToGroupCompletion
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.SectionedFibrationClassification
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private U L vi vn KGraded KLifted kToVirtual toVirtFib liftedStageChart locV_positive_unit_square fibForget
  from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective
variable (p : ℕ) [Fact p.Prime]

def placFrame_geometricChart (m : ℕ) :=
  U.map ((L p).map (placFrameAtKGeomFibre m)) ≫ liftedStageChart p m

open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction
open private liftedStageChart_weak from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceSurjective

theorem placFrameAtKGeomFibre_weak (m : ℕ) : SSetW.IsWeakEquivalence (placFrameAtKGeomFibre m) := by
  let B := fun n => singBar (UG (Fin n))
  have hr : ∀ K x, (rk rankHom x).1 1 = (kgeomOneIso.hom.app K x).1 := by
    intro K x
    obtain ⟨⟨k⟩⟩ := K
    exact rank_kgeomOne x
  let j := sumToFib rankHom B kgeomOneIso hr m
  letI : IsIso j := isIso_sumToFib rankHom B kgeomOneIso hr m
  have h : placFrameAtKGeomFibre m = bundleProj (frameAction m) ≫ j := by
    apply NatTrans.ext
    funext K
    exact ConcreteCategory.hom_ext _ _ fun x => Subtype.ext rfl
  rw [h]
  exact (kgeomOne_geometric.2 m).1.comp (SSetW.isWeakEquivalence_of_isIso j)

theorem placFrame_geometricChart_weak (m : ℕ) :
    SSetW.IsWeakEquivalence (placFrame_geometricChart p m) :=
  (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (weak_pU_map p _ (placFrameAtKGeomFibre_weak m))).comp
    (liftedStageChart_weak p m)

theorem placFrame_geometricChart_virtual (m : ℕ) :
    placFrame_geometricChart p m ≫ fv (KLifted p) 1 (vn m) ≫
      PtSSet.toSSet.map ((kToVirtual p).hom.app (FinPt.of 1)) =
      U.map (placFrame_virtualUnary p m) := by
  let X := FinPt.of 1
  let i := fv (KLifted p) 1 (vn m)
  let h := U.map (fibForget (locRankV rankHom (L p)) (vn m))
  let b := (fibUL (KGraded p) 1 (vn m)).hom
  have hbi : b ≫ i = h := rfl
  change (U.map ((L p).map (placFrameAtKGeomFibre m)) ≫
    U.map (facV rankHom (L p) X (vn m)) ≫ b) ≫ i ≫ U.map (PtSSet.toSSet.map ((kLocVToS (L p)).hom.app X)) = _
  simp only [Category.assoc]
  rw [← Category.assoc b i,hbi]
  change U.map _ ≫ U.map _ ≫ U.map _ ≫ U.map _ = _
  rw [← U.map_comp,← U.map_comp,← U.map_comp,locV_positive_unit_square]
  apply congrArg U.map
  change (L p).map _ ≫ (L p).map _ ≫ _ = (L p).map (_ ≫ _) ≫ _
  rw [Functor.map_comp,Category.assoc]

end StableAdams.PLocalStableAdamsConjecture
