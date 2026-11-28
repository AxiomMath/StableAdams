module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SelfMapDescent
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.FrameLabelSuspension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.SectionedFibrationClassification.CBar

noncomputable section
set_option quotPrecheck false

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "X" p => singularLocalTwoSphere p
local notation "F" p => rankOneFactors (X p) rankOne
local notation "R" p => ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p)

def localizedIdentityModel (p : ℕ) [Fact p.Prime] :
    BasedHomotopyEquiv (localizedSphere p) (localizedSphere p)
      (localizedSphere p).pt (localizedSphere p).pt :=
  ⟨.id _, .id _, rfl, rfl, ContinuousMap.HomotopyRel.refl _ _, ContinuousMap.HomotopyRel.refl _ _⟩

private theorem localizedIdentityComparison (p : ℕ) [Fact p.Prime] :
    specifiedComparison p (localizedIdentityModel p) = (originalEtaIso p).symm ≪≫ theta2 p := by
  apply Iso.ext
  rw [specifiedComparison_hom]
  change (sigmaP p).map (𝟙 (localizedSphere p)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

variable (p : ℕ) [Fact p.Prime] (g : GK (F p)) (h : rankOne.val (Fin.succ 0) = 1)

set_option maxHeartbeats 1000000 in
theorem selectedFrame_suspension_conjugate :
    (obPF p).map (nativeRankOneSuspendedLabel (X p) (mayF4RankOneLabel (X p) rankOne g h)) ≫
      (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom =
    (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom ≫
      (specifiedComparison p (localizedIdentityModel p)).inv ≫
      (sigmaP p).map (nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)) ≫
      (specifiedComparison p (localizedIdentityModel p)).hom := by
  rw [nativeRankOneSuspendedLabel_selectedFrame_specifiedSquare p g h, localizedIdentityComparison]
  simp only [specifiedComparison_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rfl

theorem selectedFrame_descended_H2 (s : ℕ)
    (hs : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g 0))))
        (ModuleCat.of (R p) (R p)) 2 = (s : ℤ) • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map
        (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.StrictLocalization.uliftC.{1} (nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)).toFun)))
        (ModuleCat.of (R p) (R p)) 2 = (s : ℤ) • 𝟙 _ :=
  descendedFrameMap_homology_scalar (literalRankOneFactorModel p 0)
    (toCM (gt g 0)) (R p) 2 (s : ℤ) hs

end StableAdams.EvenPicardSpectrum.MayRectification
