module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FrameDescentConjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.SectionedFibrationClassification.CBar
open StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section
set_option quotPrecheck false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

local notation "X" p => singularLocalTwoSphere p

theorem sigmaP_obj_unfold (p : ℕ) [Fact p.Prime] (Y : StableAdams.SectionedFibrationClassification.PtCGWH.{0}) :
    (sigmaP p).obj Y = (obPF p).obj (StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison.fzC.obj (StableAdams.ConnectiveComplexKTheory.SingularSmash.singFunctor.obj Y)) := rfl

theorem asCofSpectrum_unfold (K : PtSSet.{0}) :
    asCofSpectrum K = StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison.fzC.obj (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed.obj K) := rfl

theorem nativeUnary_sing_bridge (p : ℕ) [Fact p.Prime] :
    StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed.obj (nativeRankOneSingular (X p)) = StableAdams.ConnectiveComplexKTheory.SingularSmash.singFunctor.obj (nativeUnaryRealCGWH p) := rfl

theorem nativeUnary_obj_bridge (p : ℕ) [Fact p.Prime] :
    obP p (asCofSpectrum (nativeRankOneSingular (X p))) = (sigmaP p).obj (nativeUnaryRealCGWH p) :=
  (congrArg (fun K => (obPF p).obj (StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison.fzC.obj K)) (nativeUnary_sing_bridge p)).trans
    (sigmaP_obj_unfold p _).symm

theorem selectedFrame_suspension_conjugate_bridged (p : ℕ) [Fact p.Prime]
    (g : GK (rankOneFactors (X p) rankOne)) (h : rankOne.val (Fin.succ 0) = 1) :
    (obPF p).map (nativeRankOneSuspendedLabel (X p) (mayF4RankOneLabel (X p) rankOne g h)) ≫
      (eqToIso (nativeUnary_obj_bridge p) ≪≫ specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom =
    (eqToIso (nativeUnary_obj_bridge p) ≪≫ specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom ≫
      (specifiedComparison p (localizedIdentityModel p)).inv ≫
      (sigmaP p).map (nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)) ≫
      (specifiedComparison p (localizedIdentityModel p)).hom := by
  rw [Iso.trans_hom, eqToIso.hom]
  change _ ≫ 𝟙 _ ≫ _ = (𝟙 _ ≫ _) ≫ _
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((selectedFrame_suspension_conjugate p g h).trans (congrArg (· ≫ _) (Category.id_comp _).symm))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
