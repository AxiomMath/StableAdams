module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.RankOneSpectrumObject
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.LoopCoordinateOfClass
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.LocalSphereUnitEndomorphism StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.QCat
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ArithmeticFractureSquare.AbelianPresentation StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
open StableAdams.ArithmeticFractureSquare.SimpleRAcyclic TauCeti
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

noncomputable section
set_option quotPrecheck false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev foldCore (p : ℕ) := K (Pp p) (hmP p)

private abbrev foldCoreIncl (p : ℕ) :=
  coreIncl (S := InvertibleFiberCore.invertibleFull (Pp p) (hmP p))

local notation "X" p => singularLocalTwoSphere p
local notation "R" p => ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p)
local notation "V" p => asCofSpectrum (nativeRankOneSingular (X p))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem originalUnitFoldLoopCoord_of_selectedFrame_H2 (p s : ℕ) [Fact p.Prime]
    (g : GK (rankOneFactors (X p) rankOne)) (h : rankOne.val (Fin.succ 0) = 1)
    (hH₂ : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g 0))))
      (ModuleCat.of (R p) (R p)) 2 = (s : ℤ) • 𝟙 _)
    (D : CofSp)
    (z : (foldCore p) _⦋0⦌)
    (ell : (Core.LMap z z) _⦋0⦌)
    (i : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅ obP p D ⊗ obP p (V p))
    (hclass : (foldPhi p).map (cls (loopEdgeX (foldCoreIncl p) z ell)) =
      i.hom ≫ (obP p D ◁ (obPF p).map (nativeRankOneSuspendedLabel (X p) (mayF4RankOneLabel (X p) rankOne g h))) ≫ i.inv)
    {uU : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (qP (Pp p) (hmP p)) uU)
    (e : (foldCore p) _⦋1⦌) (he₀ : (foldCore p).δ 1 e = z)
    (he₁ : (foldCore p).δ 0 e = coreVertex (Pp p) (hmP p) uU)
    (σ : (Core.LMap (coreVertex (Pp p) (hmP p) uU)
      (coreVertex (Pp p) (hmP p) uU)) _⦋0⦌)
    (hσ : picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
      congPath (Pp p) (hmP p) e he₀ he₁
        (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell))) :
    (origUnitLoopCoord p hU (SSet.π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s := by
  let Vs : CofSp := asCofSpectrum (nativeRankOneSingular (singularLocalTwoSphere p))
  let arrow : Vs ⟶ Vs := nativeRankOneSuspendedLabel (singularLocalTwoSphere p)
    (mayF4RankOneLabel (singularLocalTwoSphere p) rankOne g h)
  let f : localizedSphere p ⟶ localizedSphere p :=
    nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)
  let j : obP p Vs ≅ obP p (SA (SA (𝟙_ CofSp))) :=
    eqToIso (nativeUnary_obj_bridge p) ≪≫ specifiedComparison p (nativeUnarySpecifiedModel p 0)
  have hf : SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.StrictLocalization.uliftC.{1} f.toFun)))
      (ModuleCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p)) (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p))) 2 =
        (s : ℤ) • 𝟙 _ :=
    selectedFrame_descended_H2 p g s hH₂
  have hg : (obPF p).map arrow ≫ j.hom = j.hom ≫
      (specifiedComparison p (localizedIdentityModel p)).inv ≫ (sigmaP p).map f ≫
        (specifiedComparison p (localizedIdentityModel p)).hom :=
    selectedFrame_suspension_conjugate_bridged p g h
  exact originalUnitFoldLoopCoord_of_class_ulift_pLocalH2 p s (localizedIdentityModel p) f hf
    D Vs arrow j hg z ell i hclass hU e he₀ he₁ σ hσ

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
