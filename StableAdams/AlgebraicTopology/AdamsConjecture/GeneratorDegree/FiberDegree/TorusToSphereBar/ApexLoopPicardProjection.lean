module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.CuttingLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.RankOneFold
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SmashInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard projection of the right-leg trace of the apex loop

Reference: Kitchloo, Theorem 5.11.

The right-leg half of the generator calculation, with no remaining hypothesis: for the apex loop of
a rank-one frame `g`, there is a native unit loop `σ` obtained from the fold of `g` (the data of
`StableAdams.PLocalStableAdamsConjecture.NativeFoldLoop p g σ`, spelled out) whose projected stable trace is the Picard projection
of the right-leg trace of the apex loop.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.PLocalStableAdamsConjecture.GammaBinary

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace

private abbrev X' (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

set_option maxHeartbeats 4000000 in
theorem originalMayF4ApexLoop_hproj (p : ℕ) [Fact p.Prime] (J : Vec 1)
    (g : GK (rankOneFactors (X' p) J)) (hr : J.1 (0 : Fin 1).succ = 1)
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u) :
    ∃ (D : CofSp) (z : (F4K p) _⦋0⦌) (ell : (Core.LMap z z) _⦋0⦌)
      (i : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅
        obP p D ⊗ obP p (asCofSpectrum (nativeRankOneSingular (X' p)))),
      (foldPhi p).map (cls (loopEdgeX (F4I p) z ell)) =
        i.hom ≫ (obP p D ◁ (obPF p).map (nativeRankOneSuspendedLabel (X' p)
          (mayF4RankOneLabel (X' p) J g hr))) ≫ i.inv ∧
      ∃ (e : (F4K p) _⦋1⦌) (he₀ : (F4K p).δ 1 e = z)
        (he₁ : (F4K p).δ 0 e = coreVertex (Pp p) (hmP p) u)
        (σ : (Core.LMap (coreVertex (Pp p) (hmP p) u) (coreVertex (Pp p) (hmP p) u)) _⦋0⦌),
        picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
            congPath (Pp p) (hmP p) e he₀ he₁
              (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell)) ∧
          stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p)
              ((originalMayF4ApexLoop p J g).map
                (realMap (rectifiedMayToEvenPicard p) 0).f.continuous)) =
            stableTrace (picardSpectrum p)
              (positiveLoopPath _ (pushLoop (coreToZero p) (coreVertex (Pp p) (hmP p) u) σ)) := by
  obtain ⟨D, ⟨evV⟩⟩ := originalF4NativeInverseEvaluation p
  obtain ⟨z, ell, i, hclass, e, he₀, he₁, σ, hσ, hb⟩ :=
    nativeFoldUnitBridge p D (mayF4RankOneLabel (X' p) J g hr) (rankOneSourceEvaluation p D evV) evV
      (nativeRankOneInitial_WCW p) (nativeRankOneTerminal_WCW p _) u hu
  exact ⟨D, z, ell, i, hclass, e, he₀, he₁, σ, hσ,
    (originalMayF4ApexLoop_projectedFoldTrace p J g hr D evV).trans hb⟩

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
