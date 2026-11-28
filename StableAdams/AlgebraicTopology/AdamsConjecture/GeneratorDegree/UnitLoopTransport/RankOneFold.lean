module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.CuttingLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.RankOneFoldOfAmbientEdges
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldEdgeRelativeNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fold-to-unit-loop stable trace bridge at the native fold edges

Reference: Kitchloo, proof of Theorem 5.11.

`nativeFoldUnitBridge`: for every inverse object `D`, evaluations `evU`, `evV`, frame label `lab`
and unit mark `u`, there are a core vertex `z`, a core loop `ell` at `z` whose fold class is the
suspended label of `lab`, and its transport `σ` to `u`, such that the stabilized `gammaCutTrace`
of the two folded native pair edges equals the stable trace of the positive loop of `σ` pushed by
`coreToZero`. The edges are those of `originalMayF4ApexLoop_projectedFoldTrace`
for arbitrary `evU`, `ha`, `hb`.

The ambient identity is `nativePairFoldFibreEdge_eq_foldedFibreEdge`; `coreToZero` is computed by
`FoldToUnitLoopTrace.coreToZero_eq`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.PLocalStableAdamsConjecture.GammaBinary

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev V (p : ℕ) [Fact p.Prime] := asCofSpectrum (nativeRankOneSingular (X p))
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

set_option maxHeartbeats 8000000 in
/-- **Fold-to-unit-loop stable trace bridge.** -/
theorem nativeFoldUnitBridge (p : ℕ) [Fact p.Prime] (D : CofSp) (lab : SM (X p) 1)
    (evU : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).left ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).right ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (ha : WCW (WJp p) (nativeRankOneInitial (X p)))
    (hb : WCW (WJp p) (nativeRankOneTerminal (X p) lab))
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u) :
    ∃ (z : (F4K p) _⦋0⦌) (ell : (Core.LMap z z) _⦋0⦌)
      (i : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅ obP p D ⊗ obP p (V p)),
      (foldPhi p).map (cls (loopEdgeX (F4I p) z ell)) =
        i.hom ≫ (obP p D ◁ (obPF p).map (nativeRankOneSuspendedLabel (X p) lab)) ≫ i.inv ∧
      ∃ (e : (F4K p) _⦋1⦌) (he₀ : (F4K p).δ 1 e = z)
        (he₁ : (F4K p).δ 0 e = coreVertex (Pp p) (hmP p) u)
        (σ : (Core.LMap (coreVertex (Pp p) (hmP p) u) (coreVertex (Pp p) (hmP p) u)) _⦋0⦌),
        picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
            congPath (Pp p) (hmP p) e he₀ he₁
              (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell)) ∧
          stableHomotopyGroupMap (Spectrum.qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1
              (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p)
                ((nativePairCoreEdge p D _ ha).map
                  (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2) ≫
                    gammaFibreInclude (picardCoreProjection p) 1))
                ((nativePairCoreEdge p D _ hb).map
                  (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2) ≫
                    gammaFibreInclude (picardCoreProjection p) 1))) =
            stableTrace (picardSpectrum p)
              (positiveLoopPath _ (pushLoop (coreToZero p) (coreVertex (Pp p) (hmP p) u) σ)) :=
  foldBridge_native p D lab evV u hu
    ((nativePairCoreEdge p D _ ha).map (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2)))
    ((nativePairCoreEdge p D _ hb).map (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2)))
    (nativePairFoldFibreEdge_eq_foldedFibreEdge p D _ _ evU evV _ ha)
    (nativePairFoldFibreEdge_eq_foldedFibreEdge p D _ _ evU evV _ hb)

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
