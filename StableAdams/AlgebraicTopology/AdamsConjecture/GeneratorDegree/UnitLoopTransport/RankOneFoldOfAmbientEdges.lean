module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.CuttingLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldCoreVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldEdgeEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.RankOneFoldClass
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fold-to-unit-loop bridge for the native rank-one fold

`foldBridge_native` takes the two ambient identities (proved for the actual fold edges
in `nativePairFoldFibreEdge_eq_foldedFibreEdge`) as hypotheses `h₀`, `h₁`.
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
private abbrev V₀ (p : ℕ) [Fact p.Prime] :=
  asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) (nativeRankOneSingular (X p)))
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

set_option maxHeartbeats 8000000 in
/-- **Fold-to-unit-loop bridge, in terms of the Γ-fibre edges.** For Γ-fibre edges `ε₀, ε₁` whose
ambient images are the folded fibre edges of `nativeRankOneInitial` and `nativeRankOneTerminal lab`,
there is a core loop at the fold vertex with the fold class of `lab`, transported to a loop `σ`
at the unit mark `u`, such that the stabilized cut trace of `ε₀, ε₁` is the stable trace of `σ`. -/
theorem foldBridge_native (p : ℕ) [Fact p.Prime] (D : CofSp) (lab : SM (X p) 1)
    (ev : (Qp p).obj (V₀ p ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hu : InvertibleComponents.Unit (qP (Pp p) (hmP p)) u)
    {a b : (Eb1 p) _⦋0⦌} (ε₀ ε₁ : (Eb1 p).Edge a b)
    (h₀ : (amb p).app (op ⦋1⦌) ε₀.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌)
        ((fibreIso p).hom.app (op ⦋1⦌) (foldedFibreEdge p D (nativeRankOneInitial (X p))).edge))
    (h₁ : (amb p).app (op ⦋1⦌) ε₁.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌)
        ((fibreIso p).hom.app (op ⦋1⦌) (foldedFibreEdge p D (nativeRankOneTerminal (X p) lab)).edge)) :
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
              (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p) (ε₀.map (gFI p)) (ε₁.map (gFI p))) =
            stableTrace (picardSpectrum p)
              (positiveLoopPath _ (pushLoop (coreToZero p) (coreVertex (Pp p) (hmP p) u) σ)) := by
  let f₀ := nativeRankOneInitial (X p)
  let f₁ := nativeRankOneTerminal (X p) lab
  have hf₀ : WCW (WJp p) f₀ := maySingularPowerOperatorOfSimplex_WCW (X p) p
    (SimplexCategory.δ (n := 0) 1) [1] (ContinuousMap.const (simplexParameter 1) 1)
  letI : IsIso ((obPF p).map f₀) := obPF_inverts p _ hf₀
  letI : IsIso (foldedRightMapClass p D f₀) := foldedRightMapClass_isIso p D f₀
  haveI : IsIso (cls (foldedFibreEdge p D f₀)) := foldedRightEdge_isEquiv p D f₀ hf₀
  let z : (F4K p) _⦋0⦌ := (xiIso p).inv.app _ b
  obtain ⟨ell, hcls⟩ := exists_cut_loop p (ε₀.map (xiIso p).inv) (ε₁.map (xiIso p).inv)
  obtain ⟨hz, hclass⟩ := fold_loop_class p ε₀ ε₁ (foldedFibreEdge p D f₀) (foldedFibreEdge p D f₁)
    h₀ h₁ ell hcls
  obtain ⟨z₀, hz₀, hUnit⟩ := originalF4FoldedCoreMark p D (V₀ p) ev u hu
  have hzz : z = z₀ := Subtype.ext (Subtype.ext (hz.trans hz₀.symm))
  have hcomp : SSet.π₀.mk z = SSet.π₀.mk (coreVertex (Pp p) (hmP p) u) := hzz ▸ hUnit
  obtain ⟨e, he₀, he₁, σ, hσ, htr⟩ := unit_transport_trace p z ell u hcomp
  let c : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅
      (foldPhi p).obj (SSet.Truncated.HomotopyCategory₂.mk (vtx p
        ((pushA fold2).obj (pairFam D (V₀ p))))) :=
    (foldPhi p).mapIso (eqToIso (congrArg SSet.Truncated.HomotopyCategory₂.mk hz))
  let j := nativeF4FoldChart (X p) p D
  have hcut : (foldPhi p).map (cls (loopEdgeX (F4I p) z ell)) =
      c.hom ≫ (inv (foldedRightMapClass p D f₀) ≫ foldedRightMapClass p D f₁) ≫ c.inv := by
    rw [hclass]
    change (foldPhi p).map ((eqToIso (congrArg SSet.Truncated.HomotopyCategory₂.mk hz)).hom ≫
        (inv (cls (foldedFibreEdge p D f₀)) ≫ cls (foldedFibreEdge p D f₁)) ≫
        (eqToIso (congrArg SSet.Truncated.HomotopyCategory₂.mk hz)).inv) =
      ((foldPhi p).mapIso (eqToIso (congrArg SSet.Truncated.HomotopyCategory₂.mk hz))).hom ≫
        (inv ((foldPhi p).map (cls (foldedFibreEdge p D f₀))) ≫
          (foldPhi p).map (cls (foldedFibreEdge p D f₁))) ≫
        ((foldPhi p).mapIso (eqToIso (congrArg SSet.Truncated.HomotopyCategory₂.mk hz))).inv
    simp only [Functor.map_comp, Functor.map_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  refine ⟨z, ell, c ≪≫ j, ?_, e, he₀, he₁, σ, hσ, (foldBridge_trace p ε₀ ε₁ ell hcls).trans htr⟩
  refine hcut.trans ((congrArg (fun f ↦ c.hom ≫ f ≫ c.inv)
    (nativeF4FoldedCut_readout (X p) p D lab)).trans ?_)
  simp only [j, Iso.trans_hom, Iso.trans_inv, Category.assoc]

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
