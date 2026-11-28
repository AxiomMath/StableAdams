module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FoldComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.SecondEdgeRelativeNerve
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.LocalizedRectangleLift
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FoldComparisonOfTriangles
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectangleEquivalences
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

The two actual localized rank-one rectangles of `originalF4LocalizedGrothRectangles` are retained
in the actual comma fibre by `retainLocalizedRectangle`, and their retained horizontal sides agree
because the fibre embeds in the ambient relative nerve.  This discharges the four 2-simplices and
eight face equations used by `originalMayF4RightTrace_eq_fold_of_retainedFaces`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace
open StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev B (p : ℕ) [Fact p.Prime] := PicardGamma.gamma (picardCoreProjection p)
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev fi (p : ℕ) [Fact p.Prime] := gammaFibreInclude (picardCoreProjection p) 1
private abbrev Y₁ (p : ℕ) := (specY (WJp p)).obj (CoCart.pt 1)
private abbrev k (p : ℕ) := fiberIncl (specY (WJp p)) (CoCart.pt 1)
private abbrev inc (p : ℕ) [Fact p.Prime] :=
  (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
    InvertiblePresentation.inclusion (proj (specY (WJp p))) (specJp_isSymMonPresentation p)

private theorem inc_injective (p : ℕ) [Fact p.Prime] (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((inc p).app n) := by
  have : Mono (inc p) := by
    unfold inc InvertiblePresentation.inclusion
    infer_instance
  exact (CategoryTheory.mono_iff_injective ((inc p).app n)).1 inferInstance

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))
  (hr : J.1 (0 : Fin 1).succ = 1) (D : CofSp)

/-- The actual May right-leg trace of the rank-one generator equals the trace of the folded native
pair.  The retained triangles are constructed here; no face hypothesis remains. -/
theorem originalMayF4RightTrace_eq_fold_retained
    (evU : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (singularLocalTwoSphere p))).left ⊗ D) ≅
      (Qp p).obj (𝟙_ CofSp))
    (evV : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (singularLocalTwoSphere p))).right ⊗ D) ≅
      (Qp p).obj (𝟙_ CofSp))
    (ha : WCW (WJp p) (nativeRankOneInitial (singularLocalTwoSphere p)))
    (hb : WCW (WJp p) (nativeRankOneTerminal (singularLocalTwoSphere p)
      (mayF4RankOneLabel (singularLocalTwoSphere p) J g hr))) :
    gammaCutTrace (B p) (originalMayF4RightInitial p J g h) (originalMayF4RightTerminal p J g h) =
      gammaCutTrace (B p)
        ((nativePairCoreEdge p D _ ha).map
          (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2) ≫ fi p))
        ((nativePairCoreEdge p D _ hb).map
          (nativePairGammaTgt p D _ _ evU evV (FinPt.fold 2) ≫ fi p)) := by
  obtain ⟨r, s, hre, hse, R₀, R₁⟩ := originalF4LocalizedGrothRectangles p J g D hr
  let f₀ := (nativePairCoreEdge p D _ ha).map (nativePairGammaTgt p D _ _ evU evV (FinPt.proj 2 1))
  let f₁ := (nativePairCoreEdge p D _ hb).map (nativePairGammaTgt p D _ _ evU evV (FinPt.proj 2 1))
  have hf₀ : (inc p).app _ f₀.edge = (k p).app _ _ :=
    nativePairSecondFibreEdge_ambient p D _ _ evU evV _ ha
  have hf₁ : (inc p).app _ f₁.edge = (k p).app _ _ :=
    nativePairSecondFibreEdge_ambient p D _ _ evU evV _ hb
  have he₀ : (inc p).app _ (rightF4InitialEdge p J g h).edge = (k p).app _ _ :=
    mayF4InitialRightAmbient p J g h
  have he₁ : (inc p).app _ (rightF4TerminalEdge p J g h).edge = (k p).app _ _ :=
    mayF4TerminalRightAmbient p J g h
  have hv : ∀ {x y : (Y₁ p) _⦋0⦌} (e : (Y₁ p).Edge x y), IsEquivEdge e →
      IsEquivEdge (SSet.Edge.mk' e.edge) := fun e he ↦
    (isEquivEdge_congr e (SSet.Edge.mk' e.edge) rfl).1 he
  obtain ⟨r₀, s₀, hr₀, hs₀, σ₀, τ₀, a₂, a₀, ad, b₂, b₀⟩ :=
    retainLocalizedRectangle p (rightF4InitialEdge p J g h) f₀ _ _ r s R₀
      (hv _ (nativePairSecondProjection_isEquiv p D _ ha)) hre hse he₀ hf₀
  obtain ⟨r₁, s₁, hr₁, hs₁, σ₁, τ₁, c₂, c₀, cd, d₂, d₀⟩ :=
    retainLocalizedRectangle p (rightF4TerminalEdge p J g h) f₁ _ _ r s R₁
      (hv _ (nativePairSecondProjection_isEquiv p D _ hb)) hre hse he₁ hf₁
  have hrr : r₀ = r₁ := inc_injective p _ (hr₀.trans hr₁.symm)
  have hss : s₀ = s₁ := inc_injective p _ (hs₀.trans hs₁.symm)
  exact originalMayF4RightTrace_eq_fold_of_retainedFaces p J g h D _ _ evU evV _ _ ha hb
    σ₀ τ₀ σ₁ τ₁ a₂ c₂ b₀ d₀ ad cd (b₂.trans (hrr.trans d₂.symm)) (a₀.trans (hss.trans c₀.symm))

end StableAdams.EvenPicardSpectrum.MayRectification
