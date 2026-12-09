module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluationEquiv

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X K ordinary action from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism

attribute [local instance] symSimplicial

variable (p : ℕ) [Fact p.Prime]

/-- The marked subdivision vertex comes from the degree-zero singular
simplex. Its evaluation parameter is the identity of that simplex. -/
def originalMayMarkedCotensorRawEdge (m : ℕ) :
    (hcNerve.{0, 1} NativeCofSpectrum) _⦋1⦌ :=
  (MappingComplexComponents.nerveToCoherent NativeCofSpectrum).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (nativeMayRawRankVertexEvaluation (X p) (originalMayStrictLaws p)
      (selfEqRankBarSubdivisionVertex p (m + 1)) (𝟙 ⦋0⦌)))

/-- Reading the mixed prism's marked vertical edge as its literal
cotensor evaluation supplies the marked raw mixed-prism input. -/
theorem originalMayMarkedRawMixedPrism_of_cotensorEvaluation (m : ℕ)
    (P : K p m ⊗ Δ[1] ⟶ hcNerve.{0, 1} NativeCofSpectrum)
    (h₀ : ι₀ ≫ P = ordinary p m ≫ MappingComplexComponents.nerveToCoherent NativeCofSpectrum)
    (h₁ : ι₁ ≫ P = action p m)
    (he : prismVerticalEdge P (selfEqRankBarSubdivisionVertex p (m + 1)) =
      originalMayMarkedCotensorRawEdge p m) :
    OriginalMayMarkedRawMixedPrism p m := by
  let c := selfEqRankBarSubdivisionVertex p (m + 1)
  let e := nativeMayRawRankVertexEvaluationSquare (X p) (originalMayStrictLaws p) p c (𝟙 ⦋0⦌)
  exact ⟨P, e, h₀, h₁,
    (nativeMayRawRankVertexEvaluationSquare_raw (X p) (originalMayStrictLaws p) p c
      (𝟙 ⦋0⦌)).trans he.symm,
    nativeMayRawRankVertexEvaluationSquare_psi_equiv (X p) (originalMayStrictLaws p) p c (𝟙 ⦋0⦌)⟩

end StableAdams.EvenPicardSpectrum.MayRectification
