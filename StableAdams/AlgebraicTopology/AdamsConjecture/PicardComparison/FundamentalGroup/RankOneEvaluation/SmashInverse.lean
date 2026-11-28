module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospan
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ArithmeticFractureSquare.Telescope StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

private abbrev initialA (p : ℕ) [Fact p.Prime] := nativeRankOneSingular (singularLocalTwoSphere p)

def originalF4TerminalEvaluationIso (p : ℕ) [Fact p.Prime] :
    asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) (initialA p)) ≅ asCofSpectrum (initialA p) :=
  symmetricSuspension.mapIso
    (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed.mapIso
      (PointedTwoPathCone.PtCone.uIso (initialA p)))

theorem originalF4NativeInverseEvaluation (p : ℕ) [Fact p.Prime] :
    ∃ D : CofSp, Nonempty ((Qp p).obj (asCofSpectrum (ptCotensor (Δ[0] : SSet.{0})
      (initialA p)) ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) := by
  obtain ⟨D, ⟨e⟩⟩ := originalJ_nativeUnary_isPic p
  exact ⟨D, ⟨(Qp p).mapIso (whiskerRightIso (originalF4TerminalEvaluationIso p) D) ≪≫ e⟩⟩

end StableAdams.EvenPicardSpectrum.MayRectification
