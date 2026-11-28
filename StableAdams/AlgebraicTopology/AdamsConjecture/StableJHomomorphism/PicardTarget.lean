module

public import StableAdams.AlgebraicTopology.Picard.Even.ZeroSpace
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.UnitLoopCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

abbrev targetZero : SSet.{1} := StableAdams.EvenPicardSpectrum.evenPicardSpace p

abbrev picardCore : SSet.{1} := K (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)

abbrev coreToZero : picardCore p ⟶ StableAdams.EvenPicardSpectrum.picardZero p :=
  u₀ (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)

instance : (StableAdams.PicardGammaSpace.InvertibleFiberCore.presentationFibre (StableAdams.EvenPicardSpectrum.presentation p)).Quasicategory :=
  fibQ (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)

abbrev unitEnd (x : (picardCore p) _⦋0⦌) :=
  End (vF (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p) x)

variable {p}

def vertexCast {X : SSet.{1}} {a b : X _⦋0⦌} (h : a = b) :
    FundamentalGroup (SSet.toTop.obj X) (vertex a) ≃* FundamentalGroup (SSet.toTop.obj X) (vertex b) := by
  subst h
  exact MulEquiv.refl _

theorem vertexCast_rfl {X : SSet.{1}} (a : X _⦋0⦌) : vertexCast (rfl : a = a) = MulEquiv.refl _ := rfl

def targetUnitReadout (y : (targetZero p) _⦋0⦌) (x : (picardCore p) _⦋0⦌)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ x) :
    FundamentalGroup (SSet.toTop.obj (targetZero p)) (vertex y) ≃* (unitEnd p x)ˣ :=
  (StableAdams.EvenPicardSpectrum.projectionVertexEquiv p y).trans <| (vertexCast h).trans <|
    (picardLoopEdgeEquiv (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p) x).symm.trans
      (unitLoopUnits (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p) x)

theorem targetUnitReadout_positive_edge (x : (picardCore p) _⦋0⦌) (y : (targetZero p) _⦋0⦌)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ x)
    (s : (Core.LMap y y) _⦋0⦌) (σ : (Core.LMap x x) _⦋0⦌)
    (hs : vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
      edgeLoop _ (pushLoop (coreToZero p) x σ)) :
    targetUnitReadout y x h (edgeLoop y s) =
      unitLoopUnits (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p) x (SSet.π₀.mk σ) := by
  simp only [targetUnitReadout, MulEquiv.trans_apply, StableAdams.EvenPicardSpectrum.projectionVertexEquiv_positive_edge, hs]
  congr 1
  rw [MulEquiv.symm_apply_eq, picardLoopEdgeEquiv_mk]

end StableAdams.PLocalStableAdamsConjecture
