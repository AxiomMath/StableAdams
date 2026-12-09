module

public import StableAdams.AlgebraicTopology.Picard.UnitComponent.BasepointPath
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.FundamentalGroupUnits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquiv
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupBasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.MappingTorusLoopClass

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

abbrev evenPicardSpectrum (p : ℕ) [Fact p.Prime] : Spectrum.{1} := StableAdams.EvenPicardSpectrum.evenPicard p
abbrev picardSpectrum (p : ℕ) [Fact p.Prime] : Spectrum.{1} :=
  PicardSpectrum.spectrum (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)
abbrev evenPicardToPicard (p : ℕ) [Fact p.Prime] : evenPicardSpectrum p ⟶ picardSpectrum p :=
  StableAdams.EvenPicardSpectrum.evenProjection p

def positiveLoopPath {Y : SSet.{1}} (y : Y _⦋0⦌) (s : (Core.LMap y y) _⦋0⦌) :
    Path (vertex y) (vertex y) := edgePath s.1 (simplex_vtx_loop y s 0) (simplex_vtx_loop y s 1)

theorem positiveLoopPath_class {Y : SSet.{1}} (y : Y _⦋0⦌) (s : (Core.LMap y y) _⦋0⦌) :
    FundamentalGroup.fromPath ⟦positiveLoopPath y s⟧ = edgeLoop y s := rfl

variable {p : ℕ} [Fact p.Prime]

private abbrev pres := StableAdams.EvenPicardSpectrum.presentation p
private abbrev mon := StableAdams.EvenPicardSpectrum.monoidalPresentation p

def picardPiOneUnitCoordinate {v : UnitMark p} (hv : InvertibleComponents.Unit (qP (pres (p := p)) mon) v)
    (a : (picardSpectrum p).stableHomotopyGroup 1) : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  let stable := stableFundamentalGroupAt (PicardSpectrum.spectrum_omega pres mon) ((picardSpectrum p).rb 0)
  let transport := FundamentalGroup.fundamentalGroupMulEquivOfPath (picard_unit_mark_path pres mon hv)
  let edge := picardLoopEdgeEquiv pres mon (unitCoreVertex v)
  StableAdams.PicardCoreUnitCoordinate.origUnitLoopCoord p hv (edge.symm (transport.symm (Additive.toMul (stable.symm a))))

private theorem mapOfEq_pathClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {a : X} {b : Y} (h : f a = b) (loop : Path a a) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath ⟦loop⟧) =
      FundamentalGroup.fromPath ⟦(loop.map f.continuous).cast h.symm h.symm⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  apply End.ext
  change _ = Path.Homotopic.Quotient.mk _
  rw [Path.Homotopic.Quotient.mk_cast]
  rfl

private theorem vertexCast_pathClass {K : SSet.{1}} {a b : K _⦋0⦌} (h : a = b)
    (loop : Path (vertex a) (vertex a)) :
    vertexCast h (FundamentalGroup.fromPath ⟦loop⟧) =
      FundamentalGroup.fromPath ⟦loop.cast (congrArg vertex h).symm (congrArg vertex h).symm⟧ := by
  subst b
  rfl

private theorem stableTrace_cast {E : Spectrum.{1}} {a b : realizedZero E} (h : a = b) (loop : Path a a) :
    stableTrace E (loop.cast h.symm h.symm) = stableTrace E loop := by
  subst b
  rfl

variable (y : (targetZero p) _⦋0⦌) {v : UnitMark p}
  (hv : InvertibleComponents.Unit (qP (pres (p := p)) mon) v)
  (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y = (coreToZero p).app _ (unitCoreVertex v))
  (s : (Core.LMap y y) _⦋0⦌) (σ : (Core.LMap (unitCoreVertex v) (unitCoreVertex v)) _⦋0⦌)
  (hs : vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
    edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex v) σ))

include hs in
theorem stableTrace_even_positive_unit :
    stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p) (positiveLoopPath y s)) =
      stableFundamentalGroupAt (PicardSpectrum.spectrum_omega pres mon) ((picardSpectrum p).rb 0)
        (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath (picard_unit_mark_path pres mon hv)
          (edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex v) σ)))) := by
  let g := StableAdams.EvenPicardSpectrum.projectionZero p
  let f := (realMap (evenPicardToPicard p) 0).f
  let loop := ((positiveLoopPath y s).map f.continuous).cast (vertex_app g y).symm (vertex_app g y).symm
  let marked := loop.cast (congrArg vertex h).symm (congrArg vertex h).symm
  have first : FundamentalGroup.fromPath ⟦loop⟧ = edgeLoop _ (pushLoop g y s) :=
    (mapOfEq_pathClass _ (vertex_app g y) (positiveLoopPath y s)).symm.trans (edgeLoop_natural g y s)
  have last : FundamentalGroup.fromPath ⟦marked⟧ = edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex v) σ) :=
    (vertexCast_pathClass h loop).symm.trans ((congrArg (vertexCast h) first).trans hs)
  rw [stableTrace_map (evenPicardToPicard p) (positiveLoopPath y s)]
  exact (stableTrace_cast (E := picardSpectrum p) (vertex_app g y) _).symm.trans
    ((stableTrace_cast (E := picardSpectrum p) (congrArg vertex h) loop).symm.trans
      ((stableTrace_fundamental_transport_to_zero (PicardSpectrum.spectrum_omega pres mon)
        (picard_unit_mark_path pres mon hv) marked).trans (congrArg _ (congrArg Additive.ofMul (congrArg _ last)))))

include hs in
theorem picardPiOneUnitCoordinate_positive :
    picardPiOneUnitCoordinate hv (stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p) (positiveLoopPath y s))) =
      targetQReadout y hv h (edgeLoop y s) := by
  rw [stableTrace_even_positive_unit y hv h s σ hs, targetQReadout_positive_edge y hv h s σ hs]
  unfold picardPiOneUnitCoordinate
  simp only [AddEquiv.symm_apply_apply]
  apply congrArg (StableAdams.PicardCoreUnitCoordinate.origUnitLoopCoord p hv)
  apply (MulEquiv.symm_apply_eq _).2
  exact (MulEquiv.symm_apply_apply _ _).trans (picardLoopEdgeEquiv_mk pres mon (unitCoreVertex v) σ).symm

end StableAdams.PLocalStableAdamsConjecture
