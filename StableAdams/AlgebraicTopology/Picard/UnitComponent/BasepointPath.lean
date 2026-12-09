module

public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardFundamentalGroup
open scoped Topology.Homotopy

universe u

namespace StableAdams.PLocalStableAdamsConjecture

variable {A : SSet.{u}} (q : A ⟶ CoCart.NFin.{u}) (hq : CoCart.IsSymMonPresentation q)
  {v : InvertibleComponents.vertex (qP q hq) 1}

theorem picard_unit_mark_piZero (hv : InvertibleComponents.Unit (qP q hq) v) :
    SSet.π₀.mk ((u₀ q hq).app _ (coreVertex q hq v)) =
      SSet.π₀.mk (X := Z q hq) ((((PicardSpectrum.spectrum q hq).E 0).obj (Opposite.op ⦋0⦌)).point) := by
  let gamma := GZ q hq
  let base := (((gamma.obj.obj (FinPt.of 1)).obj (Opposite.op ⦋0⦌))).point
  have components := PicardSpectrum.parametrizedComponents_apply q hq (SSet.π₀.mk v)
  have unit := PicardSpectrum.unit_components q hq v hv
  have mapped : SSet.π₀.mk (((jK q hq ≫ Ψ q hq (FinPt.of 1)).app _) (coreVertex q hq v)) =
      SSet.π₀.mk base := by
    change SSet.π₀.mk ((Ψ q hq (FinPt.of 1)).app _ ((jK q hq).app _ (coreVertex q hq v))) = _
    rw [jK_coreVertex]
    exact (SSet.mapπ₀_mk (CommaRect.incl (qP q hq) (CoCart.pt 1) ≫ Ψ q hq (FinPt.of 1)) v).symm.trans
      (components.symm.trans unit)
  have hz := congrArg (SSet.mapπ₀ (zIso q hq).hom) mapped
  have mappedZero := (SSet.mapπ₀_mk (zIso q hq).hom _).symm.trans
    (hz.trans (SSet.mapπ₀_mk (zIso q hq).hom base))
  exact (congrArg SSet.π₀.mk (level_vertex q hq (coreVertex q hq v)).symm).trans (mappedZero.trans (congrArg SSet.π₀.mk
    ((((Spectrum.level 0).map (PicardSpectrumRankOne.spectrumIso (PicardSpectrum.gamma q hq)).hom).app _).map_point)))

theorem picard_unit_mark_joined (hv : InvertibleComponents.Unit (qP q hq) v) :
    Joined (RealizationPiZero.vertex ((u₀ q hq).app _ (coreVertex q hq v)))
      ((PicardSpectrum.spectrum q hq).rb 0) := by
  change Joined _ (PtSSet.realBase ((PicardSpectrum.spectrum q hq).E 0))
  rw [← ComponentMonoidGroupCompletion.vertex_pt0]
  have components := congrArg (piZeroRealizationEquiv (Z q hq)).symm (picard_unit_mark_piZero q hq hv)
  simp only [piZeroRealizationEquiv_symm_mk] at components
  exact Quotient.exact components

noncomputable def picard_unit_mark_path (hv : InvertibleComponents.Unit (qP q hq) v) :
    Path (RealizationPiZero.vertex ((u₀ q hq).app _ (coreVertex q hq v))) ((PicardSpectrum.spectrum q hq).rb 0) :=
  (picard_unit_mark_joined q hq hv).somePath

end StableAdams.PLocalStableAdamsConjecture
