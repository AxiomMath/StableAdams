module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationFoldAction
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.RectifiedMonoidMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.LocalizedModuleConverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The criterion for `sUnitSpec` in terms of the Γ-fold action on `H_*(KGeom(𝟏)) → H_*(sGamma(𝟏))`

For a vertex `w₀` of the middle object `WB KGeom (𝟏)`, with `v = zL w₀` and `v' = zL (WB(unitΓ) w₀)` (a vertex of
`sGamma(𝟏)`, the image of `v` under the actual `unitΓ(𝟏)` by `zL_natural`):

* `rMap_zR`: the rectified unit carries `zR w₀` to `zR (WB(unitΓ) w₀)` (`zR_natural`);
* **`sUnitSpec_stable_of_act`**: the literal `sUnitSpec` is a stable weak equivalence as soon as, in every degree `q`,
  `H_q(unitΓ(𝟏)) : H_q(KGeom(𝟏)) → H_q(sGamma(𝟏))` is the sequential colimit of `H_q(KGeom(𝟏))` along the Γ-fold
  action of `v`, with target action the Γ-fold action of `v'` (`SeqData`). The hypothesis is about the actual
  level-one unit map and the actual Γ-structures; the rectification is entirely internal to the proof (`eH_lT`,
  `eH_natural`, `seqData_congr`, `sUnitSpec_stable_of_rect_seq`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification RectBar SBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom

variable (w₀ : (PtSSet.toSSet.obj ((WB KGeom).A.obj.obj (PiSegal.P 1))) _⦋0⦌)

/-- The image of `w₀` in the middle object of `sGamma`. -/
abbrev w₀' : (PtSSet.toSSet.obj ((WB sGamma).A.obj.obj (PiSegal.P 1))) _⦋0⦌ :=
  (PtSSet.toSSet.map ((WBmap unitΓ).f.hom.app (PiSegal.P 1))).app _ w₀

lemma rMap_zR : rMap.app _ ((UniverseGeneralGammaRectification.zR KGeom).app _ w₀) = (UniverseGeneralGammaRectification.zR sGamma).app _ (w₀' w₀) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) w₀) (UniverseGeneralGammaRectification.zR_natural unitΓ)).symm

/-- **`sUnitSpec` is a stable weak equivalence as soon as `H_*(unitΓ(𝟏))` is the sequential colimit along the
Γ-fold action of a line vertex.** -/
theorem sUnitSpec_stable_of_act
    (hS : ∀ q, SeqData (actH KGeom KGeom_isSpecial ((UniverseGeneralGammaRectification.zL KGeom).app _ w₀) q).hom
      (actH sGamma sGamma_isSpecial ((UniverseGeneralGammaRectification.zL sGamma).app _ (w₀' w₀)) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q).hom) :
    Spectrum.IsStableWeakEquivalence sUnitSpec := by
  refine sUnitSpec_stable_of_rect_seq ((UniverseGeneralGammaRectification.zR KGeom).app _ w₀) fun q => ?_
  let eK := (eH KGeom KGeom_isSpecial q).toLinearEquiv
  let eS := (eH sGamma sGamma_isSpecial q).toLinearEquiv
  have hK := eH_lT KGeom KGeom_isSpecial w₀ q
  have hS' := eH_lT sGamma sGamma_isSpecial (w₀' w₀) q
  have hN := eH_natural KGeom_isSpecial sGamma_isSpecial unitΓ q
  refine SeqLoc.seqData_congr _ eK.symm eS.symm (fun x => ?_) (fun y => ?_) (fun x => ?_) (hS q)
  · apply eK.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eK.symm x)) hK
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH KGeom KGeom_isSpecial q).hom.hom
      ((SSet.homologyMap (GrouplikeOmegaSpectrum.lT ((UniverseGeneralGammaRectification.zR KGeom).app _ w₀)) Zc q).hom (eK.symm x))
    rw [this]
    change _ = (actH KGeom KGeom_isSpecial _ q).hom (eK (eK.symm x))
    rw [LinearEquiv.apply_symm_apply]
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eS.symm y)) hS'
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH sGamma sGamma_isSpecial q).hom.hom
      ((SSet.homologyMap (GrouplikeOmegaSpectrum.lT (C := AB sGamma) (rMap.app _ ((UniverseGeneralGammaRectification.zR KGeom).app _ w₀))) Zc q).hom (eS.symm y))
    rw [rMap_zR, this]
    change _ = (actH sGamma sGamma_isSpecial _ q).hom (eS (eS.symm y))
    rw [LinearEquiv.apply_symm_apply]
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have := congrArg (fun g => g.hom (eK.symm x)) hN
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change _ = (eH sGamma sGamma_isSpecial q).hom.hom
      ((SSet.homologyMap (PtSSet.toSSet.map (ABmap unitΓ).f) Zc q).hom (eK.symm x))
    rw [← this]
    change _ = (SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q).hom (eK (eK.symm x))
    rw [LinearEquiv.apply_symm_apply]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
