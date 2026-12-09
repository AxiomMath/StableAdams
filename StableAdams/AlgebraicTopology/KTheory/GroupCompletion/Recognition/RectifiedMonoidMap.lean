module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.LevelOneZigzag
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Spectrum
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.AcyclicFiberCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual unit `sUnitSpec` from the McDuff–Segal hypotheses on its rectified monoid map

For the literal `sUnitSpec = ∇(unitΓ) : kuGeom ⟶ sku` (`unitΓ : KGeom ⟶ sGamma`, both special):

* `rMon`, `rMap`: the rectifications of `KGeom` and `sGamma` as strict simplicial monoids
  `sMon (AB KGeom)`, `sMon (AB sGamma)`, and the strict monoid map `sMonMap (ABmap unitΓ)` induced by the actual
  unit;
* **`sUnitSpec_stable_of_rect`**: `sUnitSpec` is a stable weak equivalence as soon as the McDuff–Segal hypotheses
  hold for `rMap` (left translations of the target weak, right translation by `rMap ℓ` an integral
  quasi-isomorphism, and `H_*(rMap)` the localization at right translation by `ℓ`). The proof is `sUnitSpec_stable_of_fibre_acyclic` with the fibre acyclicity of `RectBar.tAcyclic_hofib_nablaOne`.

No hypothesis concerns `sUnitSpec` itself; the remaining inputs are statements about the strict monoid map `rMap`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification RectBar SBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre

/-- The rectified strict simplicial monoid of `KGeom`. -/
abbrev rMonK : SimplexCategoryᵒᵖ ⥤ MonCat.{0} := sMon (AB KGeom)

/-- The rectified strict simplicial monoid of `sGamma`. -/
abbrev rMonS : SimplexCategoryᵒᵖ ⥤ MonCat.{0} := sMon (AB sGamma)

/-- **The strict monoid map induced by the actual unit.** -/
abbrev rMap : rMonK ⟶ rMonS := sMonMap (ABmap unitΓ)

/-- **The actual unit is a stable weak equivalence under the McDuff–Segal hypotheses on its rectification.** -/
theorem sUnitSpec_stable_of_rect (ℓ : rMonK.obj (op ⦋0⦌))
    (hLG : ∀ c : rMonS.obj (op ⦋0⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr (𝟙 rMonS) c))
    (hq : QuasiIso (SSet.chainComplexMap (rTrVia rMap ℓ).g Zc))
    (ha : ∀ q (y : ((SSet.homologyFunctor Zc q).obj (rMonS ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor Zc q).obj (rMonK ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia rMap ℓ).g Zc q))^[k] y = SSet.homologyMap (kVia rMap).g Zc q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor Zc q).obj (rMonK ⋙ forget MonCat))),
      SSet.homologyMap (kVia rMap).g Zc q x = SSet.homologyMap (kVia rMap).g Zc q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x') :
    Spectrum.IsStableWeakEquivalence sUnitSpec :=
  sUnitSpec_stable_of_fibre_acyclic fun x m hm =>
    tAcyclic_hofib_nablaOne unitΓ StableAdams.ConnectiveComplexKTheory.KGeom.KGeom_isSpecial sGamma_isSpecial ℓ hLG hq ha hb x m hm

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
