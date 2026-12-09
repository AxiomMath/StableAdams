module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.RectifiedMonoidMap
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Translation
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.Reduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The translation hypotheses for the rectified unit hold

For a reduced Barratt–Eccles algebra `C` (universe `0`) with `π₀`-inverses (`GrouplikeOmegaSpectrum.RInv C`):

* `weak_lTr_sMon`: left translation of the strict simplicial monoid `sMon C` by a vertex is a weak equivalence (it
  is the right translation `GrouplikeOmegaSpectrum.rT`, weak by `GrouplikeOmegaSpectrum.rT_weak`);
* `weak_rTr_sMon`, `quasiIso_rTrVia`: right translation of `sMon C` by a vertex is the left translation
  `GrouplikeOmegaSpectrum.lT`, weak by `GrouplikeOmegaSpectrum.lT_weak`, hence an integral quasi-isomorphism.

For the actual unit (`rInv_sGamma`: the rectification of `sGamma` has `π₀`-inverses, by
`GrouplikeOmegaSpectrum.rInv_AB` and `sSp_grouplike`):

* **`sUnitSpec_stable_of_rect_loc`**: `sUnitSpec` is a stable weak equivalence as soon as `H_*(rMap)` satisfies the
  two localization conditions at right translation by a vertex `ℓ` of `sMon (AB KGeom)` (`ha`, `hb`). The
  translation hypotheses of `sUnitSpec_stable_of_rect` are discharged here.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification RectBar SBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {C : UniverseGeneralFreeAlgebraMonad.FreeEU.Tmonad.{0}.Algebra}

/-- **Left translation in `sMon C` is weak** under `π₀`-inverses. -/
theorem weak_lTr_sMon (hC : GrouplikeOmegaSpectrum.RInv C) (c : (sMon C).obj (op ⦋0⦌)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr (𝟙 (sMon C)) c) :=
  GrouplikeOmegaSpectrum.rT_weak hC c

/-- **Right translation in `sMon C` is weak** under `π₀`-inverses. -/
theorem weak_rTr_sMon (hC : GrouplikeOmegaSpectrum.RInv C) (c : (sMon C).obj (op ⦋0⦌)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rTr c).g :=
  GrouplikeOmegaSpectrum.lT_weak hC c

/-- **Right translation by `f ℓ` is an integral quasi-isomorphism** when the target has `π₀`-inverses. -/
theorem quasiIso_rTrVia {M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}} (f : M ⟶ sMon C) (hC : GrouplikeOmegaSpectrum.RInv C)
    (ℓ : M.obj (op ⦋0⦌)) : QuasiIso (SSet.chainComplexMap (rTrVia f ℓ).g Zc) :=
  quasiIso_of_weak _ (weak_rTr_sMon hC (f.app _ ℓ))

/-- **The rectification of `sGamma` has `π₀`-inverses.** -/
theorem rInv_sGamma : GrouplikeOmegaSpectrum.RInv (AB sGamma) :=
  GrouplikeOmegaSpectrum.rInv_AB sGamma sGamma_isSpecial sSp_grouplike

/-- **The actual unit is a stable weak equivalence as soon as `H_*` of its rectification is the localization at
right translation by a vertex.** -/
theorem sUnitSpec_stable_of_rect_loc (ℓ : rMonK.obj (op ⦋0⦌))
    (ha : ∀ q (y : ((SSet.homologyFunctor Zc q).obj (rMonS ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor Zc q).obj (rMonK ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia rMap ℓ).g Zc q))^[k] y = SSet.homologyMap (kVia rMap).g Zc q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor Zc q).obj (rMonK ⋙ forget MonCat))),
      SSet.homologyMap (kVia rMap).g Zc q x = SSet.homologyMap (kVia rMap).g Zc q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x') :
    Spectrum.IsStableWeakEquivalence sUnitSpec :=
  sUnitSpec_stable_of_rect ℓ (weak_lTr_sMon rInv_sGamma) (quasiIso_rTrVia rMap rInv_sGamma ℓ) ha hb

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
