module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting against `i □ j₊` and corner maps of mapping spaces

* `lift_spTensor_pp_iff_plus`, `spPPIsoPlus`: lifting against `i □ j₊` (any simplicial `j`) is
  lifting of `j` against the underlying corner map of `Map(i, q)` (the `bdryPlus` case
  `lift_spTensor_pp_iff`, generalized to `plus.map j`).
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Lifting against `i □ j₊` (tensor `spTensor`) is lifting of `j` against the corner map. -/
theorem lift_spTensor_pp_iff_plus {A A' E B : SymmetricSpectrum} (i : A ⟶ A') {K L : SSet.{0}}
    (j : K ⟶ L) (q : E ⟶ B) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)).ι q ↔
      HasLiftingProperty j (cornerMap i q) := by
  have h1 := mapAdj₂.hasLiftingProperty_iff
    ((Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)).ofNatIso tkIso.symm)
    (Functor.PullbackObjObj.ofHasPullback MapG i q)
  have h2 : HasLiftingProperty
      ((Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)).ofNatIso tkIso.symm).ι q ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)).ι q :=
    hasLiftingProperty_comp_iso_iff _ ((tkIso.symm.app A').app _) q
  rw [← h2, h1, plus_hasLiftingProperty_iff]

/-- The `spTensor` corner with `j₊` is the `TK` corner. -/
noncomputable def spPPIsoPlus {A A' : SymmetricSpectrum} (i : A ⟶ A') {K L : SSet.{0}} (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)).ι ≅
      CategoryTheory.Arrow.mk (ppSq i (plus.map j)).ι :=
  let sq := Functor.PushoutObjObj.ofHasPushout spTensor i (plus.map j)
  let sq' := sq.ofNatIso tkIso.symm
  CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk sq.ι)
      (g := CategoryTheory.Arrow.mk sq'.ι) (Iso.refl _) ((tkIso.symm.app _).app _)
      (Category.id_comp _) ≪≫
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := CategoryTheory.Arrow.mk i)
      (f₁' := CategoryTheory.Arrow.mk i) (f₂ := CategoryTheory.Arrow.mk (plus.map j)) sq'
      (ppSq i (plus.map j)) (Iso.refl _)

end StableAdams.ConnectiveComplexKTheory.SymStab
