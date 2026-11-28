module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.DerivedMappingSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

local instance stableHo_isLocalization : Ho.IsLocalization (weakEquivalences Stable.{1}) := by
  have eq : weakEquivalences Stable.{1} = RelativeCategoryHammocks.stableWeakEquivalences.{1} :=
    MorphismProperty.ext _ _ (fun {_ _} f => StableDerivedMappingSpace.stable_weak_iff f)
  rw [eq]
  infer_instance

theorem stableHomotopyGroupMap_surjective_on_cofibrant_fibrant (E F : Stable.{1})
    [IsCofibrant E] [IsFibrant F] :
    Function.Surjective (Ho.map : (E ⟶ F) → (Ho.obj E ⟶ Ho.obj F)) :=
  @map_surjective_of_isLocalization Stable.{1} _ _ _ _ Ho stableHo_isLocalization
    E F _ _

private theorem stableWeakOfModelWeak {E F : Stable.{1}} (f : E ⟶ F) [WeakEquivalence f] :
    IsStableWeakEquivalence (f : (E : Spectrum.{1}) ⟶ (F : Spectrum.{1})) :=
  (StableDerivedMappingSpace.stable_weak_iff f).1 ((weakEquivalence_iff f).1 inferInstance)

variable (p : ℕ) [Fact p.Prime]

private abbrev kuCofibrant : Stable.{1} :=
  CofibrantObject.HoCat.resolutionObj (kuLocalRankPullback p)

/-- A fixed bifibrant replacement of the marked integral-rank source. -/
def placKuBifibrant : Stable.{1} := FibrantObject.HoCat.resolutionObj (kuCofibrant p)

instance : IsCofibrant (placKuBifibrant p) := by
  unfold placKuBifibrant
  infer_instance

instance : IsFibrant (placKuBifibrant p) := by
  unfold placKuBifibrant
  infer_instance

/-- The comparison carries the actual cofibrant and fibrant replacement roof. -/
def placKuBifibrantIso : Ho.obj (placKuBifibrant p) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}) :=
  (Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (FibrantObject.HoCat.iResolutionObj (kuCofibrant p)) (stableWeakOfModelWeak _)).symm ≪≫
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (CofibrantObject.HoCat.pResolutionObj (kuLocalRankPullback p)) (stableWeakOfModelWeak _)

variable (q : ℕ) [Fact q.Prime]
variable (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))

private def bifibrantAction :
    Ho.obj (placKuBifibrant p) ⟶ Ho.obj (placKuBifibrant p) :=
  (placKuBifibrantIso p).hom ≫ hoConjugate (fractureAdamsOperation p q) s ≫ (placKuBifibrantIso p).inv

private theorem exists_strictConjAdams :
    ∃ f : placKuBifibrant p ⟶ placKuBifibrant p, Ho.map f = bifibrantAction p q s :=
  stableHomotopyGroupMap_surjective_on_cofibrant_fibrant (placKuBifibrant p) (placKuBifibrant p)
    (bifibrantAction p q s)

/-- A strict representative of the conjugated marked Adams operation on the
fixed bifibrant underlined (ku) model. -/
def placStrictConjAdams : placKuBifibrant p ⟶ placKuBifibrant p :=
  (exists_strictConjAdams p q s).choose

private theorem placStrictConjAdams_map :
    Ho.map (placStrictConjAdams p q s) = bifibrantAction p q s :=
  (exists_strictConjAdams p q s).choose_spec

/-- The replacement roof intertwines the strict representative with the
specified marked operation transported along the actual source comparison. -/
theorem placStrictConjAdams_comparison :
    Ho.map (placStrictConjAdams p q s) ≫ (placKuBifibrantIso p).hom =
      (placKuBifibrantIso p).hom ≫ hoConjugate (fractureAdamsOperation p q) s := by
  rw [placStrictConjAdams_map]
  simp only [bifibrantAction, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end StableAdams.PLocalStableAdamsConjecture
