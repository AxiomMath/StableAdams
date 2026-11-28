module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory MonoidalCategory
  StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

namespace StableAdams.MonoidalStableHomotopyCategory

abbrev cofStableW : MorphismProperty CofSp := WCW WOmega

instance cofStableW_isMonoidal : cofStableW.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' cofStableW
    (fun f g hf hg ↦ WCW_tensor WOmega f g hf hg)

abbrev SpectralMonoidalHo :=
  LocalizedMonoidal cofStableW.Q cofStableW (Iso.refl (cofStableW.Q.obj (𝟙_ CofSp)))

def cofibrantToMonoidalHo : CofSp ⥤ SpectralMonoidalHo :=
  Localization.Monoidal.toMonoidalCategory cofStableW.Q cofStableW (Iso.refl _)

instance : cofibrantToMonoidalHo.Monoidal :=
  inferInstanceAs
    (Localization.Monoidal.toMonoidalCategory cofStableW.Q cofStableW (Iso.refl _)).Monoidal

instance : cofibrantToMonoidalHo.IsLocalization cofStableW := by
  change cofStableW.Q.IsLocalization cofStableW
  infer_instance

theorem cofibrantToMonoidalHo_inverts : cofStableW.IsInvertedBy cofibrantToMonoidalHo :=
  Localization.inverts cofibrantToMonoidalHo cofStableW

end StableAdams.MonoidalStableHomotopyCategory
