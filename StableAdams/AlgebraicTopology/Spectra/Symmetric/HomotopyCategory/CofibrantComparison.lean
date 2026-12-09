module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.StableMonoidal
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory MonoidalCategory
  StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
  StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

namespace StableAdams.MonoidalStableHomotopyCategory

abbrev symStableHo := WOmega.Localization

abbrev cofInclusionToHo : CofSp ⥤ symStableHo :=
  ObjectProperty.ι IsCof ⋙ WOmega.Q

theorem cofInclusionToHo_inverts : cofStableW.IsInvertedBy cofInclusionToHo :=
  fun _ _ f hf ↦ Localization.inverts WOmega.Q WOmega f.hom hf

abbrev monoidalHoToSymHo : SpectralMonoidalHo ⥤ symStableHo :=
  Localization.lift cofInclusionToHo cofInclusionToHo_inverts cofibrantToMonoidalHo

abbrev cofReplacementToHo : SymmetricSpectrum ⥤ SpectralMonoidalHo :=
  QcF ⋙ cofibrantToMonoidalHo

theorem cofReplacementToHo_inverts : WOmega.IsInvertedBy cofReplacementToHo :=
  fun _ _ f hf ↦ cofibrantToMonoidalHo_inverts (QcF.map f) (QcF_rel WOmega f hf)

abbrev symHoToMonoidalHo : symStableHo ⥤ SpectralMonoidalHo :=
  Localization.lift cofReplacementToHo cofReplacementToHo_inverts WOmega.Q

theorem qCof_mem_general (W : MorphismProperty SymmetricSpectrum) [CofW W]
    [W.IsMultiplicative] (X : CofSp) : WCW W (qCof.app X) := q_W W X.obj

theorem qCof_mem (X : CofSp) : cofStableW (qCof.app X) :=
  qCof_mem_general WOmega X

def qCofIso : (ObjectProperty.ι IsCof ⋙ QcF) ⋙ cofibrantToMonoidalHo ≅
    (𝟭 CofSp) ⋙ cofibrantToMonoidalHo := by
  let t := Functor.whiskerRight qCof cofibrantToMonoidalHo
  have : ∀ X : CofSp, IsIso (t.app X) := by
    intro X
    change IsIso (cofibrantToMonoidalHo.map (qCof.app X))
    exact cofibrantToMonoidalHo_inverts (qCof.app X) (qCof_mem X)
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 this
  exact asIso t

def qInclIso : (QcF ⋙ ObjectProperty.ι IsCof) ⋙ WOmega.Q ≅
    (𝟭 SymmetricSpectrum) ⋙ WOmega.Q := by
  let t := Functor.whiskerRight qIncl WOmega.Q
  have : ∀ X, IsIso (t.app X) := fun X ↦
    Localization.inverts WOmega.Q WOmega (qIncl.app X) (q_W WOmega X)
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 this
  exact asIso t

def cofInclusionReplacementIso : cofInclusionToHo ⋙ symHoToMonoidalHo ≅
    cofibrantToMonoidalHo :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.ι IsCof)
      (Localization.fac cofReplacementToHo cofReplacementToHo_inverts WOmega.Q) ≪≫
    (Functor.associator _ _ _).symm ≪≫ qCofIso ≪≫ Functor.leftUnitor _

def cofReplacementInclusionIso : cofReplacementToHo ⋙ monoidalHoToSymHo ≅ WOmega.Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft QcF
      (Localization.fac cofInclusionToHo cofInclusionToHo_inverts cofibrantToMonoidalHo) ≪≫
    (Functor.associator _ _ _).symm ≪≫ qInclIso ≪≫ Functor.leftUnitor _

def spectralMonoidalComparison : SpectralMonoidalHo ≌ symStableHo :=
  Localization.equivalence cofibrantToMonoidalHo cofStableW WOmega.Q WOmega
    cofInclusionToHo monoidalHoToSymHo cofReplacementToHo symHoToMonoidalHo
    cofInclusionReplacementIso cofReplacementInclusionIso

end StableAdams.MonoidalStableHomotopyCategory
