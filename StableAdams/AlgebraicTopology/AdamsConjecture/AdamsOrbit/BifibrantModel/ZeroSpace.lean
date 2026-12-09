module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.ZeroSpace
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.EtaleHomotopyType
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

private abbrev raw (E : Spectrum.{1}) := PtSSet.toSSet.obj (E.E 0)
private abbrev spaceHo := SSetW.weakEquivalences.{1}.Q
private abbrev unit (E : Spectrum.{1}) := PtSSet.toSSet.map ((qUnitNat.app E).f 0)
private def entrance (E : Spectrum.{1}) := spaceHo.map (unit E) ≫ (derivedZeroSpaceFacIso.app E).inv

private theorem entrance_natural {E F : Spectrum.{1}} (f : E ⟶ F) :
    spaceHo.map (PtSSet.toSSet.map (f.f 0)) ≫ entrance F =
      entrance E ≫ derivedZeroSpace.map (Ho.map f) := by
  have h := congrArg (fun t => t.f 0) (qUnitNat.naturality f)
  simp only [Functor.id_map, Spectrum.comp_f] at h
  have hQ := congrArg (fun t => spaceHo.map (PtSSet.toSSet.map t)) h
  simp only [Functor.map_comp] at hQ
  rw [entrance, entrance, derivedZeroSpace_map]
  change _ ≫ spaceHo.map (unit F) ≫ (derivedZeroSpaceFacIso.app F).inv =
    (spaceHo.map (unit E) ≫ (derivedZeroSpaceFacIso.app E).inv) ≫
      (derivedZeroSpaceFacIso.app E).hom ≫ spaceHo.map (PtSSet.toSSet.map ((qFunctor.map f).f 0)) ≫
      (derivedZeroSpaceFacIso.app F).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hQ).trans (Category.assoc _ _ _))

variable (p : ℕ) [Fact p.Prime]

private def bifibrantZeroIso : spaceHo.obj (raw (placKuBifibrant p)) ≅ derivedZeroSpace.obj (Ho.obj (placKuBifibrant p)) :=
  Localization.isoOfHom spaceHo SSetW.weakEquivalences (unit (placKuBifibrant p))
    (TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_of_isOmegaSpectrum ((SequentialStableModelStructure.isFibrant_stable_iff (placKuBifibrant p)).1 inferInstance).1 0) ≪≫
      (derivedZeroSpaceFacIso.app _).symm

def placKuBifibrantZeroBUIso : spaceHo.obj (raw (placKuBifibrant p)) ≅ spaceHo.obj (intTimesLocalBU p) :=
  bifibrantZeroIso p ≪≫ derivedZeroSpace.mapIso (placKuBifibrantIso p) ≪≫ kuZeroSpaceIso p

variable (q : ℕ) [Fact q.Prime]

theorem placStrictAdamsZero_comparison (e) :
    spaceHo.map (PtSSet.toSSet.map ((placStrictConjAdams p q (fractureToKuIsoOfRow p q e)).f 0)) ≫
      (placKuBifibrantZeroBUIso p).hom =
      (placKuBifibrantZeroBUIso p).hom ≫ placLocalBUAdams p q e := by
  let f := (placStrictConjAdams p q (fractureToKuIsoOfRow p q e) : Spectrum.Hom _ _)
  let i := placKuBifibrantIso p
  let j := kuZeroSpaceIso p
  let a := hoConjugate (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e)
  have h : Ho.map f ≫ i.hom = i.hom ≫ a := placStrictConjAdams_comparison p q _
  change spaceHo.map (PtSSet.toSSet.map (f.f 0)) ≫ entrance (placKuBifibrant p) ≫ derivedZeroSpace.map i.hom ≫ j.hom =
    (entrance (placKuBifibrant p) ≫ derivedZeroSpace.map i.hom ≫ j.hom) ≫ j.inv ≫ derivedZeroSpace.map a ≫ j.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, entrance_natural (E := (placKuBifibrant p : Spectrum.{1})) (F := (placKuBifibrant p : Spectrum.{1})) f, Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

end StableAdams.PLocalStableAdamsConjecture
