module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.PointedSmashIsoLeftUnit
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "F" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed
local notation "S" => symmetricSuspension
local notation "t" => symmetricSuspensionTensor

private theorem symmetricSuspension_leftUnit (A : PointedSSet.{0}) :
    (λ_ ((S).obj A)).hom =
      (symmetricSuspensionUnit.hom ▷ (S).obj A) ≫
        (t (𝟙_ PointedSSet.{0}) A).hom ≫ (S).map (λ_ A).hom := by
  apply ObjectProperty.hom_ext
  exact Functor.LaxMonoidal.left_unitality (freeSpectrum 0) A

@[reassoc]
private theorem symmetricSuspension_naturalLeft {A B : PointedSSet.{0}} (f : A ⟶ B) (C : PointedSSet.{0}) :
    ((S).map f ▷ (S).obj C) ≫ (t B C).hom =
      (t A C).hom ≫ (S).map (f ▷ C) := by
  apply ObjectProperty.hom_ext
  exact Functor.LaxMonoidal.μ_natural_left (freeSpectrum 0) f C

theorem asCofSpectrumSmash_leftUnit (A : PtSSet.{0}) :
    ((orderedSpectrumIso []).hom ▷ asCofSpectrum A) ≫
      (asCofSpectrumSmash ptS0 A).hom ≫ asCofSpectrumMap (unitorS0 A).inv =
      (λ_ (asCofSpectrum A)).hom := by
  let A' := (F).obj A
  let U' := (F).obj (ptS0 : PtSSet.{0})
  change ((symmetricSuspensionUnit ≪≫ (S).mapIso (asIso pointwiseUnitMap).symm).hom ▷ (S).obj A') ≫
    (t U' A' ≪≫ (S).mapIso (pointwiseTensorIso ptS0 A)).hom ≫
      (S).map ((F).map (unitorS0 A).inv) = (λ_ ((S).obj A')).hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [← (S).map_comp, pointwiseTensorIso_leftUnit, (S).map_comp,
    ← symmetricSuspension_naturalLeft_assoc]
  have hu : (asIso pointwiseUnitMap).inv ≫ pointwiseUnitMap = 𝟙 _ :=
    (asIso pointwiseUnitMap).inv_hom_id
  rw [← comp_whiskerRight_assoc ((S).map (asIso pointwiseUnitMap).inv) ((S).map pointwiseUnitMap),
    ← (S).map_comp, hu, (S).map_id, id_whiskerRight, Category.id_comp]
  exact (symmetricSuspension_leftUnit A').symm

end StableAdams.EvenPicardSpectrum.MayRectification
