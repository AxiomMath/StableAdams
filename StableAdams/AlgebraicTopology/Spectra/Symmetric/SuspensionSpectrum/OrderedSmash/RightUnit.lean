module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.PointedSmashIso
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "fromPt" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed

private theorem nativeCofWhisker_hom (A : CofSp) {B C : CofSp} (f : B ⟶ C) :
    (A ◁ f).hom = A.obj ◁ f.hom := rfl

private theorem nativeCofRight_hom (A : CofSp) : (ρ_ A).hom.hom = (ρ_ A.obj).hom := rfl

private theorem symmetricSuspensionMap_hom {A B : PointedSSet.{0}} (f : A ⟶ B) :
    (symmetricSuspension.map f).hom = (freeSpectrum 0).map f := rfl

private theorem symmetricSuspensionUnit_hom :
    symmetricSuspensionUnit.hom.hom = Functor.LaxMonoidal.ε (freeSpectrum 0) := rfl

private theorem symmetricSuspensionTensor_hom (A B : PointedSSet.{0}) :
    (symmetricSuspensionTensor A B).hom.hom = Functor.LaxMonoidal.μ (freeSpectrum 0) A B := rfl

private theorem symmetricSuspension_right (A : PointedSSet.{0}) :
    (ρ_ (symmetricSuspension.obj A)).hom =
      symmetricSuspension.obj A ◁ symmetricSuspensionUnit.hom ≫
        (symmetricSuspensionTensor A (𝟙_ PointedSSet.{0})).hom ≫ symmetricSuspension.map (ρ_ A).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, nativeCofWhisker_hom, nativeCofRight_hom,
    symmetricSuspensionUnit_hom, symmetricSuspensionTensor_hom, symmetricSuspensionMap_hom]
  exact Functor.LaxMonoidal.right_unitality (freeSpectrum 0) A

@[reassoc]
private theorem symmetricSuspension_naturalRight {B C : PointedSSet.{0}} (A : PointedSSet.{0}) (f : B ⟶ C) :
    symmetricSuspension.obj A ◁ symmetricSuspension.map f ≫ (symmetricSuspensionTensor A C).hom =
      (symmetricSuspensionTensor A B).hom ≫ symmetricSuspension.map (A ◁ f) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, nativeCofWhisker_hom,
    symmetricSuspensionTensor_hom, symmetricSuspensionMap_hom]
  exact Functor.LaxMonoidal.μ_natural_right (freeSpectrum 0) A f

theorem orderedSpectrumIso_rightUnit (A : PtSSet.{0}) :
    (orderedSpectrumIso [A]).hom ≫ asCofSpectrumMap (rightUnitFold A) =
      (ρ_ (asCofSpectrum A)).hom := by
  let C := asCofSpectrum A
  let A' := (fromPt).obj A
  let U' := (fromPt).obj (ptS0 : PtSSet.{0})
  change (whiskerLeftIso C
      (symmetricSuspensionUnit ≪≫ symmetricSuspension.mapIso (asIso pointwiseUnitMap).symm) ≪≫
      (symmetricSuspensionTensor A' U' ≪≫ symmetricSuspension.mapIso (pointwiseTensorIso A ptS0))).hom ≫
    symmetricSuspension.map ((fromPt).map (rightUnitFold A)) = (ρ_ C).hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc, ← symmetricSuspension.map_comp,
    pointwiseTensorIso_rightUnit, symmetricSuspension.map_comp, ← symmetricSuspension_naturalRight_assoc]
  have hu : (asIso pointwiseUnitMap).inv ≫ pointwiseUnitMap = 𝟙 _ :=
    (asIso pointwiseUnitMap).inv_hom_id
  rw [← whiskerLeft_comp_assoc, Category.assoc, ← symmetricSuspension.map_comp, hu,
    symmetricSuspension.map_id, Category.comp_id]
  exact (symmetricSuspension_right A').symm

theorem orderedCofibrantRestriction_id (L : SSet.{0}) (xs : List PtSSet.{0}) :
    orderedCofibrantRestriction (𝟙 L) xs = 𝟙 _ := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    have h : cotensorRestriction (𝟙 L) A = 𝟙 _ := by
      rw [cotensorRestriction, CategoryTheory.Functor.map_id, PointedTwoPathCone.PtCone.mapPre_id]
    change (asCofSpectrumMap (cotensorRestriction (𝟙 L) A)) ⊗ₘ
      orderedCofibrantRestriction (𝟙 L) xs = _
    rw [h, ih]
    simp [asCofSpectrumMap]
    rfl

theorem cofibrantOrderedAction_eq_rightUnit (L : SSet.{0}) (A : PtSSet.{0})
    (F : smash (plus.obj L) (orderedTensor [A]) ⟶ A)
    (h : orderedAction F = rightUnitFold (ptCotensor L A)) :
    cofibrantOrderedAction F = (ρ_ (asCofSpectrum (ptCotensor L A))).hom := by
  let B := ptCotensor L A
  exact (congrArg (fun f : orderedTensor [B] ⟶ B ↦ (orderedSpectrumIso [B]).hom ≫ asCofSpectrumMap f)
      h).trans (orderedSpectrumIso_rightUnit B)

end StableAdams.EvenPicardSpectrum.MayRectification
