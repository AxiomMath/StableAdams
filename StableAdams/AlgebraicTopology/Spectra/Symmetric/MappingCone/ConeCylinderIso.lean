module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.ArbitraryTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial MorphismProperty
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
open scoped ZeroObject StableAdams.IntervalObjectMappingCone
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

def unitTensorIso (A : SymmetricSpectrum) :
    A ⊗ (freeSpectrum 0).obj (𝟙_ _) ≅ A :=
  whiskerLeftIso A (Functor.Monoidal.εIso (freeSpectrum 0)).symm ≪≫ ρ_ A

theorem unitTensorIso_hom (A : SymmetricSpectrum) :
    (unitTensorIso A).hom = eU (L := freeSpectrum 0) A := rfl

theorem endpoint_factor (A : SymmetricSpectrum) (i : Fin 2) :
    tensorPoint (intervalEnd i) A =
      (unitTensorIso A).inv ≫ A ◁ (freeSpectrum 0).map (endpt i) := by
  simp only [tensorPoint, intervalEnd, MonoidalCategory.whiskerLeft_comp,
    unitTensorIso, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Functor.Monoidal.εIso_hom, Category.assoc]

@[reassoc] theorem endpoint_tk (A : SymmetricSpectrum) (i : Fin 2) :
    tensorPoint (intervalEnd i) A ≫ (tkA A Iplus).hom =
      (StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).inv ≫ (spTensor.obj A).map (endpt i) := by
  rw [endpoint_factor, Category.assoc, tk_natK']
  have hu : (unitTensorIso A).inv ≫ (tkA A (𝟙_ _)).hom =
      (StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).inv := by
    apply (cancel_mono (StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).hom).1
    rw [Category.assoc, tk_eU, ← unitTensorIso_hom, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [← Category.assoc, hu]

@[reassoc] theorem endpoint_tk_inv (A : SymmetricSpectrum) (i : Fin 2) :
    (spTensor.obj A).map (endpt i) ≫ (tkA A Iplus).inv =
      (StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).hom ≫ tensorPoint (intervalEnd i) A := by
  apply (cancel_mono (tkA A Iplus).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    endpoint_tk, Iso.hom_inv_id_assoc]

def coneStdMap (A : SymmetricSpectrum) :
    cone intervalSpectrum (intervalEnd 1) A ⟶ Cyl (0 : A ⟶ (0 : SymmetricSpectrum)) :=
  pushout.map _ _ _ _ (tkA A Iplus).hom (𝟙 _) (StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).inv
    (endpoint_tk A 1) (by simp)

instance coneStdMap_isIso (A : SymmetricSpectrum) : IsIso (coneStdMap A) := by
  unfold coneStdMap
  infer_instance

@[simp, reassoc] theorem coneStdMap_path (A : SymmetricSpectrum) :
    conePath intervalSpectrum (intervalEnd 1) A ≫ coneStdMap A =
      (tkA A Iplus).hom ≫ pushout.inl _ _ := pushout.inl_desc _ _ _

@[reassoc] theorem coneStdMap_base (A : SymmetricSpectrum) :
    coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ≫ coneStdMap A =
      cylIncl (0 : A ⟶ (0 : SymmetricSpectrum)) := by
  rw [coneBase, Category.assoc, coneStdMap_path, endpoint_tk_assoc]
  rfl

theorem endpointPair_cof (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (endpointPair intervalSpectrum (intervalEnd 0) (intervalEnd 1) A) := by
  intro X Y p hp
  constructor
  intro u v sq
  have h0 : tensorPoint (intervalEnd 0) A ≫ v = coprod.inl ≫ u ≫ p := by
    have e := congrArg (fun t ↦ coprod.inl ≫ t) sq.w
    simpa only [endpointPair, coprod.inl_desc_assoc, Category.assoc] using e.symm
  have h1 : tensorPoint (intervalEnd 1) A ≫ v = coprod.inr ≫ u ≫ p := by
    have e := congrArg (fun t ↦ coprod.inr ≫ t) sq.w
    simpa only [endpointPair, coprod.inr_desc_assoc, Category.assoc] using e.symm
  obtain ⟨H, H0, H1, Hp⟩ := edge_lift_triv A hA p ((rlp_genI_iff p).1 hp)
    ((StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).hom ≫ coprod.inl ≫ u)
    ((StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).hom ≫ coprod.inr ≫ u)
    ((tkA A Iplus).inv ≫ v)
    (by rw [endpoint_tk_inv_assoc, h0, Category.assoc, Category.assoc])
    (by rw [endpoint_tk_inv_assoc, h1, Category.assoc, Category.assoc])
  refine ⟨⟨{ l := (tkA A Iplus).hom ≫ H, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply coprod.hom_ext
    · rw [endpointPair, coprod.inl_desc_assoc, endpoint_tk_assoc, H0, Iso.inv_hom_id_assoc]
    · rw [endpointPair, coprod.inr_desc_assoc, endpoint_tk_assoc, H1, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, Hp, Iso.hom_inv_id_assoc]

end StableAdams.IntervalObjectMappingCone
