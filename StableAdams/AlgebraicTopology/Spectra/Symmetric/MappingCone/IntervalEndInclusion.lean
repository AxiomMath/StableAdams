module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.TensorPoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.IntervalSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.ConeCylinderIso
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Limits.instHasColimitsOfShapeOfHasCountableColimitsOfCountableCategory
  Limits.hasFiniteColimits_of_hasCountableColimits
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.IntervalObjectMappingCone

theorem endpoint_one_trivCof (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genJ0.rlp.llp (tensorPoint (intervalEnd 1) A) := by
  intro X Y p hp
  constructor
  intro u v sq
  obtain ⟨H, H1, Hp⟩ := edge_lift_fib A hA p ((rlp_genJ0_iff p).1 hp)
    ((StableAdams.SectionedFibrationClassification.SymSp.tensorUnitIso A).hom ≫ u) ((tkA A Iplus).inv ≫ v)
    (by rw [endpoint_tk_inv_assoc, ← sq.w, Category.assoc])
  refine ⟨⟨{ l := (tkA A Iplus).hom ≫ H, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [endpoint_tk_assoc, H1, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, Hp, Iso.hom_inv_id_assoc]

theorem endpoint_one_cof_weak (A : SymmetricSpectrum) (hA : genI.rlp.llp (initial.to A)) :
    genI.rlp.llp (tensorPoint (intervalEnd 1) A) ∧ WOmega (tensorPoint (intervalEnd 1) A) := by
  have ht := endpoint_one_trivCof A hA
  have hc : genI.rlp.llp (tensorPoint (intervalEnd 1) A) := by
    intro X Y p hp
    exact ht p ((rlp_genJ0_iff p).2
      (((levelF_levelW_iff p).2 ((rlp_genI_iff p).1 hp)).1))
  exact ⟨hc, levelW_le_WOmega _ (genJ0_cof_levelW _ ht)⟩

end StableAdams.IntervalObjectMappingCone
