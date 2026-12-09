module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.TwoPointTensor
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.LevelwiseColimit
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal comparison for the retained parallel cylinder

The Γ interval pushout uses the ordered two-point tensor span.
The comparison below binds its entire interval and base legs to the retained
spectral coproduct-span cylinder; no cofibrant replacement is silently identified
with this ordinary pushout.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C : GammaSpace.{u}} (a b : B ⟶ C)

/-- The ordered Γ interval pushout of an arbitrary strict parallel pair. -/
abbrev gammaCylinder : GammaSpace.{u} :=
  pushout (tensMapR B ends) (endptGamma a b)

/-- The base inclusion of the Γ interval pushout. -/
abbrev gammaBase : C ⟶ gammaCylinder a b := pushout.inr _ _

/-- The full Γ interval leg. -/
abbrev gammaHomotopy : tensObj B interval ⟶ gammaCylinder a b := pushout.inl _ _

/-- Spectrification preserves the actual two-point tensor-span pushout. -/
theorem nabla_tensorSpan_isPushout :
    IsPushout (Spectrum.tensorMapRight B.nabla ends)
      (endptS (GammaSpace.nablaMap a) (GammaSpace.nablaMap b))
      (nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy a b))
      (GammaSpace.nablaMap (gammaBase a b)) := by
  have h := (IsPushout.of_hasPushout (tensMapR B ends) (endptGamma a b)).map nablaFunctor.{u}
  refine IsPushout.of_iso h (nablaTensIso B twoPoints) (nablaTensIso B interval)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact nablaTens_natural_right B ends
  · rw [Iso.refl_hom, Category.comp_id, ← nabla_endpt a b]
    change _ = nablaTensHom B twoPoints ≫ nablaTensInv B twoPoints ≫ _
    rw [← Category.assoc, show nablaTensHom B twoPoints ≫ nablaTensInv B twoPoints = 𝟙 _ from
      (nablaTensIso B twoPoints).hom_inv_id, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id]
    change _ = nablaTensHom B interval ≫ nablaTensInv B interval ≫ _
    rw [← Category.assoc, show nablaTensHom B interval ≫ nablaTensInv B interval = 𝟙 _ from
      (nablaTensIso B interval).hom_inv_id, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

/-- The same apex is a pushout of the literal retained spectral coproduct span. -/
theorem nabla_parallelSpan_isPushout :
    IsPushout (coprod.desc (GammaSpace.nablaMap a) (GammaSpace.nablaMap b))
      (endpoints B.nabla) (GammaSpace.nablaMap (gammaBase a b))
      (nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy a b)) := by
  refine IsPushout.of_iso (nabla_tensorSpan_isPushout a b).flip
    (twoSpectrumIso B.nabla).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Iso.inv_comp_eq (twoSpectrumIso B.nabla)).2
      (twoSpectrumIso_desc (GammaSpace.nablaMap a) (GammaSpace.nablaMap b)).symm |>.symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact ((Iso.inv_comp_eq (twoSpectrumIso B.nabla)).2 (twoSpectrumIso_ends B.nabla).symm).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The canonical comparison from the retained parallel cylinder, after binding its span. -/
def comparison :
    parallelCylinder (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ⟶
      (gammaCylinder a b).nabla :=
  (nabla_parallelSpan_isPushout a b).isoPushout.inv

/-- The comparison binds the actual retained base leg to spectrification of the Γ base. -/
theorem comparison_base :
    base (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ comparison a b =
      GammaSpace.nablaMap (gammaBase a b) :=
  (nabla_parallelSpan_isPushout a b).inl_isoPushout_inv

/-- The comparison binds every point of the retained interval leg, not just its endpoints. -/
theorem comparison_interval :
    homotopy (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ comparison a b =
      nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy a b) :=
  (nabla_parallelSpan_isPushout a b).inr_isoPushout_inv

/-- The bound ordinary pushout comparison is an isomorphism. -/
instance comparison_isIso : IsIso (comparison a b) := by
  unfold comparison
  infer_instance

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
