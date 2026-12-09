module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.TwoPointTensor
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.SequentialMappingCone.SequentialCone

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option quotPrecheck false

open private intervalEnd from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
open private bothEnds attachEnds from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus

variable {K : SSet.{u}} (f : K ⟶ K)

private def labelInclusion (K : SSet.{u}) (b : Bool) : K ⟶ (K ⊗ twoPoints) where
  app _ := TypeCat.ofHom fun x => (x, ULift.up b)
  naturality _ _ _ := rfl

private def labelDesc (s : BinaryCofan K K) : (K ⊗ twoPoints) ⟶ s.pt where
  app k := TypeCat.ofHom fun x => if x.2.down then s.inr.app k x.1 else s.inl.app k x.1
  naturality k l h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨b⟩⟩
    cases b
    · exact NatTrans.naturality_apply s.inl h x
    · exact NatTrans.naturality_apply s.inr h x

private def labelCofan (K : SSet.{u}) := BinaryCofan.mk (labelInclusion K false) (labelInclusion K true)

private def labelIsColimit (K : SSet.{u}) : IsColimit (labelCofan K) :=
  BinaryCofan.isColimitMk labelDesc (fun _ => rfl) (fun _ => rfl) (fun s m h₀ h₁ => by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨b⟩⟩
    cases b
    · exact congrArg (fun h : K ⟶ s.pt => h.app k x) h₀
    · exact congrArg (fun h : K ⟶ s.pt => h.app k x) h₁)

/-- The two copies of the source identify with its product with the two ordered points. -/
def simplicialTorusEndpointLabelsIso (K : SSet.{u}) : K ⨿ K ≅ (K ⊗ twoPoints) :=
  (coprodIsCoprod K K).coconePointUniqueUpToIso (labelIsColimit K)

private theorem coprod_inl_label :
    coprod.inl ≫ (simplicialTorusEndpointLabelsIso K).hom = labelInclusion K false :=
  (coprodIsCoprod K K).fac (labelCofan K) ⟨WalkingPair.left⟩

private theorem coprod_inr_label :
    coprod.inr ≫ (simplicialTorusEndpointLabelsIso K).hom = labelInclusion K true :=
  (coprodIsCoprod K K).fac (labelCofan K) ⟨WalkingPair.right⟩

/-- Attach the false endpoint by the identity and the true endpoint by the endomorphism. -/
def simplicialTorusProductAttach : (K ⊗ twoPoints) ⟶ K where
  app k := TypeCat.ofHom fun x => if x.2.down then f.app k x.1 else x.1
  naturality k l h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨b⟩⟩
    cases b
    · rfl
    · exact NatTrans.naturality_apply f h x

private theorem label_interval :
    (simplicialTorusEndpointLabelsIso K).hom ≫ (𝟙 K ⊗ₘ ends) = bothEnds K := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod_inl_label]
    exact (coprod.inl_desc (intervalEnd K 0) (intervalEnd K 1)).symm
  · rw [← Category.assoc, coprod_inr_label]
    exact (coprod.inr_desc (intervalEnd K 0) (intervalEnd K 1)).symm

private theorem label_attach :
    (simplicialTorusEndpointLabelsIso K).hom ≫ simplicialTorusProductAttach f = attachEnds f := by
  apply coprod.hom_ext
  · rw [← Category.assoc, coprod_inl_label]
    exact (coprod.inl_desc (𝟙 K) f).symm
  · rw [← Category.assoc, coprod_inr_label]
    exact (coprod.inr_desc (𝟙 K) f).symm

/-- The coproduct-endpoint pushout is also a pushout of the two product-endpoint arrows. -/
private theorem productEndpoints_isPushout :
    IsPushout ((𝟙 K ⊗ₘ ends)) (simplicialTorusProductAttach f)
      (simplicialTorusCylinder f) (simplicialTorusVertex f) := by
  apply (IsPushout.of_hasPushout (bothEnds K) (attachEnds f)).of_iso
    (simplicialTorusEndpointLabelsIso K) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom, Category.comp_id, label_interval]
  · rw [Iso.refl_hom, Category.comp_id, label_attach]
  · simp [simplicialTorusCylinder]
  · simp [simplicialTorusVertex]

/-- The two endpoint models of the same unpointed simplicial torus agree. -/
def simplicialEndPushoutProductIso :
    simplicialEndPushout f ≅ pushout ((𝟙 K ⊗ₘ ends)) (simplicialTorusProductAttach f) :=
  (productEndpoints_isPushout f).isoPushout

theorem simplicialEndPushoutProductIso_vertex :
    simplicialTorusVertex f ≫ (simplicialEndPushoutProductIso f).hom = pushout.inr _ _ :=
  (productEndpoints_isPushout f).inr_isoPushout_hom

theorem simplicialEndPushoutProductIso_cylinder :
    simplicialTorusCylinder f ≫ (simplicialEndPushoutProductIso f).hom = pushout.inl _ _ :=
  (productEndpoints_isPushout f).inl_isoPushout_hom

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
