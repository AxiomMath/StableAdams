module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalClosed Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PointedSingularFamily StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem nativePointedSingularMappingIso_post (K : PointedSSet.{0}) {B D : PtCGWH.{0}} (h : B ⟶ D) :
    singMap ((ihom (realObj K)).map h) ≫ (mappingIso K D).hom =
      (mappingIso K B).hom ≫ (ihom K).map (singMap h) := by
  apply Under.UnderMorphism.ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply PointedSSet.ihom_obj_right_ext
  intro k f a
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨⟨k⟩⟩ := k
  apply ((TopCat.of D).toSSetObjEquivSet _).injective
  ext t
  change ((TopCat.of D).toSSetObjEquivSet _
    (((mapping K D).right.app _ ((singMap ((ihom (realObj K)).map h)).right.app _ g) :
      (PointedSSet.basedMaps K (sing D)).obj _).1.app _ f a)) t =
    h (((TopCat.of B).toSSetObjEquivSet _
      (((mapping K B).right.app _ g : (PointedSSet.basedMaps K (sing B)).obj _).1.app _ f a)) t)
  rw [mapping_apply, mapping_apply]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
