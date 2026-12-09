module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpace
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalClosed Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PointedSingularFamily StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

def nativePointedRealMap {A B : PointedSSet.{0}} (g : A ⟶ B) : realObj A ⟶ realObj B :=
  PtCGWH.homMk (SSet.toTop.map g.right).hom (RealizedFreeZeroLevel.map_base g)

theorem nativePointedMappingUnit_post (K : PointedSSet.{0}) {A B : PointedSSet.{0}} (g : A ⟶ B) :
    (ihom K).map g ≫ (ihom K).map (unit B) =
      (ihom K).map (unit A) ≫ (ihom K).map (singMap (nativePointedRealMap g)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Under.UnderMorphism.ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨⟨n⟩⟩ := n
  apply ((TopCat.of (realObj B)).toSSetObjEquivSet _).injective
  ext t
  change ((TopCat.of (realObj B)).toSSetObjEquivSet _ ((unit B).right.app _ (g.right.app _ a))) t =
    SSet.toTop.map g.right (((TopCat.of (realObj A)).toSSetObjEquivSet _ ((unit A).right.app _ a)) t)
  rw [unit_apply, unit_apply, simplex_naturality]

theorem nativePointedMappingUnit_weak (K A : PointedSSet.{0}) [SSet.KanComplex A.right] :
    SSetW.IsWeakEquivalence ((ihom K).map (unit A)).right := by
  let : SSet.KanComplex (sing (realObj A)).right :=
    Models.kanComplex_of_iso (singIso (realObj A)).symm
  apply StableAdams.ConnectiveComplexKTheory.SymStab.ihom_map_weak
  exact (KanQuillen.isWeakEquivalence_unit A.right).comp (SSetW.isWeakEquivalence_of_isIso (singIso (realObj A)).inv)

end StableAdams.EvenPicardSpectrum.MayRectification
