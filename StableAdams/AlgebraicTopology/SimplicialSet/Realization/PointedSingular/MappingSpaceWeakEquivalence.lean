module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceCounit
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.PrecompHomotopyEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceIso
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularMapping

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit
open StableAdams.SectionedFibrationClassification.PointedSingularFamily

theorem singMap_realization_weak {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : Serre.IsCubicalWeakEquivalence (PtCGWH.Hom.toFun f)) :
    Serre.IsCubicalWeakEquivalence (SSet.toTop.map (singMap f).right).hom := by
  apply (counit_weak B).of_comp
  have h : (counit B).comp (SSet.toTop.map (singMap f).right).hom =
      (PtCGWH.Hom.toFun f).comp (counit A) :=
    ContinuousMap.ext (counit_natural f)
  rw [h]
  exact hf.comp (counit_weak A)

theorem counitPrecomp_weak (A B : PtCGWH.{0})
    [T2Space A] [CWComplex (Set.univ : Set A)] :
    Serre.IsCubicalWeakEquivalence (PtCGWH.Hom.toFun (counitPrecomp A B)) := by
  obtain ⟨e, he⟩ := exists_counit_basedHomotopyEquiv_cw A
  have hw := Serre.isCubicalWeakEquivalence_of_homotopyEquiv
    (RHomologyLocalizationMapping.precompBasedEquiv.{0} e B.pt)
  change Serre.IsCubicalWeakEquivalence (precompStar.{0} e.toFun e.map_base B.pt) at hw
  change Serre.IsCubicalWeakEquivalence (precompStar.{0} (counit A) (counit_base A) B.pt)
  simpa only [he] using hw

theorem family_realization_weak (A B : PtCGWH.{0})
    [T2Space A] [CWComplex (Set.univ : Set A)] :
    Serre.IsCubicalWeakEquivalence (SSet.toTop.map (family A B).right).hom := by
  rw [family_factorization, Under.comp_right, Functor.map_comp]
  change Serre.IsCubicalWeakEquivalence
    ((SSet.toTop.map (mapping (sing A) B).right).hom.comp
      (SSet.toTop.map (singMap (counitPrecomp A B)).right).hom)
  have h : Serre.IsCubicalWeakEquivalence (SSet.toTop.map (mapping (sing A) B).right).hom :=
    Serre.isCubicalWeakEquivalence_homeomorph
      (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (mapping (sing A) B).right)))
  exact h.comp (singMap_realization_weak _ (counitPrecomp_weak A B))

end StableAdams.SectionedFibrationClassification.PointedSingularMapping
