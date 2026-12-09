module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedMappingSpace.Unit
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedMappingSpace.SingularNaturality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalClosed Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private def evaluationSing (K A : PointedSSet.{0}) :=
  (ihom K).map (unit A) ≫ (mappingIso K (realObj A)).inv

def nativePointedMappingEvaluation (K A : PointedSSet.{0}) :
    C(|((ihom K).obj A).right|, (ihom (realObj K)).obj (realObj A)) :=
  (counit _).comp (SSet.toTop.map (evaluationSing K A).right).hom

theorem nativePointedMappingEvaluation_weak (K A : PointedSSet.{0}) [SSet.KanComplex A.right] :
    Serre.IsCubicalWeakEquivalence (nativePointedMappingEvaluation K A) := by
  apply (counit_weak _).comp
  apply (RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).mp
  exact (nativePointedMappingUnit_weak K A).comp
    (SSetW.isWeakEquivalence_of_isIso ((Under.forget _).mapIso (mappingIso K (realObj A))).inv)

theorem nativePointedMappingEvaluation_post (K : PointedSSet.{0}) {A B : PointedSSet.{0}} (g : A ⟶ B)
    (x : |((ihom K).obj A).right|) :
    nativePointedMappingEvaluation K B (SSet.toTop.map ((ihom K).map g).right x) =
      (ihom (realObj K)).map (nativePointedRealMap g) (nativePointedMappingEvaluation K A x) := by
  let h := (ihom (realObj K)).map (nativePointedRealMap g)
  have sq : (ihom K).map g ≫ evaluationSing K B = evaluationSing K A ≫ singMap h := by
    unfold evaluationSing
    rw [← Category.assoc, nativePointedMappingUnit_post, Category.assoc, Category.assoc]
    congr 1
    apply (cancel_mono (mappingIso K (realObj B)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [nativePointedSingularMappingIso_post, Iso.inv_hom_id_assoc]
  have eqn := congrArg (fun k => SSet.toTop.map k x) (congrArg (fun k => k.right) sq)
  simp only [Under.comp_right, Functor.map_comp] at eqn
  change counit _ ((SSet.toTop.map (evaluationSing K B).right) ((SSet.toTop.map ((ihom K).map g).right) x)) = _
  exact (congrArg (counit _) eqn).trans (counit_natural h _)

end StableAdams.EvenPicardSpectrum.MayRectification
