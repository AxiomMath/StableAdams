module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedMappingSpace.Evaluation
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.BasedMapsComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalClosed Topology Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PointedSingularMapping StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
private abbrev U := PointedSSet.fromSimplicialPointed.{0}
private abbrev M (K A : PtSSet.{0}) := PtSSet.toSSet.obj (PtSSet.mapObj K A)

private def chart (K A : PtSSet.{0}) : M K A ≅ ((ihom (U.obj K)).obj (U.obj A)).right :=
  Models.Tau.mapObjIso K A

def nativeMayMapObjEvaluation (K A : PtSSet.{0}) :
    C(|M K A|, (ihom (realObj (U.obj K))).obj (realObj (U.obj A))) :=
  (nativePointedMappingEvaluation (U.obj K) (U.obj A)).comp
    (SSet.toTop.map (chart K A).hom).hom

theorem nativeMayMapObjEvaluation_weak (K A : PtSSet.{0}) [SSet.KanComplex (PtSSet.toSSet.obj A)] :
    IsWeakHomotopyEquivalence (nativeMayMapObjEvaluation K A) := by
  let : SSet.KanComplex (U.obj A).right := inferInstanceAs (SSet.KanComplex (PtSSet.toSSet.obj A))
  apply (RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).mpr
  exact (nativePointedMappingEvaluation_weak _ _).comp
    (Serre.isCubicalWeakEquivalence_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (chart K A))))

private abbrev post {A B : PtSSet.{0}} (K : PtSSet.{0}) (g : A ⟶ B) :=
  (SSet.toTop.map (PtSSet.toSSet.map (PtSSet.mapObjMap (A := K) g))).hom
private abbrev realPost {A B : PtSSet.{0}} (K : PtSSet.{0}) (g : A ⟶ B) :=
  PtCGWH.Hom.toFun ((ihom (realObj (U.obj K))).map (nativePointedRealMap (U.map g)))

theorem nativeMayMapObjEvaluation_post {A B : PtSSet.{0}} (K : PtSSet.{0}) (g : A ⟶ B) :
    (nativeMayMapObjEvaluation K B).comp (post K g) = (realPost K g).comp (nativeMayMapObjEvaluation K A) := by
  ext x
  have sq : PtSSet.toSSet.map (PtSSet.mapObjMap (A := K) g) ≫ (chart K B).hom =
      (chart K A).hom ≫ ((ihom (U.obj K)).map (U.map g)).right := rfl
  have hmap := congrArg SSet.toTop.map sq
  change SSet.toTop.map (_ ≫ _) = SSet.toTop.map (_ ≫ _) at hmap
  rw [Functor.map_comp, Functor.map_comp] at hmap
  have he := ConcreteCategory.congr_hom hmap x
  exact (congrArg (nativePointedMappingEvaluation (U.obj K) (U.obj B)) he).trans
    (nativePointedMappingEvaluation_post (U.obj K) (U.map g) (SSet.toTop.map (chart K A).hom x))

theorem nativeMayMapObjEvaluation_post_iff {A B : PtSSet.{0}} [SSet.KanComplex (PtSSet.toSSet.obj A)]
    [SSet.KanComplex (PtSSet.toSSet.obj B)] (K : PtSSet.{0}) (g : A ⟶ B) (j : ℕ) (x : |M K A|) :
    Function.Bijective (homotopyGroupMap (Fin (j+1)) (post K g) x) ↔
      Function.Bijective (homotopyGroupMap (Fin (j+1)) (realPost K g) (nativeMayMapObjEvaluation K A x)) := by
  have h := congrArg (fun f => Function.Bijective (homotopyGroupMap (Fin (j+1)) f x))
    (nativeMayMapObjEvaluation_post K g)
  simp only [homotopyGroupMap_comp] at h
  exact (((nativeMayMapObjEvaluation_weak K B).2 j _).of_comp_iff' _).symm.trans
    (h.to_iff.trans (Function.Bijective.of_comp_iff _ ((nativeMayMapObjEvaluation_weak K A).2 j x)))

end StableAdams.EvenPicardSpectrum.MayRectification
