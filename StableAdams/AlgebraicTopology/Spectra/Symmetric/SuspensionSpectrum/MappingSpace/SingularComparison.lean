module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.PointedMappingIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.BasedMapsComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.InternalHomComparison
import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite MonoidalClosed Simplicial SimplicialCategory Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
private abbrev S (A : PtCGWH.{0}) := PtTop.sing ⟨TopCat.of A, A.pt⟩
private abbrev F (A : PtCGWH.{0}) := (Lfree 0).obj (S A)

/-- The mapping object chart in the undercategory model of pointed singular complexes. -/
def nativeSingularMappingIso (A B : PtCGWH.{0}) :
    sHom (F A) (F B) ≅ ((ihom (sing A)).obj (sing B)).right :=
  nativeFreeZeroMappingIso (S A) (S B) ≪≫ Models.Tau.mapObjIso (S A) (S B)

/-- The singular family of topological based maps as actual free-zero spectrum maps. -/
def nativeSingularMappingComparison (A B : PtCGWH.{0}) :
    TopCat.toSSet.obj (TopCat.of ((ihom A).obj B)) ⟶ sHom (F A) (F B) :=
  (singIso _).inv ≫ (PointedSingularFamily.family A B).right ≫ (nativeSingularMappingIso A B).inv

theorem nativeSingularMappingComparison_weak (A B : PtCGWH.{0})
    [T2Space A] [CWComplex (Set.univ : Set A)] :
    Serre.IsCubicalWeakEquivalence (SSet.toTop.map (nativeSingularMappingComparison A B)).hom := by
  unfold nativeSingularMappingComparison
  simp only [Functor.map_comp]
  exact ((Serre.isCubicalWeakEquivalence_homeomorph (TopCat.homeoOfIso
    (SSet.toTop.mapIso (nativeSingularMappingIso A B).symm))).comp
      (PointedSingularMapping.family_realization_weak A B)).comp
    (Serre.isCubicalWeakEquivalence_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (singIso _).symm)))

theorem nativeSingularMappingComparison_read (A B : PtCGWH.{0}) (U V : SimplexCategoryᵒᵖ)
    (g : (TopCat.toSSet.obj (TopCat.of ((ihom A).obj B))).obj U) (θ : U ⟶ V)
    (x : (sing A).right.obj V) (t : stdSimplex ℝ (Fin (V.unop.len+1))) :
    (TopCat.of B).toSSetObjEquivSet V
      ((((nativeSingularMappingComparison A B ≫ (nativeSingularMappingIso A B).hom).app U g).1.app V θ) x) t =
      PtCGWH.ev (((TopCat.of ((ihom A).obj B)).toSSetObjEquivSet U g) (stdSimplex.map θ.unop.toOrderHom t))
        (((TopCat.of A).toSSetObjEquivSet V x) t) := by
  simp only [nativeSingularMappingComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let g' : (sing ((ihom A).obj B)).right.obj U := g
  change (TopCat.of B).toSSetObjEquivSet V
    ((((PointedSingularFamily.family A B).right.app U g').1.app V θ) x) t = _
  erw [PointedSingularFamily.family, StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.curry_right_app_coe_app_apply]
  exact (PointedSingularFamily.adjoint_apply A B V x _ t).trans
    (congrArg (fun y => PtCGWH.ev y _) (TopCat.toSSetObjEquivSet_naturality_apply θ.unop g t))

end StableAdams.EvenPicardSpectrum.MayRectification
