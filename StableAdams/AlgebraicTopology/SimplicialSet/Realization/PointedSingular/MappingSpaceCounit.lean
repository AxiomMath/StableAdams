module

public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularMapping

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.PointedSingularFamily

noncomputable def counitPrecomp (A B : PtCGWH.{0}) :
    (ihom A).obj B ⟶ (ihom (realObj (sing A))).obj B :=
  PtCGWH.homMk (precompStar.{0} (counit A) (counit_base A) B.pt) rfl

theorem counitPrecomp_apply (A B : PtCGWH.{0}) (f : (ihom A).obj B)
    (a : |(sing A).right|) :
    PtCGWH.ev (counitPrecomp A B f) a = PtCGWH.ev f (counit A a) := rfl

theorem family_factorization (A B : PtCGWH.{0}) :
    family A B = singMap (counitPrecomp A B) ≫ mapping (sing A) B := by
  apply Under.UnderMorphism.ext
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro g
  apply PointedSSet.ihom_obj_right_ext
  intro k f a
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨⟨k⟩⟩ := k
  apply ((TopCat.of B).toSSetObjEquivSet _).injective
  ext t
  change ((TopCat.of B).toSSetObjEquivSet _
    (((family A B).right.app _ g : (PointedSSet.basedMaps (sing A) (sing B)).obj _).1.app _ f a)) t =
    ((TopCat.of B).toSSetObjEquivSet _
      (((mapping (sing A) B).right.app _ ((singMap (counitPrecomp A B)).right.app _ g) :
        (PointedSSet.basedMaps (sing A) (sing B)).obj _).1.app _ f a)) t
  rw [family, PointedSSet.curry_right_app_coe_app_apply, adjoint_apply, mapping_apply]
  refine (congrArg (fun x => PtCGWH.ev x _)
    (TopCat.toSSetObjEquivSet_naturality_apply f.unop g t)).trans ?_
  change _ = PtCGWH.ev (counitPrecomp A B
    (((TopCat.of ((ihom A).obj B)).toSSetObjEquivSet _ g) (stdSimplex.map f.unop.toOrderHom t)))
    (simplex a t)
  rw [counitPrecomp_apply, counit_simplex]
  rfl

end StableAdams.SectionedFibrationClassification.PointedSingularMapping
