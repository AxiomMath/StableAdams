module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.SmashComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularFamily

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit StableAdams.SectionedFibrationClassification.PointedSingularSmash

noncomputable def adjoint (A B : PtCGWH.{0}) :
    sing A ⊗ sing ((ihom A).obj B) ⟶ sing B :=
  chi A ((ihom A).obj B) ≫ singMap ((ihom.ev A).app B)

noncomputable def family (A B : PtCGWH.{0}) :
    sing ((ihom A).obj B) ⟶ (ihom (sing A)).obj (sing B) :=
  MonoidalClosed.curry (adjoint A B)

theorem adjoint_apply (A B : PtCGWH.{0}) (n : SimplexCategoryᵒᵖ)
    (a : (sing A).right.obj n) (b : (sing ((ihom A).obj B)).right.obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((TopCat.of B).toSSetObjEquivSet n
      ((adjoint A B).right.app n (PointedSSet.smashMk a b))) t =
      PtCGWH.ev (((TopCat.of ((ihom A).obj B)).toSSetObjEquivSet n b) t)
        (((TopCat.of A).toSSetObjEquivSet n a) t) := (rfl)

end StableAdams.SectionedFibrationClassification.PointedSingularFamily
