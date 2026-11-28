module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.InternalHomComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import all TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularMapping

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.PointedSingularFamily

noncomputable def realObj (K : PointedSSet.{0}) : PtCGWH.{0} :=
  letI : T2Space |K.right| := Hausdorff.t2Space K.right
  PtCGWH.of |K.right| (fun _ f => (isCompact_range f.continuous).isClosed) (base K)

theorem simplex_point (K : PointedSSet.{0}) (n : ℕ)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex (K.point (op ⦋n⦌)) t = base K := by
  have h := PtSSet.simplex_point (PointedSSet.toSimplicialPointed.obj K) n t
  have h' := congrArg (labelHomeo K) h
  rw [labelHomeo_base] at h'
  change SSet.toTop.map (StableAdams.SectionedFibrationClassification.RealizedSphereConcatenation.spIso K).hom (simplex _ t) = base K at h'
  rw [simplex_naturality] at h'
  exact h'

noncomputable def unit (K : PointedSSet.{0}) : K ⟶ sing (realObj K) :=
  Under.homMk (sSetTopAdj.unit.app K.right ≫ (singIso (realObj K)).inv) (by
    ext n a
    obtain ⟨⟨n⟩⟩ := n
    apply ((TopCat.of (realObj K)).toSSetObjEquivSet _).injective
    ext t
    change simplex (K.hom.app (op ⦋n⦌) a) t = base K
    rw [PointedSSet.hom_app]
    exact simplex_point K n t)

theorem unit_apply (K : PointedSSet.{0}) {k : ℕ} (a : K.right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    ((TopCat.of (realObj K)).toSSetObjEquivSet _ ((unit K).right.app _ a)) t =
      simplex a t := rfl

noncomputable def mapping (K : PointedSSet.{0}) (B : PtCGWH.{0}) :
    sing ((ihom (realObj K)).obj B) ⟶ (ihom K).obj (sing B) :=
  MonoidalClosed.curry
    ((unit K ▷ sing ((ihom (realObj K)).obj B)) ≫ adjoint (realObj K) B)

theorem mapping_apply (K : PointedSSet.{0}) (B : PtCGWH.{0})
    {n k : ℕ} (g : (sing ((ihom (realObj K)).obj B)).right.obj (op ⦋n⦌))
    (f : op ⦋n⦌ ⟶ op ⦋k⦌) (a : K.right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    ((TopCat.of B).toSSetObjEquivSet _
      (((mapping K B).right.app _ g : (PointedSSet.basedMaps K (sing B)).obj _).1.app _ f a)) t =
      PtCGWH.ev (((TopCat.of ((ihom (realObj K)).obj B)).toSSetObjEquivSet _ g)
        (stdSimplex.map f.unop.toOrderHom t)) (simplex a t) := by
  rw [mapping, PointedSSet.curry_right_app_coe_app_apply]
  change ((TopCat.of B).toSSetObjEquivSet _
    ((adjoint (realObj K) B).right.app _ (PointedSSet.smashMk
      ((unit K).right.app _ a)
      ((sing ((ihom (realObj K)).obj B)).right.map f g)))) t = _
  rw [adjoint_apply, unit_apply]
  exact congrArg (fun w => PtCGWH.ev w (simplex a t))
    (TopCat.toSSetObjEquivSet_naturality_apply
      (X := TopCat.of ((ihom (realObj K)).obj B)) f.unop g t)

end StableAdams.SectionedFibrationClassification.PointedSingularMapping
