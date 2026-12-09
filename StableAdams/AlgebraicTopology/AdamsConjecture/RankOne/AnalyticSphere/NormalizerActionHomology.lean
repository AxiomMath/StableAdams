module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizationComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeRealization
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.AnalyticInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.RealizedNormalizerAction
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.StraighteningSectionHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Triviality of the normalizer action on raw analytic sphere homology

May's map is natural for the action of a specified group label. The
realized action then acts trivially by the compactified complex model.
-/

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.BlockPres
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
open StableAdams.SimplicialSpaceRealization StableAdams.SimplicialSpaceRealization.BarLatch StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

noncomputable section
set_option maxHeartbeats 2300000

namespace StableAdams.RankOneFiberDegree

/-- The sphere endomorphism of the original analytic action of a fixed label. -/
def positiveAnalyticSphereAction (m : ℕ) (g : PSN.GP (m + 1)) :
    sphTop (m + 1) ⟶ sphTop (m + 1) :=
  analyticActionBarAct (anXiAct fixedSN (m + 1)) g

private def sphereActionOnQk (m : ℕ) (g : PSN.GP (m + 1)) :
    C(Qk (sphTop (m + 1)), Qk (sphTop (m + 1))) :=
  sphSNRealizedAction m g

private theorem positiveAnalyticSphereAction_kmap (m : ℕ) (g : PSN.GP (m + 1)) :
    kmap (positiveAnalyticSphereAction m g) = sphereActionOnQk m g := by
  ext x
  change snBlock.Xr (m + 1) at x
  obtain ⟨s, t, u, rfl⟩ := common1 (B := snBlock) (i := m + 1) x
  change kmap (positiveAnalyticSphereAction m g) (snBlock.mkR s u t) =
    snBlock.actR (m + 1) (snBlock.mkR s u t) g
  rw [actR_mk]
  change WithGeneratedByTopology.equiv.symm
    (StableAdams.SimplicialSpaceRealization.map (positiveAnalyticSphereAction m g)
      (StableAdams.SimplicialSpaceRealization.mk s u t)) = snBlock.mkR s (actAn u g) t
  rfl

/-- The May comparison intertwines the actual action of each fixed label
with the corresponding action on the compact realization. -/
theorem positiveAnalyticSphereMayComparison_action (m : ℕ) (g : PSN.GP (m + 1)) :
    diagSingMap (positiveAnalyticSphereAction m g) ≫
        positiveAnalyticSphereMayComparison m =
      positiveAnalyticSphereMayComparison m ≫ TopCat.toSSet.map (TopCat.ofHom (sphereActionOnQk m g)) := by
  rw [← positiveAnalyticSphereAction_kmap]
  unfold positiveAnalyticSphereMayComparison
  rw [← Category.assoc, diagonalMayLeg_natural, Category.assoc, kifyInv_sqT]
  exact (Category.assoc _ _ _).symm

/-- Every normalizer label acts trivially on the normalized homology of
the actual raw analytic sphere. -/
theorem positiveAnalyticSphereRawAction_homology_id (R : Type) [CommRing R] (n m : ℕ)
    (g : PSN.GP (m + 1)) :
    nH R n (diagSingMap (positiveAnalyticSphereAction m g)) = 𝟙 _ := by
  let i := positiveAnalyticSphereMayComparison m
  let e := weakNormalizedHomologyIso R n i (positiveAnalyticSphereMayComparison_weak m)
  apply (cancel_mono e.hom).mp
  change nH R n _ ≫ nH R n i = 𝟙 _ ≫ nH R n i
  have ha : nH R n (TopCat.toSSet.map (TopCat.ofHom (sphereActionOnQk m g))) = 𝟙 _ :=
    sphSNRealizedAction_homology_id R n m g
  rw [← nH_comp, positiveAnalyticSphereMayComparison_action, nH_comp, ha,
    Category.comp_id, Category.id_comp]

/-- The same label action is trivial on the homology of the realized
raw diagonal. -/
theorem positiveAnalyticSphereRawAction_realized_homology_id (R : Type) [CommRing R] (n m : ℕ)
    (g : PSN.GP (m + 1)) :
    nH R n (TopCat.toSSet.map (SSet.toTop.map
      (diagSingMap (positiveAnalyticSphereAction m g)))) = 𝟙 _ := by
  let K := diagSing (sphTop (m + 1))
  let f := diagSingMap (positiveAnalyticSphereAction m g)
  let u : K ⟶ TopCat.toSSet.obj (SSet.toTop.obj K) := sSetTopAdj.unit.app K
  let e := weakNormalizedHomologyIso R n u (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)
  apply (cancel_epi e.hom).mp
  change nH R n u ≫ nH R n (TopCat.toSSet.map (SSet.toTop.map f)) = nH R n u ≫ 𝟙 _
  have hn : f ≫ u = u ≫ TopCat.toSSet.map (SSet.toTop.map f) :=
    sSetTopAdj.unit.naturality f
  rw [← nH_comp, ← hn, nH_comp, positiveAnalyticSphereRawAction_homology_id,
    Category.id_comp, Category.comp_id]

end StableAdams.RankOneFiberDegree
