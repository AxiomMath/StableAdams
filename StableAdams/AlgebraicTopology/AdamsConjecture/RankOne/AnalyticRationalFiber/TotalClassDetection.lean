module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.SectionRationallyGood
import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitNormalizedHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Unit

@[expose] public section

/-!
# Detect the rational fibre degree by the marked total-space class

The rational completion unit of the total space preserves any nonzero
rational class in the insertion. The resulting class in the rational
path fibre detects the whole scalar when top homology is a line.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u

namespace StableAdams.RankOneFiberDegree

private theorem rationalRealizedMap_ne_zero {F E : SSet.{u}} (j : F ⟶ E) (k : ℕ)
    (hE : IsRatGood E) (hj : nH Qu.{u} k j ≠ 0) :
    nH Qu.{u} k (TopCat.toSSet.map (rationalSourceRealization.map j)) ≠ 0 := by
  let f := TopCat.toSSet.map (SSet.toTop.map j)
  have hE' : IsRatHomologyEquiv
      (ratCompletionUnit E ≫ sSetTopAdj.unit.app (ratCompletionFunctor.obj E)) :=
    isRatHomologyEquiv_comp hE (isRatHomologyEquiv_of_isWeakEquivalence _
      (KanQuillen.isWeakEquivalence_unit _))
  have : IsIso (nH Qu.{u} k (TopCat.toSSet.map (rationalSourceUnit E))) :=
    isIso_nH_of_isIso_homologyMap _ _ _ (isRatHomologyEquiv_singRealizationMap _ hE')
  have : IsIso (nH Qu.{u} k (sSetTopAdj.unit.app E)) :=
    (weakNormalizedHomologyIso Qu.{u} k _ (KanQuillen.isWeakEquivalence_unit E)).isIso_hom
  intro h
  have h₁ := congrArg (fun g => nH Qu.{u} k (TopCat.toSSet.map g)) (rationalSourceUnit_natural j)
  simp only [Functor.map_comp, nH_comp, h, Limits.comp_zero] at h₁
  have hf : nH Qu.{u} k f = 0 := by
    apply (cancel_mono (nH Qu.{u} k (TopCat.toSSet.map (rationalSourceUnit E)))).mp
    simpa only [Limits.zero_comp] using h₁
  have h₂ := congrArg (nH Qu.{u} k) (sSetTopAdj.unit.naturality j)
  simp only [nH_comp, Functor.comp_map, Functor.id_map] at h₂
  change _ = _ ≫ nH Qu.{u} k f at h₂
  rw [hf, Limits.comp_zero] at h₂
  apply hj
  apply (cancel_mono (nH Qu.{u} k (sSetTopAdj.unit.app E))).mp
  simpa only [Limits.zero_comp] using h₂

open private analyticUnaryProj analyticUnaryVertex from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion

/-- Nonvanishing of the exact raw total-space insertion implies
nonvanishing of the rational path-fibre insertion. -/
theorem positiveAnalyticUnaryRationalFibreIncl_ne_zero_of_total (m : ℕ)
    (h : nH Qu.{1} (2 * (m + 1)) (positiveAnalyticUnaryInclRigSU m) ≠ 0) :
    nH Qu.{1} (2 * (m + 1))
      (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibreIncl m))) ≠ 0 := by
  let j := positiveAnalyticUnaryInclRigSU m
  let i := positiveAnalyticUnaryRationalFibreIncl m
  let p := (rationalSourceRealization.map (analyticUnaryProj m)).hom
  let proj := (mappingPathPr p).comp (fiberIncl (endpointMap p) (rationalSourcePoint _ (analyticUnaryVertex m)))
  have hproj : TopCat.ofHom i ≫ TopCat.ofHom proj = rationalSourceRealization.map j := rfl
  intro hi
  apply rationalRealizedMap_ne_zero j (2 * (m + 1))
    (analyticSection_ratGood 1 (positiveAnalyticUnaryGrade m) rankOneSupport) h
  rw [← hproj, Functor.map_comp, nH_comp, hi, Limits.zero_comp]

/-- A nonzero insertion image in the top rational homology line determines
the degree on the whole actual marked rational analytic fibre. -/
theorem positiveAnalyticUnaryRationalFibrePower_scalar_of_total (m q : ℕ) (hq : 0 < q)
    (h : nH Qu.{1} (2 * (m + 1)) (positiveAnalyticUnaryInclRigSU m) ≠ 0)
    (hline : Module.finrank Qu.{1} (NH Qu.{1} (2 * (m + 1))
      (TopCat.toSSet.obj (TopCat.of (fiber
        (endpointMap (rationalSourceRealization.map (analyticUnaryProj m)).hom)
        (rationalSourcePoint _ (analyticUnaryVertex m)))))) = 1) :
    nH Qu.{1} (2 * (m + 1))
        (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibrePower m q hq))) =
      q ^ (m + 1) • 𝟙 _ := by
  let f := nH Qu.{1} (2 * (m + 1))
    (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibreIncl m)))
  have hf : f ≠ 0 := positiveAnalyticUnaryRationalFibreIncl_ne_zero_of_total m h
  have hlin : f.hom ≠ 0 := fun hz => hf (ModuleCat.hom_ext hz)
  let : Epi f := (ModuleCat.epi_iff_surjective f).mpr
    (surjective_of_nonzero_of_finrank_eq_one hline hlin)
  apply (cancel_epi f).mp
  rw [positiveAnalyticUnaryRationalFibreIncl_scalar, Preadditive.comp_nsmul, Category.comp_id]

end StableAdams.RankOneFiberDegree
