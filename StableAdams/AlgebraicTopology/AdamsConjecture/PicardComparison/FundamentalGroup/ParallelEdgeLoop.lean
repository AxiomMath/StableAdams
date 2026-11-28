module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.EdgeLoop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardFundamentalGroup

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem realizedEdge_apply_interval {K : SSet.{1}} {a b : K _⦋0⦌}
    (e : K.Edge a b) (t : unitInterval) :
    realizedEdge e t = rz (SSet.yonedaEquiv.symm e.edge) (intervalHomeo t) := by
  change ePath (simplex e.edge) 0 1 t = _
  rw [ePath_apply, segP_apply]
  have h : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext j
    fin_cases j <;> rfl
  rw [h, stdSimplex.map_id_apply]
  change simplex e.edge (SingularMul.seg t) = _
  rw [← ComponentMonoidGroupCompletion.NablaEdge.symm_interval, simplex_apply]
  rfl

private theorem intervalHomeo_eq (t : unitInterval) :
    StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo.{1} t = StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo.{1} t := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  apply Convexity.StdSimplex.homeomorphI.injective
  refine Eq.trans (b := t) ?_ ?_
  · change TopCat.I.homeomorph (SSet.stdSimplex.toTopObjIsoI.hom
      (SSet.stdSimplex.toTopObjIsoI.inv (TopCat.I.homeomorph.symm t))) = _
    rw [CategoryTheory.Iso.inv_hom_id_apply, Homeomorph.apply_symm_apply]
  · symm
    change Convexity.StdSimplex.homeomorphI (Homeomorph.ulift
      ((SSet.toTopSimplex.{1}.app ⦋1⦌).hom ((SSet.toTopSimplex.{1}.app ⦋1⦌).inv
        ((SimplexCategory.toTopSet ⦋1⦌).symm (stdSimplexHomeomorphUnitInterval.symm t))))) = t
    rw [CategoryTheory.Iso.inv_hom_id_apply]
    change Convexity.StdSimplex.homeomorphI ((Convexity.StdSimplex.toStdSimplexSet _).symm
      (stdSimplexHomeomorphUnitInterval.symm t)) = t
    rw [Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm, Homeomorph.apply_symm_apply]

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev Action := (selfEqRankMonoidAction (X p) k).actionCat
private abbrev B := (Action p k).singNerve
private abbrev base := (Action p k).singBase PUnit.unit (op ⦋0⦌)
private abbrev label (g : SM (X p) k) :=
  SSet.yonedaEquiv (selfEqRankMonoidLabelEdge (X p) k g)

private theorem rankBar_vertex_eq_base (s : (B p k) _⦋0⦌) : s = base p k := by
  apply (TopCat.toSSetObjEquivSet ((Action p k).internalNerve.obj (op ⦋0⦌)) _).injective
  exact ContinuousMap.ext fun _ => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit.{2}) _ _)

private abbrev labelVertex (g : SM (X p) k) : (selfEqRankBarSubdivision p k) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULiftHom.objUp ((B p k).elementsMk (op ⦋1⦌) (label p k g)))

/-- The initial arm of a label subdivision edge, ending at the canonical
vertex of the rank bar subdivision. -/
def selfEqRankBarSubdivisionLabelInitial (g : SM (X p) k) :
    (selfEqRankBarSubdivision p k).Edge (labelVertex p k g) (selfEqRankBarSubdivisionVertex p k) :=
  SSet.Edge.mk (ComposableArrows.mk₁ (initialVertexArrow (label p k g)))
    (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ (congrArg
      (fun s : (B p k) _⦋0⦌ => ULiftHom.objUp ((B p k).elementsMk (op ⦋0⦌) (s)))
      (rankBar_vertex_eq_base p k _)))

/-- The terminal arm of the same subdivision edge. -/
def selfEqRankBarSubdivisionLabelTerminal (g : SM (X p) k) :
    (selfEqRankBarSubdivision p k).Edge (labelVertex p k g) (selfEqRankBarSubdivisionVertex p k) :=
  SSet.Edge.mk (ComposableArrows.mk₁ (terminalVertexArrow (label p k g)))
    (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ (congrArg
      (fun s : (B p k) _⦋0⦌ => ULiftHom.objUp ((B p k).elementsMk (op ⦋0⦌) (s)))
      (rankBar_vertex_eq_base p k _)))

theorem selfEqRankBarSubdivisionLabelLoop_eq_cut (g : SM (X p) k) :
    selfEqRankBarSubdivisionLabelLoop (X p) k g =
      positiveEdgeCut (selfEqRankBarSubdivisionLabelInitial p k g)
        (selfEqRankBarSubdivisionLabelTerminal p k g) := by
  apply Path.ext
  funext t
  rw [selfEqRankBarSubdivisionLabelLoop_apply]
  unfold positiveEdgeCut
  erw [Path.trans_apply, Path.trans_apply]
  split
  · refine (Path.symm_apply _ _).trans (Eq.trans ?_ (Path.symm_apply _ _).symm)
    exact (nervePath_apply _ _).trans ((congrArg (rz _) (intervalHomeo_eq _)).trans
      (realizedEdge_apply_interval (selfEqRankBarSubdivisionLabelInitial p k g) _).symm)
  · exact (nervePath_apply _ _).trans ((congrArg (rz _) (intervalHomeo_eq _)).trans
      (realizedEdge_apply_interval (selfEqRankBarSubdivisionLabelTerminal p k g) _).symm)

private abbrev stage := selfEqRankBarSubdivisionCoreStage p k
abbrev selfEqRankBarCoreVertex := (stage p k).app (op ⦋0⦌) (selfEqRankBarSubdivisionVertex p k)

theorem selfEqRankBarCoreMark_eq_vertex : selfEqRankBarCoreMark p k = vertex (selfEqRankBarCoreVertex p k) :=
  (congrArg (fun f => f (selfEqRankBarSubdivisionMark p k)) (selfEqRankBarCoreReal_eq p k)).symm.trans
    (vertex_naturality (stage p k) (selfEqRankBarSubdivisionVertex p k)).symm

theorem selfEqRankBarSubdivisionLabelLoop_core_cut (g : SM (X p) k) :
    let F := (rz (originalMaySubdivisionCoreStage p k)).comp (rz (selfEqRankBarSubdivisionInclude p k))
    pathPost F (selfEqRankBarCoreMark_eq_vertex p k) (selfEqRankBarSubdivisionLabelLoop (X p) k g) =
      positiveEdgeCut ((selfEqRankBarSubdivisionLabelInitial p k g).map (stage p k))
        ((selfEqRankBarSubdivisionLabelTerminal p k g).map (stage p k)) := by
  intro F
  rw [selfEqRankBarSubdivisionLabelLoop_eq_cut]
  apply Eq.trans ?_ (positiveEdgeCut_map (stage p k) _ _)
  apply Path.ext
  funext t
  let x := positiveEdgeCut (selfEqRankBarSubdivisionLabelInitial p k g)
    (selfEqRankBarSubdivisionLabelTerminal p k g) t
  change F x = rz (stage p k) x
  exact congrFun (congrArg DFunLike.coe (selfEqRankBarCoreReal_eq p k).symm) x

end StableAdams.EvenPicardSpectrum.MayRectification
