module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev k := m + 1
private abbrev A := (selfEqRankMonoidAction (X p) (k m)).actionCat
private abbrev label (g : SM (X p) (k m)) :=
  SSet.yonedaEquiv (selfEqRankMonoidLabelEdge (X p) (k m) g)
private abbrev native (g : SM (X p) (k m)) := selfEqRankBarSimplex (X p) (k m) (label p m g)
private abbrev dst (i : Fin 2) (g : SM (X p) (k m)) :=
  (mayOperatorBar (X p)).map (SimplexCategory.δ i).op (native p m g)

private theorem barVertices_eq (k : ℕ)
    (a b : ((selfEqRankMonoidAction (X p) k).actionCat.singNerve) _⦋0⦌) : a = b := by
  apply (TopCat.toSSetObjEquiv ((selfEqRankMonoidAction (X p) k).actionCat.internalNerve.obj (op ⦋0⦌)) _).injective
  exact ContinuousMap.ext fun _ => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit.{2}) _ _)

theorem originalMayRankBarNativeFaces_eq (g : SM (X p) (k m)) :
    dst p m 1 g = dst p m 0 g := by
  let b := label p m g
  let B := (A p m).singNerve
  have h : B.δ 1 b = B.δ 0 b := barVertices_eq p (k m) _ _
  exact (selfEqRankBarSimplex_map (X p) (k m) (SimplexCategory.δ 1) b).trans
    ((congrArg (selfEqRankBarSimplex (X p) (k m)) h).trans
      (selfEqRankBarSimplex_map (X p) (k m) (SimplexCategory.δ 0) b).symm)

private def dstChartIso (s : (mayOperatorBar (X p)) _⦋0⦌)
    (j : Fin (mayOperatorBarTuple (X p) s).k) :=
  sgl (mayOperatorBarTuple (X p) s).X j ≪≫
    powerSlotSpectrumCotensorIso (X p) 0 ((mayOperatorBarGrade (X p) s).1 j.succ)

private def dstChart (s : (mayOperatorBar (X p)) _⦋0⦌)
    (j : Fin (mayOperatorBarTuple (X p) s).k) : Arrow CofSp :=
  Arrow.mk (dstChartIso p s j).hom

private theorem dstChart_congr {s t : (mayOperatorBar (X p)) _⦋0⦌} (h : s = t)
    (a : Fin (mayOperatorBarTuple (X p) s).k) (b : Fin (mayOperatorBarTuple (X p) t).k)
    (hval : a.val = b.val) : dstChart p s a = dstChart p t b := by
  subst t
  exact congrArg (dstChart p s) (Fin.ext hval)

/-- The target comparison of a native Grothendieck face of a geometric label,
as an arrow so that both endpoints remain explicit. -/
def originalMayRankBarNativeFaceChart (i : Fin 2) (g : SM (X p) (k m)) : Arrow CofSp :=
  dstChart p (dst p m i g) (0 : Fin 1)

theorem originalMayRankBarNativeFaceChart_eq (g : SM (X p) (k m)) :
    originalMayRankBarNativeFaceChart p m 1 g = originalMayRankBarNativeFaceChart p m 0 g :=
  dstChart_congr p (originalMayRankBarNativeFaces_eq p m g) _ _ rfl

theorem originalMayRankBarNativeFaceChart_isIso (i : Fin 2) (g : SM (X p) (k m)) :
    IsIso (originalMayRankBarNativeFaceChart p m i g).hom :=
  (dstChartIso p (dst p m i g) (0 : Fin 1)).isIso_hom

end StableAdams.EvenPicardSpectrum.MayRectification
