module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ParallelEdgeLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ParallelEdgeRoof
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SelfEquivalenceHomotopyGroups
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FamilyEdgeClass
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.LoopOfUnit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate StableAdams.SectionedFibrationClassification.QCat
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem cast_loopClass {Y : Type 1} [TopologicalSpace Y]
    {x y : Y} (h : x = y) (l : Path x x) :
    (h ▸ (unitFinEquiv x (pathComponentsEquiv x (ZerothHomotopy.mk l)))
      : HomotopyGroup (Fin 1) Y y) =
      unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk (l.cast h.symm h.symm))) := by
  subst y
  rw [Path.cast_rfl_rfl]

private theorem cast_equiv_apply {Y : Type 1} [TopologicalSpace Y] {U : Type 1} [Mul U]
    {x y : Y} (h : x = y) (E : HomotopyGroup (Fin 1) Y y ≃* U)
    (a : HomotopyGroup (Fin 1) Y x) :
    (show HomotopyGroup (Fin 1) Y x ≃* U from h.symm ▸ E) a = E (h ▸ a) := by
  subst y
  rfl

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev k := m + 1
private abbrev d : ℤ := 2 * (k m : ℤ)
private abbrev mark := selfEqRankBarCoreVertex p (k m)
private abbrev f := selfEqRankBarSubdivisionInclude p (k m)
private abbrev stage := originalMaySubdivisionCoreStage p (k m)

/-- The exact rank bar target, expressed in the localized automorphism
coordinate at the original stage mark. -/
def originalMayRankBarCorePiOneAut :
    HomotopyGroup (Fin 1) (SSet.toTop.obj (originalPicardCoreDegreeFiber p (d m)))
      (selfEqRankBarCoreMark p (k m)) ≃*
      Aut ((Φ p).obj (SSet.Truncated.HomotopyCategory₂.mk
        ((originalPicardDegreeToFibre p (d m)).app (op ⦋0⦌) (mark p m)))) :=
  let h := selfEqRankBarCoreMark_eq_vertex p (k m)
  (by
    exact h.symm ▸ (originalPicardDegreePiOneAut p (d m) (mark p m)))

private abbrev initial (g : SM (X p) (k m)) := (selfEqRankBarSubdivisionLabelInitial p (k m) g).map (f p m)
private abbrev terminal (g : SM (X p) (k m)) := (selfEqRankBarSubdivisionLabelTerminal p (k m) g).map (f p m)

private abbrev firstArrow (g : SM (X p) (k m)) :=
  originalMaySubdivisionFamilyArrow p (k m) (initial p m g).edge
private abbrev secondArrow (g : SM (X p) (k m)) :=
  originalMaySubdivisionParallelFamilyArrow p (k m) (initial p m g) (terminal p m g)

theorem originalMayRankBarFamilyInitial_Q_isIso (g : SM (X p) (k m)) :
    IsIso ((cofLocW p).Q.map ((fib1 (C := CofSp)).map (firstArrow p m g))) :=
  originalPicardDegreeFamilyArrow_isIso p (d m) ((initial p m g).map (stage p m)) (firstArrow p m g)
    (originalMaySubdivisionEdgeFamily_ambient p (k m) (initial p m g))

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked cubical π₁ image of a positive-rank label, expressed
as its native two-edge localized family roof. -/
theorem originalMayCoreLoopOfUnit_familyRoof (g : SM (X p) (k m)) :
    let Y : h2 (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibre p) := SSet.Truncated.HomotopyCategory₂.mk
      ((originalPicardDegreeToFibre p (d m)).app (op ⦋0⦌) (mark p m))
    let A := (originalMaySubdivisionEdgeFamily p (k m) (initial p m g).edge).obj 1
    let Q := (cofLocW p).Q
    letI := originalMayRankBarFamilyInitial_Q_isIso p m g
    ∃ i : (Φ p).obj Y ≅ Q.obj ((fib1 (C := CofSp)).obj A),
      (originalMayRankBarCorePiOneAut p m
        (originalMayCoreLoopOfUnit p m (originalMayPositiveLabelDegree p m g))).asIso.hom =
        i.hom ≫ inv (Q.map ((fib1 (C := CofSp)).map (firstArrow p m g))) ≫
          Q.map ((fib1 (C := CofSp)).map (secondArrow p m g)) ≫ i.inv := by
  let := originalMayRankBarFamilyInitial_Q_isIso p m g
  let h := selfEqRankBarCoreMark_eq_vertex p (k m)
  let C := (rz (stage p m)).comp (rz (f p m))
  let l := pathPost C rfl (selfEqRankBarSubdivisionLabelLoop (X p) (k m) g)
  have marks :
      originalMayRankBarCorePiOneAut p m (originalMayCoreLoopOfUnit p m (originalMayPositiveLabelDegree p m g)) =
        originalPicardDegreePiOneAut p (d m) (mark p m)
          (unitFinEquiv _ (pathComponentsEquiv _ (ZerothHomotopy.mk (l.cast h.symm h.symm)))) := by
    rw [originalMayCoreLoopOfUnit_label]
    have hc := cast_loopClass h l
    unfold originalMayRankBarCorePiOneAut
    exact (cast_equiv_apply h (originalPicardDegreePiOneAut p (d m) (mark p m)) _).trans
      (congrArg (originalPicardDegreePiOneAut p (d m) (mark p m)) hc)
  obtain ⟨i, σ, hpath, hclass⟩ :=
    originalMaySubdivisionParallelFamilyCut p (k m) (initial p m g) (terminal p m g)
  refine ⟨i, ?_⟩
  rw [marks, originalPicardDegreePiOneAut_path]
  have cut := selfEqRankBarSubdivisionLabelLoop_core_cut p (k m) g
  change l.cast h.symm h.symm = _ at cut
  have path :
      l.cast h.symm h.symm =
        positiveEdgeCut ((initial p m g).map (stage p m)) ((terminal p m g).map (stage p m)) := cut
  rw [path]
  erw [hpath, originalPicardDegreeFundamentalAut_edgeLoop]
  exact hclass

end StableAdams.EvenPicardSpectrum.MayRectification
