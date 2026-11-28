module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.BarSubdivision
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.RankComponentHomologyRange
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev C := (selfEqRankMonoidAction (X p) k).actionCat
private abbrev B := (C p k).singNerve
private abbrev base := (C p k).singBase PUnit.unit (op ⦋0⦌)
private abbrev mark := vertex (base p k)
private abbrev T := originalPicardCoreDegreeFiber p (2*(k : ℤ))

def selfEqRankBarSubdivisionVertex : (selfEqRankBarSubdivision p k) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULiftHom.objUp ((B p k).elementsMk (op ⦋0⦌) (base p k)))

abbrev selfEqRankBarSubdivisionMark := vertex (selfEqRankBarSubdivisionVertex p k)
private abbrev coreReal := (rz (originalMaySubdivisionCoreStage p k)).comp (rz (selfEqRankBarSubdivisionInclude p k))
abbrev selfEqRankBarCoreMark := coreReal p k (selfEqRankBarSubdivisionMark p k)

theorem selfEqRankBarCoreReal_eq :
    rz (selfEqRankBarSubdivisionCoreStage p k) = coreReal p k :=
  ContinuousMap.ext fun x => (rz_comp_apply (selfEqRankBarSubdivisionInclude p k) (originalMaySubdivisionCoreStage p k) x).symm

private theorem first_mark :
    rz (firstVertexMap (B p k)) (selfEqRankBarSubdivisionMark p k) = mark p k := by
  refine (vertex_naturality _ _).symm.trans (congrArg vertex ?_)
  apply (TopCat.toSSetObjEquiv ((C p k).internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  exact ContinuousMap.ext fun w => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit.{2}) _ _)

private def firstGroups (i : ℕ) :
    HomotopyGroup (Fin (i+1)) |selfEqRankBarSubdivision p k| (selfEqRankBarSubdivisionMark p k) ≃*
      HomotopyGroup (Fin (i+1)) |B p k| (mark p k) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom _ (first_mark p k))
    (bijective_basedHomotopyGroupMap _ _ ((firstVertexMap_weak (B p k)).2 i _))

def selfEqRankBarCoreHomotopyMap (i : ℕ) :
    HomotopyGroup (Fin (i+1)) |B p k| (mark p k) →*
      HomotopyGroup (Fin (i+1)) |T p k| (selfEqRankBarCoreMark p k) :=
  (basedHomotopyGroupHom (coreReal p k) rfl).comp (firstGroups p k i).symm.toMonoidHom

theorem selfEqRankBarCoreHomotopyMap_first (i : ℕ)
    (c : HomotopyGroup (Fin (i+1)) |selfEqRankBarSubdivision p k| (selfEqRankBarSubdivisionMark p k)) :
    selfEqRankBarCoreHomotopyMap p k i (basedHomotopyGroupMap _ (first_mark p k) c) =
      basedHomotopyGroupMap (coreReal p k) rfl c := by
  change basedHomotopyGroupMap _ _ ((firstGroups p k i).symm ((firstGroups p k i) c)) = _
  rw [MulEquiv.symm_apply_apply]

private theorem unwrap {A D : Type 1} [TopologicalSpace A] [TopologicalSpace D]
    (f : C(A,D)) (x : A) (i : ℕ) (c : HomotopyGroup (Fin (i+1)) A x) :
    basedHomotopyGroupMap f rfl c = homotopyGroupMap (Fin (i+1)) f x c := by
  induction c using Quotient.inductionOn with | h u => rfl

private abbrev incl := rz (selfEqRankBarSubdivisionInclude p k)
theorem selfEqRankBarCoreHomotopyMap_bijective_iff (i : ℕ) :
    Function.Bijective (selfEqRankBarCoreHomotopyMap p k i) ↔
      Function.Bijective (originalMaySubdivisionStageHomotopyMap p k i
        (incl p k (selfEqRankBarSubdivisionMark p k))) := by
  let E := firstGroups p k i
  let f := selfEqRankBarCoreHomotopyMap p k i
  let g := homotopyGroupMap (Fin (i+1)) (incl p k) (selfEqRankBarSubdivisionMark p k)
  let h := originalMaySubdivisionStageHomotopyMap p k i (incl p k (selfEqRankBarSubdivisionMark p k))
  have eq : (f ∘ E) = h ∘ g := by
    funext c
    refine (selfEqRankBarCoreHomotopyMap_first p k i c).trans ((unwrap _ _ i c).trans ?_)
    exact congrFun (homotopyGroupMap_comp (Fin (i+1)) (rz (originalMaySubdivisionCoreStage p k))
      (incl p k) (selfEqRankBarSubdivisionMark p k)) c
  have hg : Function.Bijective g := (selfEqRankBarSubdivisionInclude_weak p k).2 i _
  exact (Function.Bijective.of_comp_iff f E.bijective).symm.trans
    ((congrArg Function.Bijective eq).to_iff.trans (Function.Bijective.of_comp_iff h hg))

end StableAdams.EvenPicardSpectrum.MayRectification
