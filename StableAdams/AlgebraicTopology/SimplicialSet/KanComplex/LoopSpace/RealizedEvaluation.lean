module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.CircleIso
import all StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluationNaturality

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.MappingSpaceParameterFamily StableAdams.SectionedFibrationClassification.CoherentMapRes
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

open private fmUncurry_of from StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop

universe u

variable {X : SSet.{u}} (x : X _⦋0⦌)

private abbrev P := ofSSet X x
private abbrev targetReal := SSet.toTop.mapIso (ofSSetIso X x)
private abbrev sourceReal := SSet.toTop.mapIso (fmapLoopCircleIso x)

private theorem targetReal_mark :
    (targetReal x).hom (realBase (P x)) = vertex x := by
  change (SSet.toTop.map (ofSSetIso X x).hom) (realBase (P x)) = _
  rw [← ComponentMonoidGroupCompletion.vertex_pt0, ← vertex_naturality]
  change vertex ((P x).obj (op ⦋0⦌)).point = vertex x
  rw [ofSSet_point_zero]

private theorem sourceReal_mark :
    (sourceReal x).hom (vertex (fmapLoopMark x)) = realBase (PtSSet.loop (P x)) := by
  change SSet.toTop.map (fmapLoopCircleIso x).hom (vertex (fmapLoopMark x)) = _
  rw [← vertex_naturality, fmapLoopCircleIso_mark]
  exact ComponentMonoidGroupCompletion.vertex_pt0 _

/-- The realized full mapping fibre evaluates into the actual compact-open
based loop space, with the original interval orientation. -/
def fmapLoopRealEvaluation :
    C(SSet.toTop.obj (FMap x x), Path (vertex x) (vertex x)) :=
  (pathPost (targetReal x).hom.hom (targetReal_mark x)).comp
    ((TwoSidedNerveBarComparison.kanLoopEval (P x)).comp (sourceReal x).hom.hom)

theorem fmapLoopRealEvaluation_mark :
    fmapLoopRealEvaluation x (vertex (fmapLoopMark x)) = Path.refl (vertex x) := by
  have e : TwoSidedNerveBarComparison.kanLoopEval (P x) (realBase (PtSSet.loop (P x))) = Path.refl (realBase (P x)) :=
    (TwoSidedNerveBarComparison.kanLoopEvalHom (P x)).map_pt
  change pathPost (targetReal x).hom.hom (targetReal_mark x)
    (TwoSidedNerveBarComparison.kanLoopEval (P x) ((sourceReal x).hom (vertex (fmapLoopMark x)))) = _
  rw [sourceReal_mark, e, pathPost_refl]

/-- The evaluation is exactly the realization of the original full
mapping-space cylinder at the standard interval point. -/
theorem fmapLoopRealEvaluation_apply (z : SSet.toTop.obj (FMap x x)) (t : unitInterval) :
    fmapLoopRealEvaluation x z t =
      (SSet.toTop.map (fmUncurry (𝟙 (FMap x x))))
        ((productHomeoOfCompact (FMap x x) Δ[1]).symm (z, intervalHomeo t)) := by
  change pathPost (targetReal x).hom.hom (targetReal_mark x)
    (TwoSidedNerveBarComparison.kanLoopEval (P x) ((sourceReal x).hom z)) t = _
  rw [pathPost_apply, TwoSidedNerveBarComparison.kanLoopEval_apply]
  have h := ReducedSuspensionCWStructure.coordEquiv_symm_naturality (fmapLoopCircleIso x).hom
    (𝟙 (Δ[1] : SSet.{u})) (z, intervalHomeo t)
  have hi : SSet.toTop.map (𝟙 (Δ[1] : SSet.{u})) (intervalHomeo t) = intervalHomeo t :=
    ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id SSet.toTop _) _
  change (coordEquiv _ Δ[1]).symm ((sourceReal x).hom z,
      SSet.toTop.map (𝟙 (Δ[1] : SSet.{u})) (intervalHomeo t)) = _ at h
  rw [hi, ← productHomeoOfCompact_symm_apply, ← productHomeoOfCompact_symm_apply] at h
  rw [h]
  change (SSet.toTop.map (ofSSetIso X x).hom)
    (SSet.toTop.map (TwoSidedNerveBarComparison.evalSimplicial (P x))
      (SSet.toTop.map ((fmapLoopCircleIso x).hom ⊗ₘ 𝟙 Δ[1]) _)) = _
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun f : FMap x x ⊗ Δ[1] ⟶ X => SSet.toTop.map f _)
    (fmapLoopCircleIso_eval x)

theorem fmapLoopRealEvaluation_weak [KanComplex X] :
    IsWeakHomotopyEquivalence (fmapLoopRealEvaluation x) := by
  let : KanComplex (PtSSet.toSSet.obj (P x)) :=
    Models.kanComplex_of_iso (ofSSetIso X x).symm
  have hT : IsWeakHomotopyEquivalence (targetReal x).hom.hom :=
    IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (targetReal x))
  have hS : IsWeakHomotopyEquivalence (sourceReal x).hom.hom :=
    IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (sourceReal x))
  exact (isWeakHomotopyEquivalence_pathPost _ (targetReal_mark x)
    (fun n => hT.2 n (realBase (P x)))).comp
    ((TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval (P x)).comp hS)

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
