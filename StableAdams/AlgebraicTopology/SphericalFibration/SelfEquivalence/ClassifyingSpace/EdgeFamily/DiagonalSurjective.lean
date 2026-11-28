module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum
open private edgeChart from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev action := selfEqRankMonoidAction X k
private abbrev C := (action X k).actionCat

private def readEdge : (C X k).internalNerve.obj (op ⦋1⦌) ⟶ TopCat.of (SM X k) :=
  TopCat.ofHom ⟨fun e => (((action X k).levelHomeomorph 1) e).2 0,
    (continuous_apply 0).comp ((continuous_snd.comp continuous_kspace_val).comp
      ((action X k).levelHomeomorph 1).continuous)⟩

private theorem readEdge_chart : readEdge X k ≫ edgeChart X k = 𝟙 _ := by
  ext e
  apply ((action X k).levelHomeomorph 1).injective
  exact (((action X k).levelHomeomorph 1).apply_symm_apply _).trans
    (Prod.ext (Subsingleton.elim _ _) (funext fun i : Fin 1 =>
      congrArg (fun j : Fin 1 => (((action X k).levelHomeomorph 1) e).2 j) (Subsingleton.elim 0 i)))

/-- Every diagonal rank edge is the bar edge of its singular family of labels. -/
theorem selfEqRankMonoidBarEdgeFamily_diagonal_surjective :
    Function.Surjective (fun t : (TopCat.toSSet.obj (TopCat.of (SM X k))) _⦋1⦌ =>
      (selfEqRankMonoidBarEdgeFamily X k).app (op ⦋1⦌)
        (t, SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋1⦌))) := by
  intro s
  let t := (TopCat.toSSet.map (readEdge X k)).app _ s
  refine ⟨t, ?_⟩
  change (((C X k).singBisimplicial.map
    (SSet.stdSimplex.objEquiv.{1} (SSet.stdSimplex.objEquiv.{1}.symm (𝟙 ⦋1⦌))).op).app _
    ((TopCat.toSSet.map (edgeChart X k)).app _ t)) = s
  rw [Equiv.apply_symm_apply, op_id, CategoryTheory.Functor.map_id]
  change (TopCat.toSSet.map (readEdge X k) ≫ TopCat.toSSet.map (edgeChart X k)).app _ s = s
  rw [← CategoryTheory.Functor.map_comp, readEdge_chart, CategoryTheory.Functor.map_id]
  rfl

end StableAdams.EvenPicardSpectrum
