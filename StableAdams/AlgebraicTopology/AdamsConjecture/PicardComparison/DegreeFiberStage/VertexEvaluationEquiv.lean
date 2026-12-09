module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.ComparisonHomotopy

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.MarkedFun
open StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private theorem jHomotopy_edge_equiv_iff {K L : SSet.{u}} [L.Quasicategory]
    {a b : K ⟶ L} (H : JHomotopy a b) (e : K _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (a.app (op ⦋1⦌) e)) ↔
      IsEquivEdge (SSet.Edge.mk' (b.app (op ⦋1⦌) e)) := by
  let W : Set (K _⦋1⦌) := {e}
  obtain ⟨z, hz⟩ := CTest.eqRel_of_jHomotopy H
  have h := replete K W L z.edge ((isEquivEdge_congr z (SSet.Edge.mk' z.edge) rfl).1 hz)
  rw [z.src_eq, z.tgt_eq] at h
  constructor
  · intro ha
    exact h.mp (fun w hw => by
      have hw' : w = e := hw
      subst w
      exact ha) e (by rfl)
  · intro hb
    exact h.mpr (fun w hw => by
      have hw' : w = e := hw
      subst w
      exact hb) e (by rfl)

attribute [local instance] symSimplicial

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

local instance psiCotensorTrackQuasicategory (p : ℕ) : (centralLL p).Quasicategory :=
  LocalizationSourceMap.llQuasicategory (WJp p)

open private RankVertex degree from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.VertexEvaluation

/-- The strict cotensor track is an equivalence under the original
localization map used in the central mixed prism. -/
theorem nativeMayRawRankVertexEvaluationSquare_psi_equiv (X : PtSSet.{1})
    [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
    (h : MayOperatorBarGrothLaws X) (p : ℕ) {m : ℕ} (c : RankVertex X m)
    (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    IsEquivEdge (SSet.Edge.mk' ((DiscreteHc.hcMap (nativeCentralReflected p) ≫
      nativeCentralPsi p).app (op ⦋1⦌) (nativeMayRawRankVertexEvaluationSquare X h p c v))) := by
  obtain ⟨H⟩ := nativeCentralPsi_jHomotopy p
  exact (jHomotopy_edge_equiv_iff (CTest.JHomotopy.pre H (DiscreteHc.hcMap (nativeCentralReflected p)))
    (nativeMayRawRankVertexEvaluationSquare X h p c v)).mpr
      (nativeMayRawRankVertexEvaluationSquare_psi'_equiv X h p c v)

end StableAdams.EvenPicardSpectrum.MayRectification
