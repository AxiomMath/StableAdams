module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp centralModelStructure levelW_le_WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SmashingLocalization
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra (SymmetricSpectrum)
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv (cfι)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X)

private abbrev RankVertex (m : ℕ) :=
  ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) 0

private abbrev degree {m : ℕ} (c : RankVertex X m) := (c.obj 0).objDown.1.unop.len

set_option maxHeartbeats 1000000 in
/-- The literal ordinary spectrum arrow at a vertex of the subdivided May
bar, evaluated at a prescribed vertex of its cotensor parameter. -/
def nativeMayRawRankVertexEvaluation {m : ℕ} (c : RankVertex X m)
    (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋0⦌) c).obj 0 ⟶
      nativeMayRawRankActionObject X m :=
  (nativeMayRawRankOrdinary_cotensorIso X h c 0).hom ≫
    asCofSpectrumMap (cotensorAtVertex v (maySingularPower (smallPointed X) (m + 1)))

theorem nativeMayRawRankVertexEvaluation_WCW (p : ℕ) {m : ℕ}
    (c : RankVertex X m) (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    WCW (WJp p) (nativeMayRawRankVertexEvaluation X h c v) := by
  unfold nativeMayRawRankVertexEvaluation
  exact (WCW (WJp p)).comp_mem _ _
    (WCW_iso _ _ (Iso.isIso_hom (nativeMayRawRankOrdinary_cotensorIso X h c 0)))
    (asCofSpectrumMap_WCW p _ (nativeCotensorAtVertex_weak (smallPointed X) (m + 1) v))

/-- The strict naturality square of the central units at the cotensor
evaluation arrow. -/
def nativeMayRawRankVertexEvaluationSquare (p : ℕ) {m : ℕ}
    (c : RankVertex X m) (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    (hcNerve.{0, 1} (NativeCentralUnitSquares p)) _⦋1⦌ :=
  (nativeCentralOrdinarySquareNerve p).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (nativeMayRawRankVertexEvaluation X h c v))

theorem nativeMayRawRankVertexEvaluationSquare_raw (p : ℕ) {m : ℕ}
    (c : RankVertex X m) (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    (nativeCentralRawNerve p).app (op ⦋1⦌) (nativeMayRawRankVertexEvaluationSquare X h p c v) =
      (MappingComplexComponents.nerveToCoherent NativeCofSpectrum).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (nativeMayRawRankVertexEvaluation X h c v)) := by
  let s : (nerve NativeCofSpectrum) _⦋1⦌ := ComposableArrows.mk₁ (nativeMayRawRankVertexEvaluation X h c v)
  change (nativeCentralOrdinarySquareNerve p ≫ nativeCentralRawNerve p).app (op ⦋1⦌) s = _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (nativeCentralOrdinarySquareNerve_raw p) (op ⦋1⦌)) s

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

local instance ordinaryCotensorTrackQuasicategory (p : ℕ) : (centralLL p).Quasicategory :=
  LocalizationSourceMap.llQuasicategory (WJp p)

private abbrev postPsi' (p : ℕ) : hcNerve.{0, 1} (NativeCentralUnitSquares p) ⟶ centralLL p :=
  DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi' p

/-- The adjusted localization comparison reads a central naturality square as the
localization of its reflected ordinary arrow. -/
theorem nativeCentralOrdinarySquare_reflectedEdge (p : ℕ) {A B : NativeCofSpectrum} (f : A ⟶ B) :
    (nativeCentralOrdinarySquareNerve p ≫ postPsi' p).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ((nerve.edgeMk ((LcFun p).map f.hom)).map (LocalizedFunctorJHomotopy.ell (WJp p))).edge := by
  let := centralModelStructure p
  unfold postPsi'
  rw [nativeCentralOrdinarySquareNerve_psi']
  apply congrArg ((LocalizedFunctorJHomotopy.ell (WJp p)).app (op ⦋1⦌))
  change (nerveMap (cfι SymmetricSpectrum)).app (op ⦋1⦌)
    ((nerveMap (nativeCentralBifFunctor p)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
  rfl

set_option maxHeartbeats 900000 in
private theorem ordinarySquare_psi'_equiv (p : ℕ) {A B : NativeCofSpectrum}
    (f : A ⟶ B) (hf : WCW (WJp p) f) :
    IsEquivEdge (SSet.Edge.mk' ((nativeCentralOrdinarySquareNerve p ≫ postPsi' p).app
      (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  let g := (LcFun p).map f.hom
  have hg : WJp p g := levelW_le_WJp p _ (LcFun_map_levelW p f.hom hf)
  let e := SSet.Edge.mk' ((nativeCentralOrdinarySquareNerve p ≫ postPsi' p).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  exact (isEquivEdge_congr e ((nerve.edgeMk g).map (LocalizationSourceMap.ell (WJp p)))
    (nativeCentralOrdinarySquare_reflectedEdge p f)).2 (LocalizationSourceMap.ell_isEquivEdge g hg)

/-- The adjusted comparison sends the exact naturality square for cotensor
evaluation to an equivalence edge of the actual central localization. -/
theorem nativeMayRawRankVertexEvaluationSquare_psi'_equiv (p : ℕ) {m : ℕ}
    (c : RankVertex X m) (v : ⦋0⦌ ⟶ ⦋degree X c⦌) :
    IsEquivEdge (SSet.Edge.mk' ((postPsi' p).app (op ⦋1⦌) (nativeMayRawRankVertexEvaluationSquare X h p c v))) :=
  ordinarySquare_psi'_equiv p (nativeMayRawRankVertexEvaluation X h c v)
    (nativeMayRawRankVertexEvaluation_WCW X h p c v)

end StableAdams.EvenPicardSpectrum.MayRectification
