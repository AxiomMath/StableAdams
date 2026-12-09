module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.StableEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.CurryEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X)

set_option maxHeartbeats 1600000 in
/-- Every arrow of the actual positive ordinary rank diagram is a central
weak equivalence. -/
theorem nativeMayRawRankOrdinary_arrow_WCW (p : ℕ) {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    {i j : Fin (n + 1)} (f : i ⟶ j) :
    WCW (WJp p) (((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).map f) := by
  let θ := (c.map f).down.hom.unop
  let g := selfEqRankFamily X (m + 1) (c.obj i).objDown.2 (θ.toOrderHom 0)
  let W : Arrow NativeCofSpectrum → Prop := fun a => WCW (WJp p) a.hom
  change W (Arrow.mk (((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).map f))
  rw [nativeMayRawRankOrdinary_arrow X h c f]
  exact (WCW (WJp p)).comp_mem _ _ (maySingularPowerOperatorOfSimplex_WCW X p θ [m + 1] g)
    (WCW_iso _ _ (Iso.isIso_inv _))

private def ellCoreOfWeakArrows {C : Type 1} [Category.{0} C]
    (W : MorphismProperty C) [W.IsMultiplicative] {K : SSet.{1}} (f : K ⟶ nerve C)
    (weak : ∀ c : K _⦋1⦌, W ((f.app (op ⦋1⦌) c).hom)) :
    K ⟶ (Core.core (LocalizedFunctorJHomotopy.LL.{0, 1} W) : SSet.{1}) := by
  refine DerPB.toCore (f ≫ LocalizedFunctorJHomotopy.ell W) (fun c => ?_)
  let d := f.app (op ⦋1⦌) c
  change IsEquivEdge (SSet.Edge.mk' ((LocalizedFunctorJHomotopy.ell W).app (op ⦋1⦌) d))
  rw [← ComposableArrows.mk₁_hom d]
  let e := SSet.Edge.mk' ((LocalizedFunctorJHomotopy.ell W).app (op ⦋1⦌) (ComposableArrows.mk₁ d.hom))
  exact (isEquivEdge_congr ((nerve.edgeMk d.hom).map (LocalizationSourceMap.ell W)) e rfl).1
    (LocalizationSourceMap.ell_isEquivEdge d.hom (weak c))

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)

local instance ordinaryRankCentralQuasicategory (p : ℕ) : (centralLL p).Quasicategory :=
  LocalizationSourceMap.llQuasicategory (WJp p)

private abbrev cofLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WCW (WJp p))

set_option maxHeartbeats 900000 in
/-- The literal localized ordinary endpoint in the core at positive rank. -/
def nativeMayRawRankOrdinaryCore (p m : ℕ) :
    nerve (simplexCategoryOf (selfEqRankSing X (m + 1))) ⟶
      (Core.core (centralLL p) : SSet.{1}) :=
  ellCoreOfWeakArrows (WCW (WJp p)) (nativeMayRawRankOrdinary X h (m + 1))
    (fun c => nativeMayRawRankOrdinary_arrow_WCW X h p c (homOfLE (by decide))) ≫
    Core.coreMap (nativeCentralCofLocIncl p)

@[reassoc (attr := simp)]
theorem nativeMayRawRankOrdinaryCore_ι (p m : ℕ) :
    nativeMayRawRankOrdinaryCore X h p m ≫ (Core.core (centralLL p)).ι =
      nativeMayRawRankOrdinary X h (m + 1) ≫ nativeCentralUnreflectedLocalization p := by
  unfold nativeMayRawRankOrdinaryCore
  rw [Category.assoc, Core.coreMap_ι, ← Category.assoc]
  exact (Category.assoc _ _ _)

end StableAdams.EvenPicardSpectrum.MayRectification
