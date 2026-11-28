module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FamilyEdgeClass
public import StableAdams.AlgebraicTopology.Picard.PLocal.FiberMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard core stage is the raw rank map followed by central localization

Kitchloo, proof of Theorem 5.12.

On the rank-`k` bar subdivision, the actual stage map into the Picard degree-`2k` fibre, read in
the central localization `LL (WJp p)` through `StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp`, is the unlocalized
ordinary rank chain `nativeMayRawRankOrdinary` followed by the central localization.  This holds
as an equality of simplicial maps in all degrees.
-/

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- In the ambient localized sum diagram, the stage is the localized rank chain. -/
theorem selfEqRankBarSubdivisionCoreStage_ambient :
    selfEqRankBarSubdivisionCoreStage p k ≫ originalPicardDegreeToFibre p (2 * (k : ℤ)) ≫
        (CoCart.fib (presentation p) (CoCart.vtx 1)).ι =
      selfEqRankBarSubdivisionChain (singularLocalTwoSphere p) k ≫
        (mayOperatorBarSpectrumOverBase (singularLocalTwoSphere p) p (originalMayStrictLaws p)).left := by
  rw [originalPicardDegreeToFibre_inclusion]
  unfold selfEqRankBarSubdivisionCoreStage
  rw [Category.assoc, originalMaySubdivisionCoreStage_toCore_assoc, originalMaySubdivisionToCore_ambient]
  rfl

/-- Before the unary comparison, the stage is the raw rank fibre map followed by the
localization unit of the unary fibre. -/
theorem selfEqRankBarSubdivisionCoreStage_fibreIso :
    selfEqRankBarSubdivisionCoreStage p k ≫ originalPicardDegreeToFibre p (2 * (k : ℤ)) ≫
        (fibreIso p).hom =
      nativeMayRawRankFibre (singularLocalTwoSphere p) (originalMayStrictLaws p) k ≫
        (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1) := by
  refine (fiber_isPullback (Y := specY (WJp p)) (CoCart.pt 1)).hom_ext ?_ (toPt_uniq _ _)
  refine (Eq.trans ?_ (selfEqRankBarSubdivisionCoreStage_ambient p k)).trans
    ((nativeMayRawRankFibre_localized (singularLocalTwoSphere p) (originalMayStrictLaws p) k p).symm.trans
      (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (selfEqRankBarSubdivisionCoreStage p k ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (originalPicardDegreeToFibre p (2 * (k : ℤ)) ≫ ·)
      (fibIso_hom_incl (specY (WJp p)) (CoCart.pt 1) (CoCart.vtx 1) (vtx_eq 1)))))

/-- **Row 113 stage interface.**  The actual Picard core stage, read in `LL (WJp p)`, is the raw
rank ordinary map followed by the central localization. -/
theorem selfEqRankBarSubdivisionCoreStage_toLL :
    selfEqRankBarSubdivisionCoreStage p k ≫ originalPicardDegreeToFibre p (2 * (k : ℤ)) ≫
        StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp p =
      nativeMayRawRankOrdinary (singularLocalTwoSphere p) (originalMayStrictLaws p) k ≫
        nativeCentralUnreflectedLocalization p := by
  have h := congrArg (· ≫ nativeMayUnaryCentralLocalization p)
    (selfEqRankBarSubdivisionCoreStage_fibreIso p k)
  refine Eq.trans ?_ (h.trans ((Category.assoc _ _ _).trans
    (nativeMayRawRankOrdinary_localization (singularLocalTwoSphere p) (originalMayStrictLaws p) k p)))
  exact ((Category.assoc _ _ _).trans
    (congrArg (selfEqRankBarSubdivisionCoreStage p k ≫ ·) (Category.assoc _ _ _))).symm

end StableAdams.EvenPicardSpectrum.MayRectification
