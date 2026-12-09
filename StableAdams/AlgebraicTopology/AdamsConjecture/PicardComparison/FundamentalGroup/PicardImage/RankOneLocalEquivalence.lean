module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.StableEquivalence
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FoldComparisonOfRectangles
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SmashInverse
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.Functoriality

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

`originalMayF4RightTrace_eq_fold_retained` with its weak-equivalence and inverse-evaluation
hypotheses discharged at the actual rank-one initial and terminal arrows.  The inverse object and
its evaluation come from `originalF4NativeInverseEvaluation`; the evaluation at the source of the
initial arrow is transported along that arrow, which the localization inverts.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace
open StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

theorem nativeRankOneInitial_WCW (p : ℕ) [Fact p.Prime] :
    WCW (WJp p) (nativeRankOneInitial (X p)) :=
  maySingularPowerOperatorOfSimplex_WCW (X p) p (SimplexCategory.δ (n := 0) 1) [1]
    (ContinuousMap.const (simplexParameter 1) 1)

theorem nativeRankOneTerminal_WCW (p : ℕ) [Fact p.Prime] (a : SM (X p) 1) :
    WCW (WJp p) (nativeRankOneTerminal (X p) a) :=
  maySingularPowerOperatorOfSimplex_WCW (X p) p (SimplexCategory.δ (n := 0) 0) [1]
    (ContinuousMap.const (simplexParameter 1) a)

/-- The evaluation at the source of the rank-one initial arrow, transported from the evaluation at
its target along the arrow itself. -/
def rankOneSourceEvaluation (p : ℕ) [Fact p.Prime] (D : CofSp)
    (evV : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).right ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) :
    (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).left ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp) :=
  Localization.isoOfHom (Qp p) (WCW (WJp p)) (nativeRankOneInitial (X p) ⊗ₘ 𝟙 D)
    (WCW_tensor (WJp p) (nativeRankOneInitial (X p)) (𝟙 D) (nativeRankOneInitial_WCW p)
      (WCW_iso (WJp p) _ (MorphismProperty.isomorphisms.infer_property _))) ≪≫ evV

variable (p : ℕ) [Fact p.Prime] (J : Vec 1) (g : GK (rankOneFactors (X p) J))
  (h : MayOperatorBarGrothLaws (X p)) (hr : J.1 (0 : Fin 1).succ = 1)

end StableAdams.EvenPicardSpectrum.MayRectification
