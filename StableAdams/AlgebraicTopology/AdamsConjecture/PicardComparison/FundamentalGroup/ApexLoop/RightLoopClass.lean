module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.ParallelEdges
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.ProjectedLoopClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

The rectified initial and terminal edges of a rank-one bar simplex are parallel in the May apex.
Their positive cut is the apex loop `originalMayF4ApexLoop`, and the Picard projection of its
right-leg trace is the stabilized trace of the folded rank-one pair.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X := singularLocalTwoSphere p
private abbrev KA :=
  PtSSet.toSSet.obj ((sphereMayOperatorBarGamma p).obj.obj (FinPt.of 1))
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

/-- The rectified initial edge of the rank-one simplex `(J, g)` as an edge of the apex. -/
def originalMayF4ApexInitial :
    (KA p).Edge ((KA p).δ 1 (mayF4RectifiedInitialEdge (X p) J g))
      ((KA p).δ 0 (mayF4RectifiedInitialEdge (X p) J g)) :=
  SSet.Edge.mk (mayF4RectifiedInitialEdge (X p) J g) rfl rfl

/-- The rectified terminal edge, with the same endpoints. -/
def originalMayF4ApexTerminal :
    (KA p).Edge ((KA p).δ 1 (mayF4RectifiedInitialEdge (X p) J g))
      ((KA p).δ 0 (mayF4RectifiedInitialEdge (X p) J g)) :=
  SSet.Edge.mk (mayF4RectifiedEdge (X p) J g)
    (mayF4Rectified_source_eq (X p) J g).symm (mayF4Rectified_target_eq (X p) J g).symm

/-- The apex loop of the rank-one simplex `(J, g)`. -/
abbrev originalMayF4ApexLoop :=
  apexCut p (originalMayF4ApexInitial p J g) (originalMayF4ApexTerminal p J g)

/-- Picard projection of the right-leg trace of the apex loop, for every inverse object and
evaluation. -/
theorem originalMayF4ApexLoop_projectedFoldTrace (hr : J.1 (0 : Fin 1).succ = 1) (D : CofSp)
    (evV : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).right ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) :
    stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p)
        ((originalMayF4ApexLoop p J g).map (realMap (rectifiedMayToEvenPicard p) 0).f.continuous)) =
      stableHomotopyGroupMap (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1
        (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p)
          ((nativePairCoreEdge p D _ (nativeRankOneInitial_WCW p)).map
            (nativePairGammaTgt p D _ _ (rankOneSourceEvaluation p D evV) evV (FinPt.fold 2) ≫
              gammaFibreInclude (picardCoreProjection p) 1))
          ((nativePairCoreEdge p D _
            (nativeRankOneTerminal_WCW p (mayF4RankOneLabel (X p) J g hr))).map
            (nativePairGammaTgt p D _ _ (rankOneSourceEvaluation p D evV) evV (FinPt.fold 2) ≫
              gammaFibreInclude (picardCoreProjection p) 1))) :=
  apexCut_projectedFoldTrace p J g hr _ _ rfl rfl D evV

end StableAdams.EvenPicardSpectrum.MayRectification
