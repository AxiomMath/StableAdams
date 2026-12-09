module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RankOneLocalEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectifiedEdgeImage
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.AlgebraicTopology.Picard.UnitComponent.StableLoopCoordinate
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FoldComparisonOfRectangles
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.Functoriality
import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

For any pair of parallel edges of the May apex, the Picard projection of the even-Picard trace of
their positive cut along `rectifiedMayToEvenPicard` is the stabilized `gammaCutTrace` of their
images under the actual May right leg.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev U := PtSSet.toSSet.{1}

theorem nablaMap_zero_square {A B : GammaSpace.{1}} (f : A ⟶ B) :
    (GammaSpace.nablaMap f).f 0 ≫ B.nablaZeroIso.hom =
      A.nablaZeroIso.hom ≫ f.hom.app (FinPt.of 1) := by
  apply NatTrans.ext (funext fun K ↦ ?_)
  change (f.hom.app _).app K ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom.app (FinPt.of 1)).app K
  rw [Category.comp_id, Category.id_comp]

variable (p : ℕ) [Fact p.Prime]

private abbrev A := sphereMayOperatorBarGamma p
private abbrev R := sphereMayOperatorBarToPicard p (originalMayStrictLaws p)

/-- The apex loop of a pair of parallel apex edges. -/
abbrev apexCut {a b : (U.obj ((A p).obj.obj (FinPt.of 1))) _⦋0⦌}
    (E₀ E₁ : (U.obj ((A p).obj.obj (FinPt.of 1))).Edge a b) :=
  positiveEdgeCut (E₀.map (U.map (A p).nablaZeroIso.inv)) (E₁.map (U.map (A p).nablaZeroIso.inv))

theorem apexCut_projectedRightTrace {a b : (U.obj ((A p).obj.obj (FinPt.of 1))) _⦋0⦌}
    (E₀ E₁ : (U.obj ((A p).obj.obj (FinPt.of 1))).Edge a b) :
    stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p)
        ((apexCut p E₀ E₁).map (realMap (rectifiedMayToEvenPicard p) 0).f.continuous)) =
      stableHomotopyGroupMap (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1
        (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p)
          (E₀.map (U.map ((R p).hom.app (FinPt.of 1))))
          (E₁.map (U.map ((R p).hom.app (FinPt.of 1))))) := by
  have ht := stableTrace_map (E := mayApex p) (F := evenPicardSpectrum p)
    (rectifiedMayToEvenPicard p) (apexCut p E₀ E₁)
  have hc := ConcreteCategory.congr_hom
    (stableHomotopyGroupMap_comp (rectifiedMayToEvenPicard p) (evenPicardToPicard p) 1)
    (stableTrace (mayApex p) (apexCut p E₀ E₁))
  have hp := rectifiedMayToEvenPicard_projection p
  have hd := ConcreteCategory.congr_hom
    (stableHomotopyGroupMap_comp (GammaSpace.nablaMap (R p)) (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1)
    (stableTrace (mayApex p) (apexCut p E₀ E₁))
  have hg := gammaCutTrace_map (GammaSpace.nablaMap (R p)) ((R p).hom.app (FinPt.of 1))
    (nablaMap_zero_square (R p)) E₀ E₁
  refine (congrArg (stableHomotopyGroupMap (evenPicardToPicard p) 1) ht.symm).trans ?_
  refine hc.symm.trans ?_
  refine (congrArg (fun m ↦ stableHomotopyGroupMap m 1 (stableTrace (mayApex p) (apexCut p E₀ E₁))) hp).trans ?_
  exact hd.trans (congrArg (stableHomotopyGroupMap (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1) hg)

theorem gammaCutTrace_congr_edge (B : GammaSpace.{1})
    {a b a' b' : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e₀ e₁ : (U.obj (B.obj.obj (FinPt.of 1))).Edge a b)
    (e₀' e₁' : (U.obj (B.obj.obj (FinPt.of 1))).Edge a' b')
    (h₀ : e₀.edge = e₀'.edge) (h₁ : e₁.edge = e₁'.edge) :
    gammaCutTrace B e₀ e₁ = gammaCutTrace B e₀' e₁' := by
  obtain rfl : a = a' := e₀.src_eq.symm.trans ((congrArg _ h₀).trans e₀'.src_eq)
  obtain rfl : b = b' := e₀.tgt_eq.symm.trans ((congrArg _ h₀).trans e₀'.tgt_eq)
  obtain rfl : e₀ = e₀' := SSet.Edge.ext h₀
  obtain rfl : e₁ = e₁' := SSet.Edge.ext h₁
  rfl

open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree MonoidalCategory

private abbrev X := singularLocalTwoSphere p
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

set_option maxHeartbeats 1600000 in
/-- Projected right-leg trace of an apex loop cut out by the two rectified F4 edges.  The
hypotheses `hE₀, hE₁` say that the parallel apex edges `E₀, E₁` are the rectified initial and
terminal edges of the rank-one simplex `(J, g)`; that these two simplices have common endpoints in
the apex is part of these hypotheses.  The inverse object `D` and its evaluation `evV`
are arbitrary, so the statement binds to any choice made by the fold readout. -/
theorem apexCut_projectedFoldTrace (J : Vec 1) (g : GK (rankOneFactors (X p) J))
    (hr : J.1 (0 : Fin 1).succ = 1)
    {a b : (U.obj ((A p).obj.obj (FinPt.of 1))) _⦋0⦌}
    (E₀ E₁ : (U.obj ((A p).obj.obj (FinPt.of 1))).Edge a b)
    (hE₀ : E₀.edge = mayF4RectifiedInitialEdge (X p) J g)
    (hE₁ : E₁.edge = mayF4RectifiedEdge (X p) J g) (D : CofSp)
    (evV : (Qp p).obj ((Arrow.mk (nativeRankOneInitial (X p))).right ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) :
    stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p)
        ((apexCut p E₀ E₁).map (realMap (rectifiedMayToEvenPicard p) 0).f.continuous)) =
      stableHomotopyGroupMap (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1
        (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p)
          ((nativePairCoreEdge p D _ (nativeRankOneInitial_WCW p)).map
            (nativePairGammaTgt p D _ _ (rankOneSourceEvaluation p D evV) evV (FinPt.fold 2) ≫
              gammaFibreInclude (picardCoreProjection p) 1))
          ((nativePairCoreEdge p D _
            (nativeRankOneTerminal_WCW p (mayF4RankOneLabel (X p) J g hr))).map
            (nativePairGammaTgt p D _ _ (rankOneSourceEvaluation p D evV) evV (FinPt.fold 2) ≫
              gammaFibreInclude (picardCoreProjection p) 1))) := by
  have h := originalMayF4RightTrace_eq_fold_retained p J g (nativeMayGrothLaws (X p)) hr D
    (rankOneSourceEvaluation p D evV) evV (nativeRankOneInitial_WCW p)
    (nativeRankOneTerminal_WCW p (mayF4RankOneLabel (singularLocalTwoSphere p) J g hr))
  refine (apexCut_projectedRightTrace p E₀ E₁).trans
    (congrArg (stableHomotopyGroupMap (qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1) ?_)
  refine (gammaCutTrace_congr_edge (StableAdams.EvenPicardSpectrum.picardGamma p) _ _
    (originalMayF4RightInitial p J g (nativeMayGrothLaws (X p)))
    (originalMayF4RightTerminal p J g (nativeMayGrothLaws (X p))) ?_ ?_).trans h
  · exact congrArg ((U.map ((R p).hom.app (FinPt.of 1))).app _) hE₀
  · exact congrArg ((U.map ((R p).hom.app (FinPt.of 1))).app _) hE₁

end StableAdams.EvenPicardSpectrum.MayRectification
