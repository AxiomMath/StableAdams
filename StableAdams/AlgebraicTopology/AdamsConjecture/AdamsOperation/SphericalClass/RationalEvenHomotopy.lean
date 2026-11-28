module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLCollapseSquare
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.EvenHomotopyGroups
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalAnalyticSectionPiTwo
import StableAdams.AlgebraicTopology.Localization.Rationalization.FiberSequence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RationalGLSectionPiTwo
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.BKCompleteness
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

noncomputable section
namespace StableAdams.RankOneFiberDegree

private abbrev rationalCoordinate (Z : TopCat.{1}) (d : ℕ) :=
  ∀ x : Z, Nonempty (Additive (HomotopyGroup (Fin (d+2)) Z x) ≃+ ℚ)

private theorem rationalCoordinate_iff {X Y : TopCat.{1}} (h : TopWE X Y) (d : ℕ) :
    (SimplyConnectedSpace X ∧ rationalCoordinate X d) ↔
      (SimplyConnectedSpace Y ∧ rationalCoordinate Y d) := by
  induction h with
  | rel A B hr =>
    obtain ⟨f, hf⟩ := hr
    let e (x : A) := (MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (d+2)) f
      (rfl : f x = f x)) (hf.2.2 (d+2) x)).toAdditive
    constructor
    · rintro ⟨hA, h⟩
      let := hA
      let := StrictLocalizationFiber.simplyConnectedSpace_of_weq f hf
      refine ⟨inferInstance, fun y => ?_⟩
      let x : A := Classical.choice inferInstance
      exact ⟨((basepointChangeMulEquiv (PathConnectedSpace.somePath y (f x)) (d+2)).toAdditive.trans
        (e x).symm |>.trans (h x).some)⟩
    · rintro ⟨hB, h⟩
      let := hB
      exact ⟨sc_of_weq_rev f hf, fun x => ⟨(e x).trans (h (f x)).some⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem markedGL_rationalCoordinate (J : Vec 1) (hc : J ≠ zv (FinPt.of 1))
    (k : ℕ) (hm : k+1 ≤ Iv J 0) :
    rationalCoordinate (rationalSourceRealization.obj (SR.obj (markedGLSection 1 J (zeroRS 1)))) (2*k) := by
  let L := markedGLSection 1 J (zeroRS 1)
  let y : L _⦋0⦌ := ((tauTop analyticBaseVertex analyticBaseVertex 1 J).app (zeroRS 1)).app _ (topENVtx analyticBaseVertex 1 J (zeroRS 1))
  let K := SR.obj L
  let x := (sSetTopAdj.unit.app L).app _ y
  let Y := SSet.toTop.obj L
  let : SimplyConnectedSpace Y := (sc_fin_sec_any analyticBaseVertex J (zeroRS 1) ⟨y⟩).1
  let : SimplyConnectedSpace (SSet.toTop.obj K) := sc_sing Y
  have h01 := pi01_of_sc K
  let Q := rationalRealization.obj K
  let : SimplyConnectedSpace Q := (sc_sing_ratSing ⟨Y, BKCompleteness.realPt L y⟩).2
  let _ := kanComplex_ratCompletion K x
  let : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨ψ, -⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x (2*k) (ratPi K x h01.1 h01.2 (2*k))
  let t := StableAdams.PLocalStableAdamsConjecture.placMarkedGLZero_piEvenInt J hc (BKCompleteness.realPt K x) k hm
  intro z
  let ε := (sSetTopAdj.counit.app Q).hom
  let e := MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (2*k+2)) ε (rfl : ε z = _))
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit Q).2.2 (2*k+2) z)
  let j := basepointChangeMulEquiv (PathConnectedSpace.somePath (X := Q) (ε z) (aU K (BKCompleteness.realPt K x))) (2*k+2)
  exact ⟨((((e.trans j).toAdditive.trans ψ.symm).trans
    (LinearEquiv.rTensor ℚ t.toIntLinearEquiv).toAddEquiv).trans (TensorProduct.lid ℤ ℚ).toAddEquiv)⟩

theorem markedHatAn_piEven_rationalCoordinate (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hc : J ≠ zv (FinPt.of 1)) (k : ℕ) (hm : k+1 ≤ Iv J 0) :
    ∀ x : rationalSourceRealization.obj (((AdamsTop.hatAn p (wittComplexEmbedding q) (completedPointBaseVertex p)
      (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1)),
      Nonempty (Additive (HomotopyGroup (Fin (2*k+2)) _ x) ≃+ ℚ) := by
  have h := hatAn_rationalGLSection_topWE p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (canonicalPaperPoint p) (markH p) (markH p) (markL p) (markL p)
    (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    hpq (HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p)) analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id 1 J (zeroRS 1)
  exact ((rationalCoordinate_iff h (2*k)).mpr
    ⟨(rationalGLSection_sc_piTwoTorsionFree analyticBaseVertex 1 J (zeroRS 1)).1, markedGL_rationalCoordinate J hc k hm⟩).2

end StableAdams.RankOneFiberDegree
