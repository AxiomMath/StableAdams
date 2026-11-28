module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.Good
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.Completeness
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.AnalyticStraightenedMap
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.PositiveGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RigidNerveProper
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.AdamsHomologyScalar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

/-- A simplicial set whose realization is simply connected is rationally good. -/
theorem isRatGood_of_simplyConnected_realization (K : SSet.{u}) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)] : IsRatGood K := by
  let X : PtSp.{u} := ⟨SSet.toTop.obj K, RealizationPiZero.vertex x⟩
  have h : IsRatGood (TopCat.toSSet.obj (TopCat.of X.carrier)) :=
    isRatGood_sing_of_ratUnitHomologyIso Killing.ratUnitHomologyIso X
  exact (isRatGood_iff_of_isWeakEquivalence (sSetTopAdj.unit.app K) x
    (KanQuillen.isWeakEquivalence_unit K)).2 h

private theorem hasVertex_ratGood_iff_of_weak {K L : SSet.{u}} (f : K ⟶ L)
    (h : SSetW.IsWeakEquivalence f) :
    (Nonempty (K _⦋0⦌) ∧ IsRatGood K) ↔ (Nonempty (L _⦋0⦌) ∧ IsRatGood L) := by
  have v := vertex_iff_of_weq f h
  constructor
  · rintro ⟨⟨x⟩, hg⟩
    exact ⟨v.1 ⟨x⟩, (isRatGood_iff_of_isWeakEquivalence f x h).1 hg⟩
  · rintro ⟨hv, hg⟩
    obtain ⟨x⟩ := v.2 hv
    exact ⟨⟨x⟩, (isRatGood_iff_of_isWeakEquivalence f x h).2 hg⟩

private theorem hasVertex_ratGood_iff_of_rigWeak {A B : RigSObj.{u}}
    (h : RigSObj.WeaklyEquivalent A B) (n : ℕ) (J : Vec n) (S : RS n) :
    (Nonempty (((A.X.sec n J).obj S) _⦋0⦌) ∧ IsRatGood ((A.X.sec n J).obj S)) ↔
      (Nonempty (((B.X.sec n J).obj S) _⦋0⦌) ∧ IsRatGood ((B.X.sec n J).obj S)) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨f, hf⟩ := h
    exact hasVertex_ratGood_iff_of_weak (f.φ n J S) (hf n J S)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

set_option maxHeartbeats 3000000 in
/-- The actual marked analytic section has a rational-homology-equivalent
completion unit at every positive grade. Goodness comes from the GL section
via the rational topological normalizer comparison and the actual source zigzag. -/
theorem hatAn_marked_ratCompletionUnit_pos (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (n : ℕ) (J : Vec n) (S : RS n) (hJ : J ≠ zv (FinPt.of n)) :
    IsRatHomologyEquiv (ratCompletionUnit
      (((hatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec n J).obj S)) := by
  let t := (tauTop analyticBaseVertex analyticBaseVertex n J).app S
  let x := topENVtx analyticBaseVertex n J S
  let _ : SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n J) (J = zv (FinPt.of n))).obj S)) :=
    DiskSphere.sc_topGL_pos J S hJ
  have hg := isRatGood_of_simplyConnected_realization _ (t.app _ x)
  have hEN := (isRatGood_iff_of_isRatHomologyEquiv t x
    (DiskSphere.ratTauTop_pos J analyticBaseVertex analyticBaseVertex S hJ)).2 hg
  let z := rigZ (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex analyticBaseVertex
  have hRow := (hasVertex_ratGood_iff_of_weak (z.φ n J S)
    (isEquiv_rigZ zWeak_singularAnalyticRealization_id analyticBaseVertex analyticBaseVertex n J S)).1 ⟨⟨x⟩, hEN⟩
  let a := anToRealU mark0 analyticBaseVertex
  have hAn := (hasVertex_ratGood_iff_of_weak (a.φ n J S)
    (isEquiv_anToRealU mark0 analyticBaseVertex rigGeom_SN n J S)).2 hRow
  exact ((hasVertex_ratGood_iff_of_rigWeak
    (Coherent.kapAn_src_weaklyEquivalent p (wittComplexEmbedding q) hpq
      (StableAdams.EtaleHomotopyType.Straighten.zWeak_actual p) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
    n J S).1 hAn).2

set_option maxHeartbeats 3000000 in
/-- The normalized homology scalar for the rational AFS source action
at every positive unary grade and zero support. -/
theorem hatAn_marked_unary_zero_rational_nH_pow_actual (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (k : ℕ) (J : Vec 1) (hJ : J ≠ zv (FinPt.of 1)) :
    let A := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
    nH (ULift.{1} ℚ) (2 * k)
      (TopCat.toSSet.map (SSet.toTop.map (ratCompletionFunctor.map ((secNat A 1 J).app (zeroRS 1))))) =
      q ^ k • 𝟙 _ :=
  hatAn_marked_unary_zero_rational_nH_pow p hpq k J hJ
    (hatAn_marked_ratCompletionUnit_pos p q hpq 1 J (zeroRS 1) hJ)

end StableAdams.RankOneFiberDegree
