module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.RigidSectionScalar
import StableAdams.AlgebraicTopology.SingularHomology.ULiftRational
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.SectionHomologyIso
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat

/-- Universe lifting preserves a scalar on normalized rational homology. -/
theorem nH_ulift_ratHom_nsmul {K : SSet.{0}} (f : K ⟶ K) (d c : ℕ)
    (hf : nH ℚ d f = c • 𝟙 _) :
    nH (ULift.{1} ℚ) d (SSet.uliftFunctor.{1, 0}.map f) = c • 𝟙 _ := by
  have ordinary : SSet.homologyMap f (ModuleCat.of ℚ ℚ) d = c • 𝟙 _ := by
    apply (cancel_mono (StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso ℚ K d).hom).1
    rw [StableAdams.SuspendedPowerMapDegree.normalizedCoefficientHomologyIso_natural ℚ f d, hf,
      Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  exact StableAdams.SuspendedPowerMapDegree.normalized_homology_scalar (ULift.{1} ℚ) _ d c
    (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.homologyMap_ulift_ratHom_nsmul f d c ordinary)

open StableAdams.ArithmeticFractureSquare.BKRational

/-- An actual rational homology equivalence of completion units transfers
the scalar to the specified rational completion map. -/
theorem nH_ratCompletionMap_nsmul {K : SSet.{1}} (f : K ⟶ K) (d c : ℕ)
    (hunit : IsRatHomologyEquiv (ratCompletionUnit K))
    (hf : nH (ULift.{1} ℚ) d f = c • 𝟙 _) :
    nH (ULift.{1} ℚ) d (ratCompletionFunctor.map f) = c • 𝟙 _ := by
  let u : K ⟶ ratCompletionFunctor.obj K := ratCompletionUnit K
  have : IsIso (nH (ULift.{1} ℚ) d u) :=
    isIso_nH_of_isIso_homologyMap (ULift.{1} ℚ) d _ hunit
  apply (cancel_epi (nH (ULift.{1} ℚ) d u)).1
  have natural : f ≫ u = u ≫ ratCompletionFunctor.map f := ratCompletionUnit_naturality f
  rw [← nH_comp, ← natural, nH_comp, hf]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- Realizing and applying the singular functor preserves a normalized
homology scalar, via the actual singular-realization unit. -/
theorem nH_singRealMap_nsmul {K : SSet.{1}} (f : K ⟶ K) (d c : ℕ)
    (hf : nH (ULift.{1} ℚ) d f = c • 𝟙 _) :
    nH (ULift.{1} ℚ) d (TopCat.toSSet.map (SSet.toTop.map f)) = c • 𝟙 _ := by
  let u : K ⟶ TopCat.toSSet.obj (SSet.toTop.obj K) := sSetTopAdj.unit.app K
  let e := weakNormalizedHomologyIso (ULift.{1} ℚ) d u
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)
  apply (cancel_epi e.hom).1
  change nH (ULift.{1} ℚ) d u ≫ nH (ULift.{1} ℚ) d
    (TopCat.toSSet.map (SSet.toTop.map f)) = nH (ULift.{1} ℚ) d u ≫ (c • 𝟙 _)
  have natural : f ≫ u = u ≫ TopCat.toSSet.map (SSet.toTop.map f) :=
    sSetTopAdj.unit.naturality f
  rw [← nH_comp, ← natural, nH_comp, hf]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (hpq : p ≠ q)

include hpq

set_option maxHeartbeats 1000000 in
/-- Carry a scalar through the two actual straightening stages. -/
theorem hatAn_sourceHomology_nsmul (R : Type 1) [CommRing R]
    (d c n : ℕ) (J : Vec n) (S : RS n)
    (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
    (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
      ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
    (eE e₁ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
      ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
    (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
      ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
    (ha : nH R d ((secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J).app S) = c • 𝟙 _) :
    nH R d ((secNat (psiHatAn p E eP eS eE e₁) n J).app S) = c • 𝟙 _ := by
  apply (cancel_mono (hatAn_sourceHomologyIso p E hpq R d n J S eP eS eE e₁ hz).hom).1
  rw [hatAn_sourceHomologyIso_equivariant p E hpq R d n J S eP eS eE e₁ hz, ha,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 1600000 in
/-- The scalar transport at the literal marks and zero support of the source of Theorem 5.12. -/
theorem hatAn_marked_zeroHomology_nsmul (d c n : ℕ) (J : Vec n)
    (ha : nH (ULift.{1} ℚ) d
      ((secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J).app (zeroRS n)) = c • 𝟙 _) :
    nH (ULift.{1} ℚ) d
      ((secNat (psiHatAn p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
        (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) n J).app (zeroRS n)) = c • 𝟙 _ :=
  hatAn_sourceHomology_nsmul p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) hpq
    (ULift.{1} ℚ) d c n J (zeroRS n)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.EtaleHomotopyType.Straighten.zWeak_actual p) ha

set_option maxHeartbeats 1600000 in
/-- The literal marked positive-rank unary section has Adams scalar
`q ^ k` in normalized rational homology of degree `2 * k`. -/
theorem hatAn_marked_unary_zero_nH_pow (k : ℕ) (J : Vec 1)
    (hJ : J ≠ zv (FinPt.of 1)) :
    nH (ULift.{1} ℚ) (2 * k)
      ((secNat (psiHatAn p (wittComplexEmbedding q)
        (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) 1 J).app (zeroRS 1)) = q ^ k • 𝟙 _ :=
  hatAn_marked_zeroHomology_nsmul p hpq (2 * k) (q ^ k) 1 J
    (StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower.psiAnRigSU_unary_zero_nH
      q k (Fact.out : q.Prime).pos J hJ)

set_option maxHeartbeats 1600000 in
/-- The same scalar on the singular simplicial set of the rationally completed
marked section. This is the simplicial map underlying the rational AFS
projection's source action after realization. -/
theorem hatAn_marked_unary_zero_rational_nH_pow (k : ℕ) (J : Vec 1)
    (hJ : J ≠ zv (FinPt.of 1)) :
    let A := (psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
    let K := ((hatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj
      (zeroRS 1)
    IsRatHomologyEquiv (ratCompletionUnit K) →
    nH (ULift.{1} ℚ) (2 * k)
      (TopCat.toSSet.map (SSet.toTop.map (ratCompletionFunctor.map ((secNat A 1 J).app (zeroRS 1))))) =
      q ^ k • 𝟙 _ := by
  intro A K hunit
  exact nH_singRealMap_nsmul _ _ _ (nH_ratCompletionMap_nsmul _ _ _ hunit
    (hatAn_marked_unary_zero_nH_pow p hpq k J hJ))

end StableAdams.RankOneFiberDegree
