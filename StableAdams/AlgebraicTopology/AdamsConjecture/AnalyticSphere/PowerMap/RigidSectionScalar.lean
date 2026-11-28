module

public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticAdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.ZeroSectionScalar
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.AnalyticSection
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# Rational Adams scalar on the literal analytic rigid section

Carry the scalar from the uncollapsed analytic piece to the same
positive unary section in the universe of the marked fracture.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.SuspendedPowerMapDegree

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower

/-- Ordinary rational homology of every positive unary zero section of the
literal universe-one analytic Adams map has the scalar $q^k$ in degree $2k$. -/
theorem psiAnRigSU_unary_zero_homology_nsmul (q k : ℕ) (hq : 0 < q)
    (I : Vec 1) (hI : I ≠ zv (FinPt.of 1)) :
    SSet.homologyMap ((psiAnRigSU q hq).φ 1 I (zeroRS 1)) QMod.{1} (2 * k) =
      q ^ k • 𝟙 _ := by
  have hpos : I.1 1 ≠ 0 := fun h => hI (vec_one_ext ℕ h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have grade : vecI I = fun _ : Fin 1 => m + 1 := by
    funext t
    obtain rfl : t = 0 := Subsingleton.elim _ _
    exact hm
  refine psiAnRigSU_section_homology_nsmul q hq 1 I (zeroRS 1) hI (2 * k) (q ^ k) ?_
  rw [grade, RankOneNorm.nz_zeroRS]
  exact homologyMap_psiAnZero_even m q k hq

/-- The same identity in normalized rational homology on the literal section. -/
theorem psiAnRigSU_unary_zero_nH (q k : ℕ) (hq : 0 < q) (I : Vec 1)
    (hI : I ≠ zv (FinPt.of 1)) :
    nH (ULift.{1} ℚ) (2 * k) ((psiAnRigSU q hq).φ 1 I (zeroRS 1)) = q ^ k • 𝟙 _ :=
  normalized_homology_scalar (ULift.{1} ℚ) _ (2 * k) (q ^ k)
    (psiAnRigSU_unary_zero_homology_nsmul q k hq I hI)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower
