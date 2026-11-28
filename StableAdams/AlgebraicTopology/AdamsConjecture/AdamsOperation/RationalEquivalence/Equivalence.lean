module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.FractureSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.AnalyticSection
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.ColumnwiseHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.EquivalenceOfAnalytic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replaced Adams map is a rigid equivalence at the marked data, unconditionally

Composes the marked 2-of-3 transport with the strict rational homology of `psiAnRigSU`
(Fracture) and the original analytic column theorem (original J).
-/

open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

theorem original_adams_analytic_rat_closed (q : ℕ) [Fact q.Prime] :
    StableAdams.ArithmeticFractureSquare.ClassicalAdams.MarkedAdams.OriginalAdamsAnalyticRat q :=
  StableAdams.ArithmeticFractureSquare.ClassicalAdams.MarkedAdams.original_adams_analytic_rat_of_homology
    (StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower.original_psiAnRigSU_ratHomology_of_columns q
      (Fact.out : q.Prime).pos
      (StableAdams.SectionedFibrationClassification.CBar.original_analytic_power_columnwise q (Fact.out : q.Prime).pos))

theorem fractureAdamsOperation_isEquiv (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :
    RigSObj.IsEquiv (Constr.RF.map (psiAFSTop p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))) :=
  fractureAdamsOperation_isEquiv_of_rat p q hpq (original_adams_analytic_rat_closed q)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
