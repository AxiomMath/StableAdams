module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.FractureSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replaced Adams map is a rigid equivalence at the marked data

`Constr.RF.map (psiAFSTop …)` at `E := wittComplexEmbedding q` and the literal marks, by 2-of-3 through
the rational transport (original-J source f8c0a53a, opens repaired), given only the analytic input
`OriginalAdamsAnalyticRat q`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.MarkedAdams

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime]

theorem fractureAdamsOperation_isEquiv_of_rat (hpq : p ≠ q) (ha : OriginalAdamsAnalyticRat q) :
    RigSObj.IsEquiv (Constr.RF.map (psiAFSTop p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))) :=
  Constr.isEquiv_RF_map (original_psiAFSTop_isEquiv p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
    (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) hpq (zWeak_actual p) ha)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
