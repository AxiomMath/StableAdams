module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open CategoryTheory.Limits StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

def jOrbitIsoAtBasePoint (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)
    (X : SmashPow.PtSSet.{1})
    (hRF : IsSectioned X (Constr.RF.obj (arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
      (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)))) :=
  jOrbitIso p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hRF
    (fractureAdamsOperation_isEquiv p q hpq)

end StableAdams.PLocalStableAdamsConjecture
