module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparisonIsIso
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.ComponentRank
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open private classical_rank from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.ComponentRank

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- Read the integral grading on the literal May row through the inverse stable comparison. -/
def placIntegralRankViaMay : Ho.obj (evenPicardSpectrum p) ⟶ Ho.obj liftedIntegerGamma.nabla :=
  letI := placMayRoof_isIso p
  inv (mayToEvenPicardHo p) ≫ Ho.map (zeroSpectrumIntegralRank
    (mayRigSObjK (selfEqFixedSmash (singularLocalTwoSphere p))).X.zeroGraded)

end StableAdams.PLocalStableAdamsConjecture
