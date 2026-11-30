module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.ZeroSectionSpectrumIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.SourceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

abbrev paperPlacSource := fractureToKuIsoOfRow p q (paperRFZeroLadderIso p q hpq)

end StableAdams.PLocalStableAdamsConjecture
