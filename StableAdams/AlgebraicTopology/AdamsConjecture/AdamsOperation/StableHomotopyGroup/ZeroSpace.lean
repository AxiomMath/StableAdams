module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.SourceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten
open StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.SequentialDerivedCoequalizer StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

/-- The fracture Adams endomorphism on the whole localized virtual unitary space. -/
noncomputable def placLocalBUAdams
    (e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1})) :=
  (kuZeroSpaceIso p).inv ≫ derivedZeroSpace.map (hoConjugate (fractureAdamsOperation p q) (fractureToKuIsoOfRow p q e)) ≫
    (kuZeroSpaceIso p).hom

end StableAdams.PLocalStableAdamsConjecture
