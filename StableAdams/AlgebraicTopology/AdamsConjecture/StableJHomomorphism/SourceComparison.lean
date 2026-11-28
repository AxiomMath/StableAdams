module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source anchor of the statement of Theorem 5.12

`fractureToKuIso p q e` is the comparison of the fracture model with `ku_(p)` through a zigzag `e` of
zero-section comparisons and the fixed two-leg source of the localized topological row. It is used
in `AdamsConjecture/Statement.lean` and by files that must sit below the final statement.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.SequentialDerivedCoequalizer
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "Bfrac" => arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
  (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Bcl" => PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)

/-- The source comparison through a zigzag `e`. -/
abbrev fractureToKuIso (e : Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅
    Ho.obj ((reedyZeroSection Bcl).nabla : Spectrum.{1})) :
    Ho.obj ((reedyZeroSection Bfrac).nabla : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}) :=
  e ≪≫ (kuIsoLocalizedBGL p).symm

end StableAdams.PLocalStableAdamsConjecture
