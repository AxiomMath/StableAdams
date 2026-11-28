module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.Augmentation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof (the generator calculation).

Left-leg image of an apex loop: its trace in the literal May spectrum is the `gammaCutTrace` of the
augmented edges.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev U := PtSSet.toSSet.{1}

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev A := sphereMayOperatorBarGamma p
private abbrev aug := mayOperatorBarAugmentation (X p)

theorem apexCut_leftTrace {a b : (U.obj ((A p).obj.obj (FinPt.of 1))) _⦋0⦌}
    (E₀ E₁ : (U.obj ((A p).obj.obj (FinPt.of 1))).Edge a b) :
    stableTrace (mayZeroSectionSpectrum p)
        ((apexCut p E₀ E₁).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      gammaCutTrace (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p))
        (E₀.map (U.map ((aug p).hom.app (FinPt.of 1))))
        (E₁.map (U.map ((aug p).hom.app (FinPt.of 1)))) :=
  (stableTrace_map (E := mayApex p) (F := mayZeroSectionSpectrum p)
      (sphereMayOperatorBarToZeroSection p) (apexCut p E₀ E₁)).symm.trans
    (gammaCutTrace_map (GammaSpace.nablaMap (aug p)) ((aug p).hom.app (FinPt.of 1))
      (nablaMap_zero_square (aug p)) E₀ E₁)

variable (J : Vec 1) (g : GK (rankOneFactors (X p) J))

/-- The left-leg trace of the apex loop of `(J, g)`. Its terminal edge is the original May simplex
of the frame `g`. -/
theorem originalMayF4ApexLoop_leftTrace :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p J g).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      gammaCutTrace (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p))
        ((originalMayF4ApexInitial p J g).map (U.map ((aug p).hom.app (FinPt.of 1))))
        ((originalMayF4ApexTerminal p J g).map (U.map ((aug p).hom.app (FinPt.of 1)))) :=
  apexCut_leftTrace p _ _

theorem originalMayF4ApexTerminal_left_edge :
    ((originalMayF4ApexTerminal p J g).map (U.map ((aug p).hom.app (FinPt.of 1)))).edge =
      mayF4OriginalZeroSimplex (X p) J g :=
  mayF4Augmentation_edge (X p) J g

end StableAdams.EvenPicardSpectrum.MayRectification
