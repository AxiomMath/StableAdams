module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftLoopClass
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftInitialEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof.  Both augmented apex edges of the rank-one simplex `(J, g)`:
the initial edge becomes the degenerate edge at the source vertex of `mayF4OriginalZeroSimplex`,
the terminal edge becomes that simplex, which is a loop.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X := singularLocalTwoSphere p
private abbrev L := PtSSet.toSSet.obj ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).obj.obj (FinPt.of 1))
private abbrev augOne := PtSSet.toSSet.map ((mayOperatorBarAugmentation (X p)).hom.app (FinPt.of 1))

theorem originalMayF4ApexInitial_left_edge :
    ((originalMayF4ApexInitial p J g).map (augOne p)).edge =
      (L p).σ 0 ((L p).δ 1 (mayF4OriginalZeroSimplex (X p) J g)) :=
  mayF4Augmentation_initialEdge' (X p) J g

/-- The left-leg trace of the apex loop is the `gammaCutTrace` in the literal May Γ-space between
the degenerate edge at the source of the original frame simplex and that simplex. -/
theorem originalMayF4ApexLoop_leftTrace_edges
    {a b : (L p) _⦋0⦌} (e₀ e₁ : (L p).Edge a b)
    (h₀ : e₀.edge = (L p).σ 0 ((L p).δ 1 (mayF4OriginalZeroSimplex (X p) J g)))
    (h₁ : e₁.edge = mayF4OriginalZeroSimplex (X p) J g) :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p J g).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      gammaCutTrace (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)) e₀ e₁ :=
  (originalMayF4ApexLoop_leftTrace p J g).trans
    (gammaCutTrace_congr_edge (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)) _ _ e₀ e₁
      ((originalMayF4ApexInitial_left_edge p J g).trans h₀.symm)
      ((originalMayF4ApexTerminal_left_edge p J g).trans h₁.symm))

end StableAdams.EvenPicardSpectrum.MayRectification
