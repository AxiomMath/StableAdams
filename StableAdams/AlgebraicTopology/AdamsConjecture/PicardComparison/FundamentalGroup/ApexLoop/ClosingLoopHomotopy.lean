module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtensionLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.MayGammaSpaceEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.LoopHomotopyInvariance
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.ClosingLoop
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftLoopEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof.

The apex comparison `hz` of the left leg when the classified closing path is only homotopic to the
realized frame edge: if the invariant closing loop is pointwise the image, in the zero space of the
literal May spectrum, of a loop `w` of the arity-one space, and `w` is homotopic to a path that is
pointwise the realized loop edge `mayF4OriginalZeroSimplex X J g`, then `hz` holds for the apex
loop of `(J, g)`.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PicardFundamentalGroup
open StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev U := PtSSet.toSSet.{1}

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X := singularLocalTwoSphere p
private abbrev L := U.obj ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).obj.obj (FinPt.of 1))
private abbrev kL : L p ⟶ U.obj ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).nabla.E 0) :=
  U.map (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).nablaZeroIso.inv

theorem originalMayF4ApexLoop_hz_of_homotopic
    {R : Spectrum.{1}} (f : R ⟶ R) (j : R ⟶ (mayZeroSectionSpectrum p)) (hj : f ≫ j = j)
    (x : realizedZero R)
    (c : Path (ClosedMappingTorus.realizedEnd (U.map (f.f 0)) x) x)
    {y : (SSet.toTop.obj (L p) : Type _)} (w r : Path y y)
    (hw : ∀ t, ClosedMappingTorus.invariantClosingLoop f j hj x c t =
      (SSet.toTop.map (kL p)).hom (w t))
    (hh : w.Homotopic r)
    {v : (L p) _⦋0⦌} (l : (L p).Edge v v)
    (hl : l.edge = mayF4OriginalZeroSimplex (X p) J g)
    (hr : ∀ t, r t = realizedEdge l t) :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p J g).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      stableTrace (mayZeroSectionSpectrum p) (ClosedMappingTorus.invariantClosingLoop f j hj x c) := by
  refine (originalMayF4ApexLoop_leftTrace_loop p J g).trans ?_
  have h₁ : stableTrace (mayZeroSectionSpectrum p) (ClosedMappingTorus.invariantClosingLoop f j hj x c) =
      stableTrace (mayZeroSectionSpectrum p) (w.map (SSet.toTop.map (kL p)).hom.continuous) :=
    stableTrace_congr_pointwise _ _ _ hw
  have h₂ : stableTrace (mayZeroSectionSpectrum p) (w.map (SSet.toTop.map (kL p)).hom.continuous) =
      stableTrace (mayZeroSectionSpectrum p) (r.map (SSet.toTop.map (kL p)).hom.continuous) :=
    stableTrace_eq_of_loopHomotopic _ (hh.map ⟨_, (SSet.toTop.map (kL p)).hom.continuous⟩)
  have h₃ : stableTrace (mayZeroSectionSpectrum p) (r.map (SSet.toTop.map (kL p)).hom.continuous) =
      stableTrace (mayZeroSectionSpectrum p)
        (realizedEdge ((mayF4OriginalLoopEdge p J g).map (kL p))) := by
    apply stableTrace_congr_pointwise
    intro t
    exact (congrArg (SSet.toTop.map (kL p)).hom (hr t)).trans
      ((realizedEdge_apply_map (kL p) l t).trans
        (realizedEdge_apply_congr (l.map (kL p)) ((mayF4OriginalLoopEdge p J g).map (kL p))
          (congrArg ((kL p).app _) hl) t))
  exact (h₁.trans (h₂.trans h₃)).symm

end StableAdams.EvenPicardSpectrum.MayRectification
