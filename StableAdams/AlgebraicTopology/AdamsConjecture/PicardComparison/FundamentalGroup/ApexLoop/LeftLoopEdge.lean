module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftInitialEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftEdges
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.CompStruct
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
Kitchloo, Theorem 5.11 and its proof.

`gammaCutTrace` of two parallel edges that bound a 2-simplex with a loop edge is the stable trace of
that loop.  For the apex loop of the rank-one simplex `(J, g)` this gives the left-leg trace as the
trace of the loop edge `mayF4OriginalZeroSimplex X J g` of the literal May Γ-space.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.PLocalStableAdamsConjecture.GammaBinary StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev U := PtSSet.toSSet.{1}

theorem mulEquivOfPath_refl {T : Type*} [TopologicalSpace T] (x : T) (γ : FundamentalGroup T x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x) γ = γ := by
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
      (Path.Homotopic.Quotient.refl x) = Iso.refl _ := by
    ext
    rfl
  change ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
    (Path.Homotopic.Quotient.refl x)).conj γ = γ
  rw [h]
  exact Iso.refl_conj γ

theorem gammaCutTrace_of_compStruct (B : GammaSpace.{1})
    {a b : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (e₀ e₁ : (U.obj (B.obj.obj (FinPt.of 1))).Edge a b)
    (l : (U.obj (B.obj.obj (FinPt.of 1))).Edge b b) (t : SSet.Edge.CompStruct e₀ l e₁) :
    gammaCutTrace B e₀ e₁ =
      stableTrace B.nabla (realizedEdge (l.map (U.map B.nablaZeroIso.inv))) := by
  let k := U.map B.nablaZeroIso.inv
  have h := positiveEdgeCut_class_of_compStruct (e₀.map k) (e₁.map k) (l.map k) (t.map k)
  refine stableTrace_conjugateClass B.nabla (Path.refl _) _ _ ?_
  refine (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl _)) h).trans ?_
  exact mulEquivOfPath_refl _ _

/-- The degenerate case: cutting a loop edge against the degenerate edge at its vertex. -/
theorem gammaCutTrace_id_left (B : GammaSpace.{1})
    {b : (U.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌}
    (l : (U.obj (B.obj.obj (FinPt.of 1))).Edge b b) :
    gammaCutTrace B (SSet.Edge.id b) l =
      stableTrace B.nabla (realizedEdge (l.map (U.map B.nablaZeroIso.inv))) :=
  gammaCutTrace_of_compStruct B _ _ l (SSet.Edge.CompStruct.idComp l)

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X := singularLocalTwoSphere p
private abbrev L := U.obj ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).obj.obj (FinPt.of 1))

/-- The original frame simplex of `g` as a loop edge of the literal May Γ-space. -/
def mayF4OriginalLoopEdge :
    (L p).Edge ((L p).δ 1 (mayF4OriginalZeroSimplex (X p) J g))
      ((L p).δ 1 (mayF4OriginalZeroSimplex (X p) J g)) :=
  SSet.Edge.mk (mayF4OriginalZeroSimplex (X p) J g) rfl
    (mayF4OriginalZeroSimplex_loop (X p) J g).symm

/-- Left-leg trace of the apex loop: the stable trace of the realized frame loop. -/
theorem originalMayF4ApexLoop_leftTrace_loop :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p J g).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      stableTrace (mayZeroSectionSpectrum p)
        (realizedEdge ((mayF4OriginalLoopEdge p J g).map
          (U.map (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).nablaZeroIso.inv))) :=
  (originalMayF4ApexLoop_leftTrace_edges p J g (SSet.Edge.id _) (mayF4OriginalLoopEdge p J g)
    rfl rfl).trans (gammaCutTrace_id_left _ _)

end StableAdams.EvenPicardSpectrum.MayRectification
