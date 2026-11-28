module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ReturnLoopClass

@[expose] public section

/-!
# The physical and stabilized loops at the same one-object bar mark
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private unaryFrame frameVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
open private unaryAdams unaryVertex baseLeg from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private sphereLeft sphereMay unaryPoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
open private sphereBar from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private barMark from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p

private theorem sphereBar_vertex_unique (v w : (sphereBar p) _⦋0⦌) : v = w := by
  let A := (selfEqRankMonoidAction X 1).actionCat
  apply (TopCat.toSSetObjEquiv (A.internalNerve.obj (Opposite.op ⦋0⦌)) (Opposite.op ⦋0⦌)).injective
  apply ContinuousMap.ext
  intro t
  apply A.coords_injective 0
  refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.elim0 i)
  exact Subsingleton.elim (α := PUnit) _ _

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

/-- The actual corrected mark maps to the sole vertex of the sphere bar. -/
theorem placCorrectedRankOneUnaryLeft_mark_eq_nativeAdamsBarMark (frame : RankOneFrame p q) :
    sphereLeft p q hpq (unaryPoint p q hpq frame) = barMark p := by
  let L := placCorrectedRankOneUnaryToSphereBar p q hpq
  let a := baseLeg p q hpq
  let v := unaryFrame p q hpq frame
  change SSet.toTop.map L (SSet.toTop.map a (vertex v)) = _
  rw [← vertex_naturality, ← vertex_naturality]
  exact congrArg vertex (sphereBar_vertex_unique p _ _)

private theorem sphereBarUnits_mapOfEq
    {A : Type*} [TopologicalSpace A] (f : C(A, SSet.toTop.obj (sphereBar p))) {x : A}
    {y : SSet.toTop.obj (sphereBar p)} (hy : f x = y) (a : FundamentalGroup A x) :
    placRankOneSphereBarPiOneUnits p y (FundamentalGroup.mapOfEq f hy a) =
      placRankOneSphereBarPiOneUnits p (f x) (FundamentalGroup.map f x a) := by
  subst y
  rw [FundamentalGroup.mapOfEq_rfl]

/-- The actual physical left image is the stabilized bar-edge class at the
single bar mark, for every closing in the corrected unary fibre. -/
theorem placCorrectedRankOneUnaryLeftForward_eq_nativeAdamsBarLoop_at_label
    (frame : RankOneFrame p q)
    (c : Path (unaryAdams p q hpq (frameVertex p q hpq frame)) (frameVertex p q hpq frame))
    {g : GK (rankOneFactors X RankOneFractureZero.rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    FundamentalGroup.mapOfEq (sphereLeft p q hpq)
      (placCorrectedRankOneUnaryLeft_mark_eq_nativeAdamsBarMark p q hpq frame)
      (FundamentalGroup.fromPath ⟦placCorrectedRankOneUnaryForwardLoop p q hpq
        (frameVertex p q hpq frame) c⟧) =
      FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧ := by
  apply (placRankOneSphereBarPiOneUnits p (barMark p)).injective
  rw [sphereBarUnits_mapOfEq]
  rw [placCorrectedRankOneUnaryToSphereBar_forwardClass_eq_return p q hpq
    (frameVertex p q hpq frame) c]
  rw [placRankOneSphereBarPiOneUnits_apply, placRankOneSphereBarPiOneUnits_apply,
    placLiteralMayOmegaPiOneUnits_apply, placLiteralMayOmegaPiOneUnits_apply]
  rw [placNativeAdamsBarLoop_toLiteralOmega_trace p g]
  exact congrArg (fun v => Additive.toMul (mayZeroSectionSpectrumQCoordEquiv p v))
    (placCorrectedRankOneUnarySphereBarReturn_literalTrace_at_label p q hpq frame c hg)

end StableAdams.PLocalStableAdamsConjecture
