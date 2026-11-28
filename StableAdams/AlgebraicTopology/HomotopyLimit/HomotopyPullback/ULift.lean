module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianInvariance
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares and universe lifts

* **`isHC_ulift_iff`**: a strict square of simplicial sets in `SSet.{0}` is homotopy cartesian (`ProperModelDerivedPullback.sSetFact`) iff
  its image under `SSet.uliftFunctor.{1, 0}` is (realization detects homotopy cartesian squares in both universes, and
  the natural homeomorphisms `|ULift X| ≃ₜ |X|` (`hU`, `hU_nat`) compare the realized squares).
-/

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Gen

variable {X X' B B' : SSet.{0}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B') (w : p ≫ f = α ≫ q)

include w in
theorem ulift_w : SSet.uliftFunctor.{1, 0}.map p ≫ SSet.uliftFunctor.{1, 0}.map f =
    SSet.uliftFunctor.{1, 0}.map α ≫ SSet.uliftFunctor.{1, 0}.map q := by
  rw [← Functor.map_comp, ← Functor.map_comp, w]

theorem hU_sq {Y Z : SSet.{0}} (g : Y ⟶ Z) :
    (SSet.toTop.map g).hom.comp (hU Y : C(_, _)) = (hU Z : C(_, _)).comp (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map g)).hom :=
  ContinuousMap.ext fun z => (hU_nat g z).symm

/-- **Universe lifts detect homotopy cartesian squares.** -/
theorem isHC_ulift_iff :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (SSet.uliftFunctor.{1, 0}.map f)
        (SSet.uliftFunctor.{1, 0}.map q) (SSet.uliftFunctor.{1, 0}.map p) (SSet.uliftFunctor.{1, 0}.map α)
        (ulift_w p q α f w) ↔
      StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact f q p α w := by
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized, StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized]
  exact StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isOrdHomotopyCartesian_iff_of_weq _ _
    (hU X : C(_, _)) (hU X' : C(_, _)) (hU B : C(_, _)) (hU B' : C(_, _))
    (hU_sq p) (hU_sq q) (hU_sq α) (hU_sq f)
    (isCubicalWeakEquivalence_homeomorph _) (isCubicalWeakEquivalence_homeomorph _)
    (isCubicalWeakEquivalence_homeomorph _) (isCubicalWeakEquivalence_homeomorph _)

end Gen

end StableAdams.SectionedFibrationClassification.FracQ
