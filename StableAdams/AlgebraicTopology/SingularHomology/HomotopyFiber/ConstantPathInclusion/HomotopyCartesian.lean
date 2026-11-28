module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.RealizedFiberInclusion
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of a homotopy-cartesian constant fibre square

The homotopy pullback over the realized point is the endpoint fibre of
the mapping path fibration. Its comparison is the literal constant-path
insertion.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

noncomputable section

universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem constantFibreSquareComm {F E B : SSet.{u}} (j : F ⟶ E) (p : E ⟶ B)
    (b : B _⦋0⦌) (hz : j ≫ p = SSet.const b) :
    SSet.stdSimplex.isTerminalObj₀.from F ≫ SSet.const b = j ≫ p :=
  (SSet.comp_const _ _).trans hz.symm

theorem realizedConstFibreInclusion_weak_of_homotopyCartesian
    {F E B : SSet.{u}} (j : F ⟶ E) (p : E ⟶ B)
    (b : B _⦋0⦌) (hz : j ≫ p = SSet.const b)
    (hc : IsHomotopyCartesian sSetFact (SSet.const b : Δ[0] ⟶ B) p
      (SSet.stdSimplex.isTerminalObj₀.from F) j (constantFibreSquareComm j p b hz)) :
    IsCubicalWeakEquivalence (realizedConstFibreInclusion j p b hz) := by
  let t := SSet.stdSimplex.isTerminalObj₀.from F
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  let w := rz_w t p j v (constantFibreSquareComm j p b hz)
  have h := (isHomotopyCartesian_iff_realized t p j v _).1 hc
  have hcmp : IsCubicalWeakEquivalence (ordComparison (rz t) (rz p) (rz j) (rz v) w) :=
    (isWeakHomotopyEquivalence_iff_isCubical _).mp h
  let e := vertexHomotopyPullbackHomeo p b
  have he : (e : C(_, _)).comp (ordComparison (rz t) (rz p) (rz j) (rz v) w) =
      realizedConstFibreInclusion j p b hz :=
    ContinuousMap.ext fun _ => rfl
  rw [← he]
  exact (isCubicalWeakEquivalence_homeomorph e).comp hcmp

end StableAdams.RankOneFiberDegree
