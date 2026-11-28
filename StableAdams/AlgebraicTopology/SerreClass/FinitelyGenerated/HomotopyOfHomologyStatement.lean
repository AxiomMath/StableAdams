module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.Finiteness.Defs
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Serre finite-generation statement for homotopy groups

`FiniteHomotopyOfFiniteIntegralHomology` is the proposition with the following binders and
conclusion:

* `X : StableAdams.ArithmeticFractureSquare.SphereDegree.PtSp.{u}`, with carrier `X.carrier : Type u` and base point `X.base`;
* `[SimplyConnectedSpace X.carrier] [T2Space X.carrier] [Topology.CWComplex (Set.univ : Set X.carrier)]`;
* `hH : ∀ n, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of X.carrier) n)`;
* the conclusion `∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))`.
-/

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

/-- **The statement, as a proposition at universe `u`.** -/
def FiniteHomotopyOfFiniteIntegralHomology : Prop :=
  ∀ (X : StableAdams.ArithmeticFractureSquare.SphereDegree.PtSp.{u})
    [SimplyConnectedSpace X.carrier] [T2Space X.carrier]
    [Topology.CWComplex (Set.univ : Set X.carrier)],
    (∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of X.carrier) n)) →
    ∀ k : ℕ, Module.Finite ℤ
      (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base))

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
