module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.SingularHomology
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.HomologyIso
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
import StableAdams.AlgebraicTopology.Hurewicz.DegreeOne.Vanishing
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.SingularComparison
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped Topology.Homotopy

namespace StableAdams.McDuffSegalGroupCompletion

attribute [local instance 0] ULift.module ULift.smulLeft

def higherHurewiczIntegralAddEquiv {X : Type 1} [TopologicalSpace X] {x : X} {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      (SSet.homology (TopCat.toSSet.obj (TopCat.of X)) integralCoefficient (n + 2) :
        ModuleCat.{1} ℤ) :=
  (Higher.cubicalHurewiczSingularHomologyAddEquiv hX).trans
    (integralHomologyIso (TopCat.toSSet.obj (TopCat.of X)) (n + 2)).toLinearEquiv.toAddEquiv

theorem higher_homotopy_subsingleton_of_integral_zero {X : Type 1} [TopologicalSpace X]
    (x : X) (n : ℕ) (hn : 2 ≤ n)
    (hX : ∀ k < n, Subsingleton (HomotopyGroup (Fin k) X x))
    (hH : Subsingleton
      (SSet.homology (TopCat.toSSet.obj (TopCat.of X)) integralCoefficient n : ModuleCat.{1} ℤ)) :
    Subsingleton (HomotopyGroup (Fin n) X x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  exact (Additive.ofMul.trans (higherHurewiczIntegralAddEquiv hX).toEquiv).subsingleton_congr.mpr hH

theorem all_homotopy_subsingleton_of_integral_zero {X : Type 1} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) [Subsingleton (HomotopyGroup (Fin 1) X x)]
    (hH : ∀ n : ℕ, Subsingleton
      (SSet.homology (TopCat.toSSet.obj (TopCat.of X)) integralCoefficient (n + 2) :
        ModuleCat.{1} ℤ)) (k : ℕ) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).mp inferInstance
    | 1 => exact inferInstance
    | n + 2 => exact higher_homotopy_subsingleton_of_integral_zero x (n + 2) (by omega) ih (hH n)

theorem all_homotopy_subsingleton_of_singH_zero {X : Type 1} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X)
    (hcomm : ∀ a b : HomotopyGroup (Fin 1) X x, a * b = b * a)
    (hH : ∀ n : ℕ, Subsingleton (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of X) (n + 1))) (k : ℕ) : Subsingleton (HomotopyGroup (Fin k) X x) := by
  let _ : Subsingleton (HomotopyGroup (Fin 1) X x) := pi1_subsingleton_of_singH_zero x hcomm (hH 0)
  exact all_homotopy_subsingleton_of_integral_zero x
    (fun n => (subsingleton_singH_iff (TopCat.of X) (n + 2)).1 (hH (n + 1))) k

end StableAdams.McDuffSegalGroupCompletion
