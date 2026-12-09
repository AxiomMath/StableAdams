module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The selected and the cubical weak homotopy equivalence predicates

* `isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence`: the selected weak homotopy equivalence
  predicate (`StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence`: bijection on path components and on all
  positive cubical homotopy groups) implies the cubical predicate of the Whitehead theorem
  (`StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence`, which also asks the degree-zero cubical group);
  degree zero is transported along Mathlib's `HomotopyGroup.pi0EquivZerothHomotopy`.
* `isCubicalWeakEquivalence_toTop_map`: the realization of a selected Kan–Quillen weak equivalence
  of simplicial sets (`SSetW.IsWeakEquivalence`) is a weak homotopy equivalence in the cubical
  predicate.
-/

noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace StableAdams.ConnectiveComplexKTheory

/-- **Bridge between the selected and cubical weak homotopy equivalence predicates.** -/
theorem isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (h : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f) :
    StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence f := by
  refine ⟨fun b => ?_, fun e e' j => ?_, fun n e => ?_⟩
  · obtain ⟨a, ha⟩ := h.1.2 (ZerothHomotopy.mk b)
    induction a using Quotient.inductionOn with | h a =>
    exact ⟨a, Quotient.exact ha⟩
  · exact Quotient.exact (h.1.1 (Quotient.sound j : StableAdams.GammaSpaceHomotopyTheory.zerothMap f (ZerothHomotopy.mk e) =
      StableAdams.GammaSpaceHomotopyTheory.zerothMap f (ZerothHomotopy.mk e')))
  · cases n with
    | zero =>
      have hc : (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := f e)) ∘
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f e = f e) =
          StableAdams.GammaSpaceHomotopyTheory.zerothMap f ∘ (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := e)) := by
        funext q
        induction q using Quotient.inductionOn
        rfl
      have hb : Function.Bijective ((HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := f e)) ∘
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 0) f (rfl : f e = f e)) := by
        rw [hc]
        exact h.1.comp (Equiv.bijective _)
      exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1 hb
    | succ n =>
      have hc : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) f (rfl : f e = f e) =
          StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (n + 1)) f e := by
        funext q
        induction q using Quotient.inductionOn
        rfl
      rw [hc]
      exact h.2 n e

/-- **The selected Kan–Quillen criterion**: a selected weak equivalence of simplicial sets has a
weak homotopy equivalence as realized map, in the cubical predicate of the Whitehead theorem. -/
theorem isCubicalWeakEquivalence_toTop_map {K L : SSet.{u}} (f : K ⟶ L)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.ArithmeticFractureSquare.Serre.IsCubicalWeakEquivalence (SSet.toTop.map f).hom :=
  isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence _ hf

end StableAdams.ConnectiveComplexKTheory
