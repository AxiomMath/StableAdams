module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity in terms of the fundamental group

* `simplyConnected_iff_fundamentalGroup`: simply connected iff path connected with trivial
  fundamental group at every point;
* `simplyConnected_iff_pi1`: the same with `π₁` in the cube model of the homotopy groups.
-/

open scoped unitInterval Topology

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem simplyConnected_iff_fundamentalGroup :
    SimplyConnectedSpace X ↔ PathConnectedSpace X ∧ ∀ x : X, Subsingleton (FundamentalGroup X x) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine and_congr_right fun _ => forall_congr' fun x => ⟨fun h => ⟨fun a b => ?_⟩, fun h γ => ?_⟩
  · obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    exact congrArg CategoryTheory.End.of ((Quotient.sound (h a)).trans (Quotient.sound (h b)).symm)
  · exact Quotient.exact (congrArg FundamentalGroup.toPath
      (@Subsingleton.elim (FundamentalGroup X x) h (.fromPath ⟦γ⟧) (.fromPath ⟦Path.refl x⟧)))

theorem simplyConnected_iff_pi1 :
    SimplyConnectedSpace X ↔ PathConnectedSpace X ∧ ∀ x : X, Subsingleton (π_ 1 X x) := by
  rw [simplyConnected_iff_fundamentalGroup]
  exact and_congr_right fun _ => forall_congr' fun x =>
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).subsingleton_congr.symm

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
