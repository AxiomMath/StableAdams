module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of simplicial sets preserve vertices

`vertex_of_map`: a map of simplicial sets carries vertices to vertices, so no map goes from a
simplicial set with a vertex to one without.
-/

open CategoryTheory Limits Opposite Simplicial SSet

  StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

/-! ### Affine resolutions and totalizations of empty inputs -/

instance (p : ℕ) [_root_.Fact p.Prime] : Nontrivial (Fp.{u} p) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg ULift.down h)⟩⟩

variable (p : ℕ) [_root_.Fact p.Prime]

/-- A map of simplicial sets carries vertices to vertices: no map from a nonempty to an empty value. -/
theorem vertex_of_map {K L : SSet.{u}} (f : K ⟶ L) (h : Nonempty (K _⦋0⦌)) : Nonempty (L _⦋0⦌) :=
  h.map (f.app _)

end StableAdams.ArithmeticFractureSquare.ModP
