module

public import StableAdams.Topology.Homotopy.Cofibration.PointHEP
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Point cofibrations and closed HEP inclusions

This file compares `PointHEP` (a closed point with
the homotopy extension property for targets in a universe `w`, the homotopy on the point being a
path `I → Y`) with `StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP` of the singleton (the homotopy
being a map `{x} × I → Y`). The two are equivalent in every target universe. Consequently a
well-pointed space in the universe of `X` carries regular NDR data for its basepoint.
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR

namespace StableAdams.AlgebraicPermutativeCategories

universe u w

variable {X : Type*} [TopologicalSpace X]

/-- A point cofibration is a closed HEP inclusion of the singleton, in the same target
universe. -/
theorem PointHEP.isClosedHEP {x : X} (h : PointHEP.{w} X x) : IsClosedHEP.{w} ({x} : Set X) := by
  refine ⟨h.1, fun Z _ g H hH => ?_⟩
  let p : C(I, Z) := ⟨fun t => H (⟨x, rfl⟩, t), by fun_prop⟩
  obtain ⟨G, hG0, hGx⟩ := h.2 Z g p (hH ⟨x, rfl⟩)
  refine ⟨G, hG0, fun a t => ?_⟩
  obtain ⟨a, ha⟩ := a
  rw [mem_singleton_iff] at ha
  subst ha
  exact hGx t

/-- A closed HEP inclusion of a singleton is a point cofibration. -/
theorem PointHEP.of_isClosedHEP {x : X} (h : IsClosedHEP.{w} ({x} : Set X)) : PointHEP.{w} X x := by
  refine ⟨h.1, fun Z _ g H hH => ?_⟩
  let H' : C(({x} : Set X) × I, Z) := ⟨fun p => H p.2, by fun_prop⟩
  obtain ⟨G, hG0, hGx⟩ := h.2 Z g H' fun a => by
    obtain ⟨a, ha⟩ := a
    rw [mem_singleton_iff] at ha
    subst ha
    exact hH
  exact ⟨G, hG0, fun t => hGx ⟨x, rfl⟩ t⟩

/-- A well-pointed space (point cofibration for targets in its own universe) carries
regular NDR data for its basepoint. -/
theorem PointHEP.nonempty_ndr {X : Type u} [TopologicalSpace X] {x : X} (h : PointHEP.{u} X x) :
    Nonempty (NDRPair ({x} : Set X)) :=
  ndr_of_closed_hep h.isClosedHEP

/-- Regular NDR data for a point make it a point cofibration in every target universe. -/
theorem PointHEP.of_ndr {x : X} (D : NDRPair ({x} : Set X)) : PointHEP.{w} X x :=
  PointHEP.of_isClosedHEP D.isClosedHEP

end StableAdams.AlgebraicPermutativeCategories
