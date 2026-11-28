module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Equality in projection-cycle K₀ has a common projection summand

The Grothendieck group identifies two monoid classes precisely when adding
one common monoid class makes them equal. For projection cycles, equality in
the monoid is rectangular Murray–von Neumann equivalence. This file joins
those two algebraic facts without claiming cancellation of the common
projection. Cancellation is the missing topological step in detecting the
reduced Bott class.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {A : Type*} [NonUnitalSemiring A] [StarRing A]

/-- Two projection cycles have equal K₀ classes precisely when a common
projection cycle makes them rectangularly equivalent. -/
theorem KZero.mk_eq_iff_exists_rectMvN (x y : Cycle A) :
    KZero.mk x = KZero.mk y ↔
      ∃ z : Cycle A, Cycle.RectMvN (x + z) (y + z) := by
  constructor
  · intro h
    have h' :
        (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (VMonoid A))) (VMonoid.mk x) =
          (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (VMonoid A)))
            (VMonoid.mk y) := h
    obtain ⟨c, hc⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (VMonoid A))).exists_of_eq h'
    obtain ⟨z, hz⟩ := Quotient.exists_rep (c : VMonoid A)
    change VMonoid.mk z = (c : VMonoid A) at hz
    rw [← hz] at hc
    have hq : VMonoid.mk (x + z) = VMonoid.mk (y + z) := by
      calc
        VMonoid.mk (x + z) = VMonoid.mk z + VMonoid.mk x := by
          rw [VMonoid.mk_add, add_comm]
        _ = VMonoid.mk z + VMonoid.mk y := hc
        _ = VMonoid.mk (y + z) := by rw [VMonoid.mk_add, add_comm]
    exact ⟨z, Cycle.RectMvN.of_rel (Quotient.exact hq)⟩
  · rintro ⟨z, hz⟩
    have hq : VMonoid.mk (x + z) = VMonoid.mk (y + z) :=
      VMonoid.mk_eq_mk_of_rel (Cycle.rel_of_rectMvN hz)
    rw [VMonoid.mk_add, VMonoid.mk_add] at hq
    have hk := congrArg (fun t : VMonoid A =>
      Algebra.GrothendieckAddGroup.of t) hq
    simp only [map_add] at hk
    change KZero.mk x + KZero.mk z = KZero.mk y + KZero.mk z at hk
    exact add_right_cancel hk

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
