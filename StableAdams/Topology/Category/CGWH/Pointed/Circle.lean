module

public import StableAdams.Topology.Category.CGWH.Pointed.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# The native circle and the comparison with the project's `CGWH` conventions

* `circle`: the native circle `C_t = I/∂I` (the unit interval, lifted to universe `u`, with the
  closed boundary `{0, 1}` collapsed), a pointed CGWH space based at the class of `∂I`.
* `kProdCGWH A B`: the project's k-ified product `KSpace (A × B)` as an object of `CGWH`; it is the
  compact-test `A ×ₖ B` by the identity homeomorphism `kifyHomeomorphKSpace`.
* `smashQuotientCGWH A B : kProdCGWH A B ⟶ forget.obj (A ⊗ B)`: the smash quotient map as an
  actual `CGWH` morphism; it is a quotient map.
-/

open CategoryTheory Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification.PtCGWH

/-! ### The native circle `C_t = I/∂I` -/

/-- The unit interval in universe `u`. -/
abbrev IU : Type u := ULift.{u} unitInterval

/-- The boundary `∂I = {0, 1}`. -/
def boundary : Set IU.{u} := {x | x.down = 0 ∨ x.down = 1}

theorem isClosed_boundary : IsClosed boundary.{u} :=
  (isClosed_singleton.preimage continuous_uliftDown).union
    (isClosed_singleton.preimage continuous_uliftDown)

instance : IsGeneratedBy tests.{u} IU.{u} := isGeneratedBy_of_locallyCompact _

/-- `I/∂I`. -/
abbrev CircleT : Type u := Collapse boundary.{u}

instance : UCompactlyGeneratedSpace.{u} CircleT.{u} := ucg_collapse

/-- **The native circle** `C_t = I/∂I`, based at the class of `∂I`. -/
def circle : PtCGWH.{u} :=
  of CircleT.{u} (isWeakHausdorff_collapse isWeakHausdorff_of_t2 isClosed_boundary)
    (Quot.mk _ (ULift.up 0))

/-- The quotient map `I → C_t`. -/
def circleMk : C(IU.{u}, circle.{u}) := ⟨Quot.mk _, continuous_quot_mk⟩

theorem circleMk_zero : circleMk.{u} (ULift.up 0) = circle.pt := rfl

theorem circleMk_one : circleMk.{u} (ULift.up 1) = circle.pt :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

theorem circleMk_eq_iff {s t : IU.{u}} :
    circleMk s = circleMk t ↔ s = t ∨ (s ∈ boundary ∧ t ∈ boundary) :=
  collapse_mk_eq_iff

/-! ### Comparison with `CGWH` -/

end StableAdams.SectionedFibrationClassification.PtCGWH
