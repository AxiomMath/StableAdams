module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# External multiplication by the literal Bott projection class

This is the forward Bott product on the actual finite-projection-cycle K₀
model. The parameter space may be any topological space. No inverse or Bott
periodicity is asserted here.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal

open KTheory

/-- First projection from a parameter space times the literal metric S². -/
def first (X : Type*) [TopologicalSpace X] : C(X × SphereTwo, X) :=
  ⟨Prod.fst, continuous_fst⟩

/-- Second projection from a parameter space times the literal metric S². -/
def second (X : Type*) [TopologicalSpace X] : C(X × SphereTwo, SphereTwo) :=
  ⟨Prod.snd, continuous_snd⟩

/-- The actual reduced Bott class pulled back from the second factor. -/
def bottFactor (X : Type*) [TopologicalSpace X] : KZeroSpace (X × SphereTwo) :=
  KZeroSpace.map (second X) (bottReducedKZero bottNorth).1

/-- Additive external multiplication by the actual pointed reduced Bott class.
Its value uses the projection-cycle Kronecker product, not a stipulated Bott
operation. -/
def bottExternalTransform (X : Type*) [TopologicalSpace X] :
    KZeroSpace X →+ KZeroSpace (X × SphereTwo) :=
  ((KZeroSpace.product (X × SphereTwo)).flip (bottFactor X)).comp
    (KZeroSpace.map (first X))

/-- The defining forward equation for external Bott multiplication. -/
theorem bottExternalTransform_apply {X : Type*} [TopologicalSpace X]
    (a : KZeroSpace X) :
    bottExternalTransform X a =
      KZeroSpace.product (X × SphereTwo)
        (KZeroSpace.map (first X) a)
        (KZeroSpace.map (second X) (bottReducedKZero bottNorth).1) := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
