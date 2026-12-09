module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ProjectionFamilyTensor
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Space.TrivialLineClass
import StableAdams.AlgebraicTopology.KTheory.K0.Product.PullbackRingHom
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Finite projection formula for actual external Bott multiplication

The pointed Bott factor is the literal Bott line minus the K₀ unit. The
actual external product of a finite projection family is therefore the
Kronecker tensor of its first-factor pullback with the Bott line, minus
its first-factor pullback. This is an algebraic prerequisite for a family
clutching comparison; it supplies no inverse law by itself.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal

open KTheory

private theorem bottReduced_val_eq_projection_sub_one :
    (bottReducedKZero bottNorth).1 =
      bottProjection.toKZero - (1 : KZeroSpace SphereTwo) := by
  have h : (bottReducedKZero bottNorth).1 =
      bottKZero - KZero.unitClass C(SphereTwo, ℂ) := by
    change bottKZero - KZeroSpace.constant SphereTwo
      (KZeroSpace.pointEval bottNorth bottKZero) = _
    rw [pointEval_bottKZero_north, constant_unitClass_eq_trivialLine,
      trivialLine_toKZero_eq_unit_general]
  exact h

/-- The actual external Bott transform is multiplication by the pulled
Bott line, followed by subtraction of the first-factor pullback. -/
theorem bottExternalTransform_eq_product_sub_pullback
    (X : Type*) [TopologicalSpace X] (a : KZeroSpace X) :
    bottExternalTransform X a =
      KZeroSpace.product (X × SphereTwo)
        (KZeroSpace.map (first X) a)
        (KZeroSpace.map (second X) bottProjection.toKZero) -
      KZeroSpace.map (first X) a := by
  have hfactor : KZeroSpace.map (second X) (bottReducedKZero bottNorth).1 =
      KZeroSpace.map (second X) bottProjection.toKZero - 1 := by
    change KZeroSpace.ringMap (second X) (bottReducedKZero bottNorth).1 =
      KZeroSpace.ringMap (second X) bottProjection.toKZero - 1
    rw [bottReduced_val_eq_projection_sub_one, map_sub, map_one]
  rw [bottExternalTransform_apply, hfactor]
  calc
    KZeroSpace.product (X × SphereTwo)
        (KZeroSpace.map (first X) a)
        (KZeroSpace.map (second X) bottProjection.toKZero - 1) =
      KZeroSpace.product (X × SphereTwo)
          (KZeroSpace.map (first X) a)
          (KZeroSpace.map (second X) bottProjection.toKZero) -
        KZeroSpace.product (X × SphereTwo)
          (KZeroSpace.map (first X) a) 1 := by
      exact map_sub (KZeroSpace.product (X × SphereTwo)
        (KZeroSpace.map (first X) a)) _ _
    _ = _ := by
      have hunit : KZeroSpace.product (X × SphereTwo)
          (KZeroSpace.map (first X) a) 1 = KZeroSpace.map (first X) a :=
        KZeroSpace.product_unitClass_right (X × SphereTwo) (KZeroSpace.map (first X) a)
      rw [hunit]

/-- For an actual finite projection family, the external Bott product is
a concrete difference of two projection-cycle classes on `X × SphereTwo`. -/
theorem bottExternalTransform_projection
    (X : Type*) [TopologicalSpace X] {n : ℕ}
    (P : ProjectionFamily X (Fin n)) :
    bottExternalTransform X P.toKZero =
      ((P.pullback (first X)).tensor
        (bottProjection.pullback (second X))).toKZero -
      (P.pullback (first X)).toKZero := by
  rw [bottExternalTransform_eq_product_sub_pullback]
  simp only [ProjectionFamily.toKZero_tensor,
    ProjectionFamily.toKZero_pullback]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
