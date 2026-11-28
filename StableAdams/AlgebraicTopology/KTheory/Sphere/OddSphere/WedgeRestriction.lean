module

public import StableAdams.AlgebraicTopology.KTheory.Wedge.ExternalProduct
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.K0.Point.EquivInt
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.BottClassIntEquiv
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ConstantUnitClass
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Detecting finite-projection classes on a sphere-by-Bott fat wedge

When reduced K₀ of the first factor vanishes, point evaluation detects its
entire K₀ group. A surjective actual Bott splitting on the product then
makes restriction to the two-axis fat wedge injective. This is the uniform
form of the checked literal `S¹ × S²` argument.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal

variable {X : Type} [TopologicalSpace X] (x : X)

/-- Vanishing of the pointed reduced group makes point evaluation injective
on the genuine finite-projection K₀ group of the first factor. -/
theorem pointEval_injective_of_reduced_zero
    (hzero : ∀ a : ReducedKZeroSpace X x, a = 0) :
    Function.Injective (KZeroSpace.pointEval x) := by
  intro a b hab
  have hmem : a - b ∈ ReducedKZeroSpace X x := by
    change KZeroSpace.pointEval x (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hz := hzero (⟨a - b, hmem⟩ : ReducedKZeroSpace X x)
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

/-- The complementary product slice through the selected point of `X`. -/
def bottSecondSlice : C(SphereTwo, X × SphereTwo) :=
  ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩

private theorem bottSecondSlice_first :
    (first X).comp (bottSecondSlice x) =
      ContinuousMap.const SphereTwo x := by
  ext y
  rfl

private theorem bottSecondSlice_second :
    (second X).comp (bottSecondSlice x) =
      ContinuousMap.id SphereTwo := by
  ext y
  rfl

/-- The complementary slice reads the scalar rank of the second Bott
coefficient as an integer multiple of the genuine S² projection class. -/
theorem bottSecondSlice_bottExternalTransform (b : KZeroSpace X) :
    KZeroSpace.map (bottSecondSlice x) (bottExternalTransform X b) =
      scalarKZeroEquivInt (KZeroSpace.pointEval x b) •
        (bottReducedKZero bottNorth).1 := by
  have hfirst : KZeroSpace.map (bottSecondSlice x)
      (KZeroSpace.map (first X) b) =
        KZeroSpace.constant SphereTwo (KZeroSpace.pointEval x b) := by
    calc
      _ = KZeroSpace.map ((first X).comp (bottSecondSlice x)) b :=
        (DFunLike.congr_fun (KZeroSpace.map_comp (bottSecondSlice x)
          (first X)) b).symm
      _ = KZeroSpace.map (ContinuousMap.const SphereTwo x) b := by
        rw [bottSecondSlice_first]
      _ = KZeroSpace.constant SphereTwo (KZeroSpace.pointEval x b) :=
        DFunLike.congr_fun (KZeroSpace.map_const x) b
  have hsecond : KZeroSpace.map (bottSecondSlice x)
      (KZeroSpace.map (second X) (bottReducedKZero bottNorth).1) =
        (bottReducedKZero bottNorth).1 := by
    calc
      _ = KZeroSpace.map ((second X).comp (bottSecondSlice x))
          (bottReducedKZero bottNorth).1 :=
        (DFunLike.congr_fun (KZeroSpace.map_comp (bottSecondSlice x)
          (second X)) (bottReducedKZero bottNorth).1).symm
      _ = KZeroSpace.map (ContinuousMap.id SphereTwo)
          (bottReducedKZero bottNorth).1 := by
        rw [bottSecondSlice_second]
      _ = (bottReducedKZero bottNorth).1 :=
        DFunLike.congr_fun (KZeroSpace.map_id SphereTwo) _
  calc
    KZeroSpace.map (bottSecondSlice x) (bottExternalTransform X b) =
        KZeroSpace.product SphereTwo
          (KZeroSpace.constant SphereTwo (KZeroSpace.pointEval x b))
          (bottReducedKZero bottNorth).1 := by
            rw [bottExternalTransform_apply, KZeroSpace.map_product,
              hfirst, hsecond]
    _ = scalarKZeroEquivInt (KZeroSpace.pointEval x b) •
          (bottReducedKZero bottNorth).1 := by
      conv_lhs =>
        rw [scalarKZero_eq_rank_zsmul_unit (KZeroSpace.pointEval x b)]
      rw [map_zsmul, constant_unitClass_general]
      change (scalarKZeroEquivInt (KZeroSpace.pointEval x b) •
        (1 : KZeroSpace SphereTwo)) * (bottReducedKZero bottNorth).1 = _
      simp

private theorem bottFirstAxis_restriction (a : KZeroSpace (X × SphereTwo)) :
    KZeroSpace.map (firstAxis x bottNorth)
      (KZeroSpace.map (FatWedge.inclusion x bottNorth) a) =
        KZeroSpace.map (northSlice X) a := by
  calc
    _ = KZeroSpace.map ((FatWedge.inclusion x bottNorth).comp
          (firstAxis x bottNorth)) a :=
      (DFunLike.congr_fun (KZeroSpace.map_comp
        (firstAxis x bottNorth) (FatWedge.inclusion x bottNorth)) a).symm
    _ = KZeroSpace.map (northSlice X) a := rfl

private theorem bottSecondAxis_restriction (a : KZeroSpace (X × SphereTwo)) :
    KZeroSpace.map (secondAxis x bottNorth)
      (KZeroSpace.map (FatWedge.inclusion x bottNorth) a) =
        KZeroSpace.map (bottSecondSlice x) a := by
  calc
    _ = KZeroSpace.map ((FatWedge.inclusion x bottNorth).comp
          (secondAxis x bottNorth)) a :=
      (DFunLike.congr_fun (KZeroSpace.map_comp
        (secondAxis x bottNorth) (FatWedge.inclusion x bottNorth)) a).symm
    _ = KZeroSpace.map (bottSecondSlice x) a := rfl

/-- If the actual Bott splitting is onto, and reduced K₀ of the first
factor is zero, then the full product class is detected on the two-axis
fat wedge. -/
theorem bottWedgeRestriction_injective_of_forward_surjective
    (hzero : ∀ a : ReducedKZeroSpace X x, a = 0)
    (hsurj : Function.Surjective (bottSplittingForward X)) :
    Function.Injective (KZeroSpace.map (FatWedge.inclusion x bottNorth)) := by
  intro u v huv
  let w := u - v
  have hw : KZeroSpace.map (FatWedge.inclusion x bottNorth) w = 0 := by
    dsimp [w]
    rw [map_sub, huv, sub_self]
  obtain ⟨ab, hab⟩ := hsurj w
  rcases ab with ⟨a, b⟩
  have ha : a = 0 := by
    have h := congrArg (KZeroSpace.map (firstAxis x bottNorth)) hw
    rw [map_zero, bottFirstAxis_restriction, ← hab,
      northSlice_bottSplittingForward] at h
    exact h
  have hs : KZeroSpace.map (bottSecondSlice x) w = 0 := by
    have h := congrArg (KZeroSpace.map (secondAxis x bottNorth)) hw
    rw [map_zero, bottSecondAxis_restriction] at h
    exact h
  rw [← hab, bottSplittingForward_apply, ha, map_zero, zero_add,
    bottSecondSlice_bottExternalTransform] at hs
  have hred : scalarKZeroEquivInt (KZeroSpace.pointEval x b) •
      bottReducedKZero bottNorth = 0 := by
    apply Subtype.ext
    exact hs
  have hk : scalarKZeroEquivInt (KZeroSpace.pointEval x b) = 0 :=
    bottReducedIntEquiv.injective (by
      simpa only [bottReducedIntEquiv_apply, map_zero] using hred)
  have hpoint : KZeroSpace.pointEval x b = 0 :=
    scalarKZeroEquivInt.injective (by simpa only [map_zero] using hk)
  have hb : b = 0 := pointEval_injective_of_reduced_zero x hzero (by
    simpa only [map_zero] using hpoint)
  have hwzero : w = 0 := by
    rw [← hab, bottSplittingForward_apply, ha, hb]
    simp
  exact sub_eq_zero.mp hwzero

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
