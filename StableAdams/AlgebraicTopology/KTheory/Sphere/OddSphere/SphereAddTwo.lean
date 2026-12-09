module

public import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.SmashTwoSphere
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SphereWedgeHEP
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ConeQuotientEquiv
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.WedgeRestriction
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SuspendedMapSurjective
import StableAdams.AlgebraicTopology.KTheory.Wedge.SuspensionRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A genuine two-dimensional Bott step for odd-sphere K₀ vanishing

The suspended fat-wedge restriction is split surjective for arbitrary
Hausdorff factors. Puppe exactness therefore injects the cofiber K₀ group
into product K₀. The separate wedge calculation shows that product K₀ is
detected by its axes when the first sphere's reduced group is zero and the
actual forward Bott map is onto. The stereographic quotient comparison then
yields the literal sphere two dimensions higher.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPowerGeometry
open StableAdams.SphereKTheory.TopologicalMappingCone

/-- The actual two-axis fat-wedge inclusion in a literal sphere times S². -/
def sphereBottWedgeInclusion (d : ℕ) (a : Sphere d) :
    C(FatWedge.Space a bottNorth, Sphere d × SphereTwo) :=
  FatWedge.inclusion a bottNorth

private instance sphereBottWedgeNonempty (d : ℕ) (a : Sphere d) :
    Nonempty (FatWedge.Space a bottNorth) :=
  ⟨wedgePoint a bottNorth⟩

/-- The reduced cofiber restriction for the sphere/Bott fat wedge is
injective because the actual suspended two-axis restriction is onto. -/
theorem sphereBottWedgeConeBaseRestriction_injective
    (d : ℕ) (a : Sphere d) :
    Function.Injective
      (reducedRestriction (sphereBottWedgeInclusion d a)
        (wedgePoint a bottNorth)) :=
  reducedRestriction_injective_of_suspended_map_surjective
    (sphereBottWedgeInclusion d a)
    (suspendedRestriction_surjective a bottNorth)
    (wedgePoint a bottNorth)

/-- The actual cofiber K₀ group is the canonically pointed reduced group of
the literal Euclidean sphere two dimensions higher. -/
def sphereBottConeSphereReducedKZeroEquiv
    (d : ℕ) (hd : 0 < d) (a : Sphere d) :
    ReducedKZeroSpace (Space (sphereBottWedgeInclusion d a))
        (apex (sphereBottWedgeInclusion d a)) ≃+
      ReducedKZeroSpace (Sphere (d + 2)) (spherePoint (d + 2)) :=
  (cofiberQuotientReducedKZeroEquiv (FatWedge.Space a bottNorth)
    (FatWedge.isClosed_space a bottNorth)
    ⟨(a, bottNorth), Or.inl rfl⟩
    (sphereBottFatWedge_hep d hd a)).trans
      (sphereBottSmashReducedKZeroEquiv d a)

/-- Injectivity of ordinary K₀ restriction to the two-axis wedge kills
all reduced cofiber classes for that wedge. -/
theorem sphereBottWedgeCone_zero_of_restriction_injective
    (d : ℕ) (a : Sphere d)
    (hinj : Function.Injective
      (KZeroSpace.map (sphereBottWedgeInclusion d a)))
    (c : ReducedKZeroSpace (Space (sphereBottWedgeInclusion d a))
      (apex (sphereBottWedgeInclusion d a))) : c = 0 := by
  let x := wedgePoint a bottNorth
  have hredinj : Function.Injective
      (reducedAttach (sphereBottWedgeInclusion d a) x) := by
    intro u v huv
    apply Subtype.ext
    exact hinj (congrArg Subtype.val huv)
  have hzero : reducedAttach (sphereBottWedgeInclusion d a) x
      (reducedRestriction (sphereBottWedgeInclusion d a) x c) = 0 := by
    have h := DFunLike.congr_fun
      (reducedAttach_comp_reducedRestriction (sphereBottWedgeInclusion d a) x) c
    simpa using h
  have hr : reducedRestriction (sphereBottWedgeInclusion d a) x c = 0 :=
    hredinj (by simpa using hzero)
  apply sphereBottWedgeConeBaseRestriction_injective d a
  simpa only [map_zero] using hr

/-- The exact two-dimensional Bott step for vanishing of genuine reduced
finite-projection K₀ on literal spheres. Every nontrivial premise is explicit. -/
theorem reducedKZero_sphere_add_two_zero_of_forward_surjective
    (d : ℕ) (hd : 0 < d) (a : Sphere d)
    (hzero : ∀ z : ReducedKZeroSpace (Sphere d) a, z = 0)
    (hsurj : Function.Surjective (bottSplittingForward (Sphere d))) :
    ∀ z : ReducedKZeroSpace (Sphere (d + 2)) (spherePoint (d + 2)), z = 0 := by
  intro z
  let e := sphereBottConeSphereReducedKZeroEquiv d hd a
  have hzinj : Function.Injective
      (KZeroSpace.map (sphereBottWedgeInclusion d a)) :=
    bottWedgeRestriction_injective_of_forward_surjective a hzero hsurj
  have hz : e.symm z = 0 :=
    sphereBottWedgeCone_zero_of_restriction_injective d a hzinj (e.symm z)
  have h := congrArg e hz
  simpa only [e, e.apply_symm_apply, map_zero] using h

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
