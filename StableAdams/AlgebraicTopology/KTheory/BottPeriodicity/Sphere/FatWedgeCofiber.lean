module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SplittingEquiv
public import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.WedgeRestriction
import Mathlib.RingTheory.WittVector.IsPoly
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.BottClassIntEquiv
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SuspendedMapSurjective
import StableAdams.AlgebraicTopology.KTheory.Wedge.SuspensionRestriction
import StableAdams.Topology.Sphere.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups

namespace StableAdams.SphereBottPeriodicity

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T35Space X]
  [LocallyCompactSpace X] [PreconnectedSpace X]

abbrev coneGroup (x : X) :=
  ReducedKZeroSpace (StableAdams.SphereKTheory.TopologicalMappingCone.Space (FatWedge.inclusion x bottNorth))
    (StableAdams.SphereKTheory.TopologicalMappingCone.apex (FatWedge.inclusion x bottNorth))

def coneRestriction (x : X) : coneGroup x →+ ReducedKZeroSpace (X × SphereTwo) (x, bottNorth) :=
  reducedRestriction (FatWedge.inclusion x bottNorth) (wedgePoint x bottNorth)

omit [LocallyCompactSpace X] [PreconnectedSpace X] in
theorem coneRestriction_injective (x : X) : Function.Injective (coneRestriction x) := by
  let : Nonempty (FatWedge.Space x bottNorth) := ⟨wedgePoint x bottNorth⟩
  exact reducedRestriction_injective_of_suspended_map_surjective
    (FatWedge.inclusion x bottNorth) (suspendedRestriction_surjective x bottNorth)
    (wedgePoint x bottNorth)

omit [LocallyCompactSpace X] [PreconnectedSpace X] in
theorem coneRestriction_wedge (x : X) (c : coneGroup x) :
    KZeroSpace.map (FatWedge.inclusion x bottNorth) (coneRestriction x c).1 = 0 := by
  have h := DFunLike.congr_fun
    (reducedAttach_comp_reducedRestriction (FatWedge.inclusion x bottNorth)
      (wedgePoint x bottNorth)) c
  exact congrArg Subtype.val h

omit [LocallyCompactSpace X] [PreconnectedSpace X] in
theorem coneRestriction_north (x : X) (c : coneGroup x) :
    KZeroSpace.map (northSlice X) (coneRestriction x c).1 = 0 := by
  have h := congrArg (KZeroSpace.map (firstAxis x bottNorth)) (coneRestriction_wedge x c)
  rw [map_zero] at h
  exact (DFunLike.congr_fun (KZeroSpace.map_comp (firstAxis x bottNorth)
    (FatWedge.inclusion x bottNorth)) _).trans h

omit [LocallyCompactSpace X] [PreconnectedSpace X] in
theorem coneRestriction_second (x : X) (c : coneGroup x) :
    KZeroSpace.map (bottSecondSlice x) (coneRestriction x c).1 = 0 := by
  have h := congrArg (KZeroSpace.map (secondAxis x bottNorth)) (coneRestriction_wedge x c)
  rw [map_zero] at h
  exact (DFunLike.congr_fun (KZeroSpace.map_comp (secondAxis x bottNorth)
    (FatWedge.inclusion x bottNorth)) _).trans h

def coneCoefficient (x : X) : coneGroup x →+ KZeroSpace X :=
  (AddMonoidHom.snd (KZeroSpace X) (KZeroSpace X)).comp
    ((StableAdams.BottProductSplitting.donorEquiv (X := X)).symm.toAddMonoidHom.comp
      (((ReducedKZeroSpace (X × SphereTwo) (x, bottNorth)).subtype).comp
        (coneRestriction x)))

omit [PreconnectedSpace X] in
theorem coneRestriction_bott (x : X) (c : coneGroup x) :
    (coneRestriction x c).1 = bottExternalTransform X (coneCoefficient x c) := by
  let e := StableAdams.BottProductSplitting.donorEquiv (X := X)
  have he : bottSplittingForward X (e.symm (coneRestriction x c).1) =
      (coneRestriction x c).1 := e.apply_symm_apply _
  have ha := congrArg (KZeroSpace.map (northSlice X)) he
  rw [northSlice_bottSplittingForward, coneRestriction_north] at ha
  rw [bottSplittingForward_apply, ha, map_zero, zero_add] at he
  exact he.symm

theorem coneCoefficient_reduced (x : X) (c : coneGroup x) :
    KZeroSpace.pointEval x (coneCoefficient x c) = 0 := by
  have h := coneRestriction_second x c
  rw [coneRestriction_bott, bottSecondSlice_bottExternalTransform] at h
  have hred : scalarKZeroEquivInt (KZeroSpace.pointEval x (coneCoefficient x c)) •
      bottReducedKZero bottNorth = 0 := Subtype.ext h
  have hz : scalarKZeroEquivInt (KZeroSpace.pointEval x (coneCoefficient x c)) = 0 :=
    bottReducedIntEquiv.injective (by
      simpa only [bottReducedIntEquiv_apply, map_zero] using hred)
  exact scalarKZeroEquivInt.injective (by simpa only [map_zero] using hz)

def coneReducedCoefficient (x : X) : coneGroup x →+ ReducedKZeroSpace X x where
  toFun c := ⟨coneCoefficient x c, coneCoefficient_reduced x c⟩
  map_zero' := Subtype.ext (map_zero (coneCoefficient x))
  map_add' a b := Subtype.ext (map_add (coneCoefficient x) a b)

theorem coneReducedCoefficient_bijective (x : X) :
    Function.Bijective (coneReducedCoefficient x) := by
  constructor
  · intro a b h
    apply coneRestriction_injective x
    apply Subtype.ext
    rw [coneRestriction_bott, coneRestriction_bott]
    exact congrArg (bottExternalTransform X) (congrArg Subtype.val h)
  · intro b
    obtain ⟨c, hc⟩ := externalProduct_cone_lift x bottNorth b (bottReducedKZero bottNorth)
    have hc' : (coneRestriction x c).1 = bottExternalTransform X b.1 :=
      congrArg Subtype.val hc
    refine ⟨c, Subtype.ext ?_⟩
    let e := StableAdams.BottProductSplitting.donorEquiv (X := X)
    have he : (coneRestriction x c).1 = e (0, b.1) := by
      change (coneRestriction x c).1 = bottSplittingForward X (0, b.1)
      simpa only [bottSplittingForward_apply, map_zero, zero_add] using hc'
    change (e.symm (coneRestriction x c).1).2 = b.1
    rw [he, AddEquiv.symm_apply_apply]

def reducedConeBott (x : X) : ReducedKZeroSpace X x ≃+ coneGroup x :=
  (AddEquiv.ofBijective (coneReducedCoefficient x) (coneReducedCoefficient_bijective x)).symm

end StableAdams.SphereBottPeriodicity
