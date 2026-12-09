module

import all TauCeti.Topology.Homotopy.Extension.Ball

import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.Topology.Sphere.Hemisphere.Equator
public import TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual S² equator is a cofibration in its upper hemisphere

The checked hemisphere disk chart carries the literal unit circle boundary
exactly to the equator. Tau Ceti's closed-ball cofibration theorem then
extends a nullhomotopy of a map on the equator to a map of the upper
hemisphere. The target can be the finite unitary matrix space.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ProductDiskCharacteristic
open StableAdams.SphereKTheory.ProductDiskCharacteristicPair
open Metric
open StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere

/-- The equator regarded as a subset of the closed upper hemisphere. -/
def upperEquatorSet : Set Upper :=
  {y | y.1 ∈ targetEquator 2 (by norm_num)}

/-- The chosen upper disk chart carries exactly its literal unit-sphere
boundary onto the actual equator. -/
theorem upperDiskBoundary_iff (x : DiskTwo) :
    x ∈ sphereInDisk 2 ↔ upperDiskHomeomorph x ∈ upperEquatorSet := by
  unfold upperDiskHomeomorph upperEquatorSet
  exact rightProjection_upper_boundary_iff 2 (by norm_num) _ x

/-- The equator subset is precisely the image of the disk boundary. -/
theorem upperDiskBoundary_image :
    upperDiskHomeomorph '' (sphereInDisk 2) = upperEquatorSet := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (upperDiskBoundary_iff x).mp hx
  · intro hy
    refine ⟨upperDiskHomeomorph.symm y, ?_, ?_⟩
    · exact (upperDiskBoundary_iff _).mpr (by simpa using hy)
    · exact upperDiskHomeomorph.apply_symm_apply y

/-- The equator is a closed subset of its upper hemisphere. -/
theorem isClosed_upperEquatorSet : IsClosed upperEquatorSet := by
  rw [← upperDiskBoundary_image]
  exact upperDiskHomeomorph.isClosedMap _
    (isClosed_sphere.preimage continuous_subtype_val)

/-- The equator has the homotopy extension property in the upper hemisphere. -/
theorem upperEquator_hasHomotopyExtensionProperty :
    TauCeti.HasHomotopyExtensionProperty upperEquatorSet := by
  rw [← upperDiskBoundary_image]
  exact TauCeti.HasHomotopyExtensionProperty.image
    (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall (E := E 2))
    upperDiskHomeomorph

/-- The equator subtype and the corresponding upper-hemisphere boundary
subtype are the same points with two different subtype presentations. -/
def equatorUpperHomeomorph : Equator ≃ₜ upperEquatorSet where
  toFun y := ⟨equatorToUpper y, y.2⟩
  invFun u := ⟨u.1.1, u.2⟩
  left_inv y := by apply Subtype.ext; rfl
  right_inv u := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact equatorToUpper.continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

/-- A nullhomotopic map from the actual equator extends over the literal
upper hemisphere. This is the unitary correction used in clutching recovery. -/
theorem exists_upperExtension_of_nullhomotopic
    {Y : Type*} [TopologicalSpace Y]
    (y₀ : Y) (f : C(Equator, Y))
    (H : (ContinuousMap.const Equator y₀).Homotopy f) :
    ∃ g : C(Upper, Y), ∀ z : Equator, g (equatorToUpper z) = f z := by
  let hBoundary : C(unitInterval × upperEquatorSet, Y) :=
    H.toContinuousMap.comp
      ⟨fun ta => (ta.1, equatorUpperHomeomorph.symm ta.2),
        continuous_fst.prodMk
          (equatorUpperHomeomorph.symm.continuous.comp continuous_snd)⟩
  have hzero : ∀ a : upperEquatorSet,
      hBoundary (0, a) = (ContinuousMap.const Upper y₀) a := by
    intro a
    change H (0, equatorUpperHomeomorph.symm a) = y₀
    exact H.map_zero_left _
  obtain ⟨G, _, hG⟩ :=
    upperEquator_hasHomotopyExtensionProperty.exists_extension_of_isClosed
      isClosed_upperEquatorSet (ContinuousMap.const Upper y₀) hBoundary hzero
  let g : C(Upper, Y) :=
    ⟨fun u => G (1, u),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ?_⟩
  intro z
  have hz := hG 1 (equatorUpperHomeomorph z)
  change G (1, equatorToUpper z) =
    H (1, equatorUpperHomeomorph.symm (equatorUpperHomeomorph z)) at hz
  rw [equatorUpperHomeomorph.symm_apply_apply] at hz
  exact hz.trans (H.map_one_left z)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
