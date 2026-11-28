module

public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.SuspensionTime
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.EuclideanPairMap

import all TauCeti.Topology.Category.TopPair
public import StableAdams.Topology.Sphere.TopCat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The exact Hopf characteristic map on two hemisphere pairs

The characteristic map sends the two literal product-disk boundary faces
into the corresponding two suspension hemispheres inside the exact cone
base. This gives genuine maps of topological pairs, ready for relative
cohomology. No degree or cup evaluation is asserted here.
-/

noncomputable section

open CategoryTheory

namespace StableAdams.SphereKTheory.HopfExactHemispherePairs

open StableAdams.SphereKTheory.ProductDiskCharacteristic

private abbrev f (d : ℕ) (hd : 1 < d) (μ : C(S d × S d, S d)) :=
  StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap d hd μ

/-- The first literal face of the product of two closed disks. -/
def leftDiskFace (d : ℕ) : Set (D d × D d) :=
  {p | (p.1 : E d) ∈ S d}

/-- The second literal face of the product of two closed disks. -/
def rightDiskFace (d : ℕ) : Set (D d × D d) :=
  {p | (p.2 : E d) ∈ S d}

/-- The lower suspension hemisphere in the exact Euclidean target sphere. -/
def lowerTargetHemisphere (d : ℕ) (hd : 1 < d) :
    Set (StableAdams.SphereKTheory.SphereCohomology.Sphere d) :=
  {y | ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd).symm y) :
      unitInterval) : ℝ) ≤ 1 / 2}

/-- The upper suspension hemisphere in the exact Euclidean target sphere. -/
def upperTargetHemisphere (d : ℕ) (hd : 1 < d) :
    Set (StableAdams.SphereKTheory.SphereCohomology.Sphere d) :=
  {y | 1 / 2 ≤ ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
    ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd).symm y) :
      unitInterval) : ℝ)}

/-- The lower target hemisphere included in the exact Hopf cone base. -/
def lowerConeBase (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    Set (StableAdams.SphereKTheory.TopologicalMappingCone.Space (f d hd μ)) :=
  Set.image (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))
    (lowerTargetHemisphere d hd)

/-- The upper target hemisphere included in the exact Hopf cone base. -/
def upperConeBase (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    Set (StableAdams.SphereKTheory.TopologicalMappingCone.Space (f d hd μ)) :=
  Set.image (StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ))
    (upperTargetHemisphere d hd)

/-- The ambient exact-sphere Hopf characteristic map. -/
def exactCharacteristicAmbient (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) :
    TopCat.of (D d × D d) ⟶
      TopCat.of (StableAdams.SphereKTheory.TopologicalMappingCone.Space (f d hd μ)) :=
  TopPair.Hom.fst (StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactCharacteristicPairMap d hd μ)

/-- On the literal boundary, the exact characteristic map is the exact-cone
base inclusion of the transported suspension Hopf attaching value. -/
theorem exactCharacteristicAmbient_boundary (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (b : B d) :
    exactCharacteristicAmbient d hd μ
      (StableAdams.SphereKTheory.ProductDiskCharacteristic.boundaryEmbedding d b) =
    StableAdams.SphereKTheory.TopologicalMappingCone.base (f d hd μ)
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
        (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b)) := by
  change TopPair.Hom.fst (StableAdams.SphereKTheory.HopfExactCharacteristicPair.joinToExactConePairMap
    d hd μ) (StableAdams.SphereKTheory.ProductDiskCharacteristic.characteristicMap
      d (by omega) μ (StableAdams.SphereKTheory.ProductDiskCharacteristic.boundaryEmbedding d b)) = _
  rw [StableAdams.SphereKTheory.ProductDiskCharacteristic.characteristicMap_boundary]
  change StableAdams.SphereKTheory.TopologicalMappingCone.map
    (StableAdams.SphereKTheory.ProductDiskCharacteristic.joinHopfMap d μ) (f d hd μ)
    (TopologicalJoin.homeomorphMap
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.sourceHomeomorph d hd))
    (TopologicalJoin.homeomorphMap
      (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd))
    (StableAdams.SphereKTheory.HopfExactCharacteristicPair.exactJoinHopfMap_square d hd μ)
    (StableAdams.SphereKTheory.TopologicalMappingCone.base
      (StableAdams.SphereKTheory.ProductDiskCharacteristic.joinHopfMap d μ)
      (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b)) = _
  rfl


/-- The first product-disk face maps into the lower suspension
hemisphere of the exact Hopf cone base. -/
theorem exactCharacteristicAmbient_leftFace (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (p : D d × D d)
    (hp : p ∈ leftDiskFace d) :
    exactCharacteristicAmbient d hd μ p ∈ lowerConeBase d hd μ := by
  let b : B d := ⟨((p.1 : E d), (p.2 : E d)),
    Or.inl ⟨hp, p.2.property⟩⟩
  have hemb : boundaryEmbedding d b = p := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  let z : TopologicalJoin (S d) (S d) :=
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm b
  have hzb : StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega) z = b := by
    simp [z]
  have hbface : b ∈ StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.leftFace d :=
    ⟨hp, p.2.property⟩
  have hzface : z ∈ StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.lowerJoinHalf d :=
    (StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.lowerJoinHalf_iff_leftFace d
      (by omega) z).mpr (by simpa only [hzb] using hbface)
  have htime :
      ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) :
          unitInterval) : ℝ) ≤ 1 / 2 := by
    have heq : StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) =
        StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime z := by
      change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (TopologicalJoin.toSuspension μ z) =
          StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime z
      exact StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_toSuspension μ z
    rw [heq]
    exact hzface
  have hy : StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
      (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) ∈
      lowerTargetHemisphere d hd := by
    simpa only [lowerTargetHemisphere, Set.mem_ofPred_eq,
      Homeomorph.symm_apply_apply] using htime
  rw [← hemb, exactCharacteristicAmbient_boundary]
  exact ⟨_, hy, rfl⟩

/-- The second product-disk face maps into the upper suspension
hemisphere of the exact Hopf cone base. -/
theorem exactCharacteristicAmbient_rightFace (d : ℕ) (hd : 1 < d)
    (μ : C(S d × S d, S d)) (p : D d × D d)
    (hp : p ∈ rightDiskFace d) :
    exactCharacteristicAmbient d hd μ p ∈ upperConeBase d hd μ := by
  let b : B d := ⟨((p.1 : E d), (p.2 : E d)),
    Or.inr ⟨p.1.property, hp⟩⟩
  have hemb : boundaryEmbedding d b = p := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  let z : TopologicalJoin (S d) (S d) :=
    (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega)).symm b
  have hzb : StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.joinBoundary d (by omega) z = b := by
    simp [z]
  have hbface : b ∈ StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.rightFace d :=
    ⟨p.1.property, hp⟩
  have hzface : z ∈ StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.upperJoinHalf d :=
    (StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.upperJoinHalf_iff_rightFace d
      (by omega) z).mpr (by simpa only [hzb] using hbface)
  have htime :
      1 / 2 ≤ ((StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) :
          unitInterval) : ℝ) := by
    have heq : StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) =
        StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime z := by
      change StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime
        (TopologicalJoin.toSuspension μ z) =
          StableAdams.SphereKTheory.HopfJoinHalfFaceHomeomorph.joinTime z
      exact StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime_toSuspension μ z
    rw [heq]
    exact hzface
  have hy : StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph d hd
      (StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap.boundaryHopfMap d (by omega) μ b) ∈
      upperTargetHemisphere d hd := by
    simpa only [upperTargetHemisphere, Set.mem_ofPred_eq,
      Homeomorph.symm_apply_apply] using htime
  rw [← hemb, exactCharacteristicAmbient_boundary]
  exact ⟨_, hy, rfl⟩

end StableAdams.SphereKTheory.HopfExactHemispherePairs
