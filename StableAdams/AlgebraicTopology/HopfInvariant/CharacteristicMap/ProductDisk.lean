module

public import StableAdams.Topology.Sphere.ConeDisk
public import StableAdams.Topology.Homotopy.MappingCone.CharacteristicMap
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.BoundaryHopfMap
public import StableAdams.Topology.Homotopy.Join.MapHomeomorph

@[expose] public section

/-!
# A product-disk characteristic map for the genuine Hopf mapping cone

The literal boundary `(S_d × D_d) ∪ (D_d × S_d)` is the unit sphere of the
max-norm product.  Its cone is the product disk `D_d × D_d`.  The resulting
characteristic map into the actual quotient Hopf mapping cone restricts on
the boundary to the checked Hopf attaching map.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ProductDiskCharacteristic

open StableAdams.SphereKTheory.ProductDiskBoundaryHopfMap

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S (d : ℕ) : Set (E d) := Metric.sphere (0 : E d) 1
abbrev D (d : ℕ) : Set (E d) := Metric.closedBall (0 : E d) 1
abbrev B (d : ℕ) : Set (E d × E d) := boundary d

/-- The literal product-disk boundary is the max-norm unit sphere. -/
def boundarySphereHomeomorph (d : ℕ) :
    B d ≃ₜ Metric.sphere (0 : E d × E d) 1 :=
  Homeomorph.setCongr
    (StableAdams.SphereKTheory.JoinProductDiskBoundary.productDiskBoundary_eq_sphere
      (E := E d) (F := E d))

@[simp] theorem boundarySphereHomeomorph_coe (d : ℕ) (b : B d) :
    ((boundarySphereHomeomorph d b : Metric.sphere (0 : E d × E d) 1) : E d × E d) =
      (b : E d × E d) := rfl

/-- A max-norm product ball is literally a product of the two closed disks. -/
def productBallHomeomorph (d : ℕ) :
    Metric.closedBall (0 : E d × E d) 1 ≃ₜ D d × D d :=
  (Homeomorph.setCongr
    (closedBall_prod_same (0 : E d) (0 : E d) (1 : ℝ)).symm).trans
      (Homeomorph.Set.prod (D d) (D d))

@[simp] theorem productBallHomeomorph_fst (d : ℕ)
    (p : Metric.closedBall (0 : E d × E d) 1) :
    ((productBallHomeomorph d p).1 : E d) = (p : E d × E d).1 := rfl

@[simp] theorem productBallHomeomorph_snd (d : ℕ)
    (p : Metric.closedBall (0 : E d × E d) 1) :
    ((productBallHomeomorph d p).2 : E d) = (p : E d × E d).2 := rfl

/-- The cone on the literal boundary is homeomorphic to the literal product
of closed disks.  Its time-zero boundary is included in the product disk. -/
def coneProductDiskHomeomorph (d : ℕ) (hd : 0 < d) :
    TopologicalJoin (B d) PUnit.{1} ≃ₜ D d × D d := by
  letI : Nonempty (S d) := TopologicalJoin.euclidean_unitSphere_nonempty d hd
  let x : S d := Classical.choice inferInstance
  letI : Nonempty (Metric.sphere (0 : E d × E d) 1) :=
    ⟨boundarySphereHomeomorph d (corner d x x)⟩
  exact (TopologicalJoin.mapHomeomorph (boundarySphereHomeomorph d)
    (Homeomorph.refl PUnit.{1})).trans
      ((StableAdams.SphereKTheory.ConeDiskGeometry.coneDiskHomeomorph (E := E d × E d)).trans
        (productBallHomeomorph d))

/-- Include a literal boundary point in both disk factors. -/
def boundaryEmbedding (d : ℕ) (b : B d) : D d × D d :=
  (⟨(b : E d × E d).1, by
    rcases b.property with ⟨hs, _⟩ | ⟨hdisk, _⟩
    · exact Metric.sphere_subset_closedBall hs
    · exact hdisk⟩,
   ⟨(b : E d × E d).2, by
    rcases b.property with ⟨_, hdisk⟩ | ⟨_, hs⟩
    · exact hdisk
    · exact Metric.sphere_subset_closedBall hs⟩)

@[simp] theorem boundaryEmbedding_fst (d : ℕ) (b : B d) :
    ((boundaryEmbedding d b).1 : E d) = (b : E d × E d).1 := rfl

@[simp] theorem boundaryEmbedding_snd (d : ℕ) (b : B d) :
    ((boundaryEmbedding d b).2 : E d) = (b : E d × E d).2 := rfl

/-- The time-zero face of the cone homeomorphism is the literal boundary
inclusion into the product disk. -/
theorem coneProductDiskHomeomorph_bottom (d : ℕ) (hd : 0 < d)
    (b : B d) :
    coneProductDiskHomeomorph d hd (TopologicalJoin.mk b 0 PUnit.unit) =
      boundaryEmbedding d b := by
  apply Prod.ext
  · apply Subtype.ext
    simp [coneProductDiskHomeomorph,
      StableAdams.SphereKTheory.ConeDiskGeometry.coneDiskHomeomorph_apply,
      StableAdams.SphereKTheory.ConeDiskGeometry.radialRepresentative,
      boundarySphereHomeomorph]
    exact congrArg Prod.fst (boundarySphereHomeomorph_coe d b)
  · apply Subtype.ext
    simp [coneProductDiskHomeomorph,
      StableAdams.SphereKTheory.ConeDiskGeometry.coneDiskHomeomorph_apply,
      StableAdams.SphereKTheory.ConeDiskGeometry.radialRepresentative,
      boundarySphereHomeomorph]
    exact congrArg Prod.snd (boundarySphereHomeomorph_coe d b)

/-- The actual quotient Hopf map on a join of two exact Euclidean spheres. -/
def joinHopfMap (d : ℕ) (μ : C(S d × S d, S d)) :
    C(TopologicalJoin (S d) (S d), Suspension (S d)) :=
  TopologicalJoin.toSuspension μ

/-- The characteristic cone map with the boundary already identified with
the checked join model. -/
def boundaryConeToHopfCone (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) :
    C(TopologicalJoin (B d) PUnit.{1},
      StableAdams.SphereKTheory.TopologicalMappingCone.Space (joinHopfMap d μ)) :=
  (StableAdams.SphereKTheory.ConeCharacteristic.coneMap (joinHopfMap d μ)).comp
    ⟨TopologicalJoin.mapHomeomorph (joinBoundary d hd).symm
      (Homeomorph.refl PUnit.{1}),
      (TopologicalJoin.mapHomeomorph (joinBoundary d hd).symm
        (Homeomorph.refl PUnit.{1})).continuous⟩

/-- The genuine characteristic map from the product disk into the Hopf
mapping cone.  It is not a homeomorphism of the entire mapping cone. -/
def characteristicMap (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) :
    C(D d × D d,
      StableAdams.SphereKTheory.TopologicalMappingCone.Space (joinHopfMap d μ)) :=
  (boundaryConeToHopfCone d hd μ).comp
    ⟨(coneProductDiskHomeomorph d hd).symm,
      (coneProductDiskHomeomorph d hd).symm.continuous⟩

/-- The characteristic map restricts to the actual Hopf attaching map on
the literal product-disk boundary. -/
theorem characteristicMap_boundary (d : ℕ) (hd : 0 < d)
    (μ : C(S d × S d, S d)) (b : B d) :
    characteristicMap d hd μ (boundaryEmbedding d b) =
      StableAdams.SphereKTheory.TopologicalMappingCone.base (joinHopfMap d μ)
        (boundaryHopfMap d hd μ b) := by
  have hb : (coneProductDiskHomeomorph d hd).symm (boundaryEmbedding d b) =
      TopologicalJoin.mk b 0 PUnit.unit := by
    apply (coneProductDiskHomeomorph d hd).injective
    simp [coneProductDiskHomeomorph_bottom]
  rw [show characteristicMap d hd μ (boundaryEmbedding d b) =
    boundaryConeToHopfCone d hd μ
      ((coneProductDiskHomeomorph d hd).symm (boundaryEmbedding d b)) from rfl, hb]
  change StableAdams.SphereKTheory.ConeCharacteristic.coneMap (joinHopfMap d μ)
    (TopologicalJoin.mapHomeomorph (joinBoundary d hd).symm
      (Homeomorph.refl PUnit.{1}) (TopologicalJoin.mk b 0 PUnit.unit)) = _
  rw [TopologicalJoin.mapHomeomorph_mk,
    StableAdams.SphereKTheory.ConeCharacteristic.coneMap_bottom]
  rfl

end StableAdams.SphereKTheory.ProductDiskCharacteristic
