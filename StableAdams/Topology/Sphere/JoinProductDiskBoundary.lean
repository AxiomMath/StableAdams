module

public import StableAdams.Topology.Sphere.Join
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The join sphere as the boundary of a product of disks

The checked join homeomorphism lands in the unit sphere for the L² product norm.
Radial normalization through the linear homeomorphism to the ordinary product
identifies this sphere with the boundary of the product of two unit disks.
-/

noncomputable section

namespace StableAdams.SphereKTheory.JoinProductDiskBoundary

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear homeomorphism induces a radial homeomorphism of unit spheres. -/
def radialSphereHomeomorph (e : E ≃L[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 := by
  let forward : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1 := fun x => by
    have hx : (x : E) ≠ 0 := by
      intro h
      have hn := mem_sphere_zero_iff_norm.mp x.property
      simp [h] at hn
    have he : e (x : E) ≠ 0 := fun h => hx (e.injective (by simpa using h))
    exact ⟨NormedSpace.normalize (e (x : E)),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize he)⟩
  let backward : Metric.sphere (0 : F) 1 → Metric.sphere (0 : E) 1 := fun y => by
    have hy : (y : F) ≠ 0 := by
      intro h
      have hn := mem_sphere_zero_iff_norm.mp y.property
      simp [h] at hn
    have he : e.symm (y : F) ≠ 0 := fun h => hy (e.symm.injective (by simpa using h))
    exact ⟨NormedSpace.normalize (e.symm (y : F)),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize he)⟩
  have hforward : Continuous forward := by
    apply Continuous.subtype_mk
    simp only [NormedSpace.normalize]
    have hc : Continuous (fun x : Metric.sphere (0 : E) 1 => e (x : E)) :=
      e.continuous.comp continuous_subtype_val
    have hne : ∀ x : Metric.sphere (0 : E) 1, ‖e (x : E)‖ ≠ 0 := by
      intro x h
      have hx : (x : E) ≠ 0 := by
        intro h0
        have hn := mem_sphere_zero_iff_norm.mp x.property
        simp [h0] at hn
      exact hx (e.injective (by simpa using (norm_eq_zero.mp h)))
    exact (hc.norm.inv₀ hne).smul hc
  have hbackward : Continuous backward := by
    apply Continuous.subtype_mk
    change Continuous (fun y : Metric.sphere (0 : F) 1 =>
      NormedSpace.normalize (e.symm (y : F)))
    simp only [NormedSpace.normalize]
    have hc : Continuous (fun y : Metric.sphere (0 : F) 1 => e.symm (y : F)) :=
      e.symm.continuous.comp continuous_subtype_val
    have hne : ∀ y : Metric.sphere (0 : F) 1, ‖e.symm (y : F)‖ ≠ 0 := by
      intro y h
      have hy : (y : F) ≠ 0 := by
        intro h0
        have hn := mem_sphere_zero_iff_norm.mp y.property
        simp [h0] at hn
      exact hy (e.symm.injective (by simpa using (norm_eq_zero.mp h)))
    exact (hc.norm.inv₀ hne).smul hc
  refine ⟨⟨forward, backward, ?_, ?_⟩, hforward, hbackward⟩
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize (e.symm (NormedSpace.normalize (e (x : E)))) = (x : E)
    have hx : e (x : E) ≠ 0 := by
      intro h
      have h0 : (x : E) = 0 := e.injective (by simpa using h)
      have hn := mem_sphere_zero_iff_norm.mp x.property
      simp [h0] at hn
    have hp : 0 < (‖e (x : E)‖⁻¹ : ℝ) :=
      inv_pos.mpr (norm_pos_iff.mpr hx)
    calc
      NormedSpace.normalize (e.symm (NormedSpace.normalize (e (x : E)))) =
          NormedSpace.normalize (e.symm (‖e (x : E)‖⁻¹ • e (x : E))) := rfl
      _ = NormedSpace.normalize (‖e (x : E)‖⁻¹ • (x : E)) := by
        rw [map_smul, e.symm_apply_apply]
      _ = NormedSpace.normalize (x : E) :=
        NormedSpace.normalize_smul_of_pos hp _
      _ = (x : E) := NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp x.property)
  · intro y
    apply Subtype.ext
    change NormedSpace.normalize (e (NormedSpace.normalize (e.symm (y : F)))) = (y : F)
    have hy : e.symm (y : F) ≠ 0 := by
      intro h
      have h0 : (y : F) = 0 := e.symm.injective (by simpa using h)
      have hn := mem_sphere_zero_iff_norm.mp y.property
      simp [h0] at hn
    have hp : 0 < (‖e.symm (y : F)‖⁻¹ : ℝ) :=
      inv_pos.mpr (norm_pos_iff.mpr hy)
    calc
      NormedSpace.normalize (e (NormedSpace.normalize (e.symm (y : F)))) =
          NormedSpace.normalize (e (‖e.symm (y : F)‖⁻¹ • e.symm (y : F))) := rfl
      _ = NormedSpace.normalize (‖e.symm (y : F)‖⁻¹ • (y : F)) := by
        rw [map_smul, e.apply_symm_apply]
      _ = NormedSpace.normalize (y : F) :=
        NormedSpace.normalize_smul_of_pos hp _
      _ = (y : F) := NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp y.property)

@[simp] theorem radialSphereHomeomorph_apply_coe (e : E ≃L[ℝ] F)
    (x : Metric.sphere (0 : E) 1) :
    ((radialSphereHomeomorph e x : Metric.sphere (0 : F) 1) : F) =
      NormedSpace.normalize (e (x : E)) := rfl

/-- The L² product and ordinary product have the same linear topological space. -/
def l2ProdLinearHomeomorph : WithLp 2 (E × F) ≃L[ℝ] E × F where
  toLinearEquiv := WithLp.linearEquiv 2 ℝ (E × F)
  continuous_toFun := WithLp.prod_continuous_ofLp 2 E F
  continuous_invFun := WithLp.prod_continuous_toLp 2 E F

/-- The literal boundary of a product of two closed unit disks. -/
def productDiskBoundary : Set (E × F) :=
  (Metric.sphere (0 : E) 1 ×ˢ Metric.closedBall (0 : F) 1) ∪
    (Metric.closedBall (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The product-disk boundary is exactly the unit sphere for the max norm. -/
lemma productDiskBoundary_eq_sphere :
    productDiskBoundary (E := E) (F := F) = Metric.sphere (0 : E × F) 1 := by
  simpa [productDiskBoundary, Prod.mk_zero_zero] using
    (sphere_prod ((0 : E), (0 : F)) (1 : ℝ)).symm

/-- Radial identification of the L² unit sphere with the product-disk boundary. -/
def l2SphereToProductDiskBoundary :
    Metric.sphere (0 : WithLp 2 (E × F)) 1 ≃ₜ
      productDiskBoundary (E := E) (F := F) :=
  (radialSphereHomeomorph (l2ProdLinearHomeomorph (E := E) (F := F))).trans
    (Homeomorph.setCongr (productDiskBoundary_eq_sphere (E := E) (F := F)).symm)

@[simp] theorem l2SphereToProductDiskBoundary_apply_coe
    (z : Metric.sphere (0 : WithLp 2 (E × F)) 1) :
    ((l2SphereToProductDiskBoundary (E := E) (F := F) z :
      productDiskBoundary (E := E) (F := F)) : E × F) =
      NormedSpace.normalize ((l2ProdLinearHomeomorph (E := E) (F := F))
        (z : WithLp 2 (E × F))) := rfl

/-- Join of unit spheres as the boundary of the product of unit disks. -/
def joinProductDiskBoundary
    [Nonempty (Metric.sphere (0 : E) 1)]
    [Nonempty (Metric.sphere (0 : F) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : F) 1)] :
    TopologicalJoin
        (Metric.sphere (0 : E) 1) (Metric.sphere (0 : F) 1) ≃ₜ
      productDiskBoundary (E := E) (F := F) :=
  (TopologicalJoin.sphereHomeomorph (E := E) (F := F)).trans
    (l2SphereToProductDiskBoundary (E := E) (F := F))

@[simp] theorem joinProductDiskBoundary_apply_coe
    [Nonempty (Metric.sphere (0 : E) 1)]
    [Nonempty (Metric.sphere (0 : F) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : F) 1)]
    (z : TopologicalJoin
      (Metric.sphere (0 : E) 1) (Metric.sphere (0 : F) 1)) :
    ((joinProductDiskBoundary (E := E) (F := F) z :
      productDiskBoundary (E := E) (F := F)) : E × F) =
      NormedSpace.normalize
        ((l2ProdLinearHomeomorph (E := E) (F := F))
          ((TopologicalJoin.sphereHomeomorph (E := E) (F := F)) z :
            WithLp 2 (E × F))) := rfl

/-- The midpoint time in the join cylinder. -/
def halfTime : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- At midpoint, the join coordinates become the corner `S_E × S_F` of the
product-disk boundary. -/
theorem joinProductDiskBoundary_mk_half
    [Nonempty (Metric.sphere (0 : E) 1)]
    [Nonempty (Metric.sphere (0 : F) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : F) 1)]
    (x : Metric.sphere (0 : E) 1) (y : Metric.sphere (0 : F) 1) :
    ((joinProductDiskBoundary (E := E) (F := F)
      (TopologicalJoin.mk x halfTime y) :
      productDiskBoundary (E := E) (F := F)) : E × F) = ((x : E), (y : F)) := by
  have hrep :
      (l2ProdLinearHomeomorph (E := E) (F := F))
        ((TopologicalJoin.sphereHomeomorph (E := E) (F := F))
          (TopologicalJoin.mk x halfTime y) : WithLp 2 (E × F)) =
        Real.sqrt (1 / 2 : ℝ) • ((x : E), (y : F)) := by
    simp [l2ProdLinearHomeomorph, TopologicalJoin.sphereHomeomorph,
      Continuous.homeoOfEquivCompactToT2, TopologicalJoin.sphereMap,
      TopologicalJoin.sphereRepresentative, TopologicalJoin.sphereVector,
      WithLp.linearEquiv, halfTime, Prod.smul_mk]
    norm_num
  rw [joinProductDiskBoundary_apply_coe, hrep,
    NormedSpace.normalize_smul_of_pos (Real.sqrt_pos.mpr (by norm_num :
      (0 : ℝ) < 1 / 2))]
  apply NormedSpace.normalize_eq_self_of_norm_eq_one
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  simp [Prod.norm_mk, hx, hy]

/-- The checked Euclidean join sphere, now expressed as the literal boundary
`(S_d × D_d) ∪ (D_d × S_d)` of the product of two closed unit disks. -/
def euclideanJoinProductDiskBoundary (d : ℕ) (hd : 0 < d) :
    TopologicalJoin
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ
      productDiskBoundary
        (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d)) := by
  letI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TopologicalJoin.euclidean_unitSphere_nonempty d hd
  exact joinProductDiskBoundary
    (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))

end StableAdams.SphereKTheory.JoinProductDiskBoundary
