module

public import StableAdams.Topology.Sphere.JoinProductDiskBoundary
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Join hemispheres on the literal product-disk boundary

The radial homeomorphism from the join to the boundary of a product of
disks sends join times at most one half into the face with first coordinate
on the unit sphere, and times at least one half into the opposite face.
The coordinate equalities here make the half-face identifications explicit.
-/

noncomputable section

namespace StableAdams.SphereKTheory.HopfProductDiskFaceGeometry

open StableAdams.SphereKTheory.JoinProductDiskBoundary

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [Nonempty (Metric.sphere (0 : E) 1)]
variable [Nonempty (Metric.sphere (0 : F) 1)]
variable [CompactSpace (Metric.sphere (0 : E) 1)]
variable [CompactSpace (Metric.sphere (0 : F) 1)]

/-- In the first join hemisphere, radial normalization leaves the first
unit-sphere coordinate exactly unchanged. -/
theorem joinProductDiskBoundary_mk_left_fst
    (x : Metric.sphere (0 : E) 1) (y : Metric.sphere (0 : F) 1)
    (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    ((joinProductDiskBoundary (E := E) (F := F)
      (TopologicalJoin.mk x t y) : productDiskBoundary (E := E) (F := F)) : E × F).1 =
        (x : E) := by
  have hrep :
      (l2ProdLinearHomeomorph (E := E) (F := F))
        ((TopologicalJoin.sphereHomeomorph (E := E) (F := F))
          (TopologicalJoin.mk x t y) : WithLp 2 (E × F)) =
        (Real.sqrt (1 - (t : ℝ)) • (x : E), Real.sqrt (t : ℝ) • (y : F)) := by
    simp [l2ProdLinearHomeomorph, TopologicalJoin.sphereHomeomorph,
      Continuous.homeoOfEquivCompactToT2, TopologicalJoin.sphereMap,
      TopologicalJoin.sphereRepresentative, TopologicalJoin.sphereVector,
      WithLp.linearEquiv]
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hfst : ‖Real.sqrt (1 - (t : ℝ)) • (x : E)‖ = Real.sqrt (1 - (t : ℝ)) := by
    simp [norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsnd : ‖Real.sqrt (t : ℝ) • (y : F)‖ = Real.sqrt (t : ℝ) := by
    simp [norm_smul, hy, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrtle : Real.sqrt (t : ℝ) ≤ Real.sqrt (1 - (t : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hnorm :
      ‖(Real.sqrt (1 - (t : ℝ)) • (x : E),
        Real.sqrt (t : ℝ) • (y : F))‖ = Real.sqrt (1 - (t : ℝ)) := by
    rw [Prod.norm_mk, hfst, hsnd, max_eq_left hsqrtle]
  have hpos : 0 < Real.sqrt (1 - (t : ℝ)) :=
    Real.sqrt_pos.2 (by have h0 := t.property.1; linarith)
  rw [joinProductDiskBoundary_apply_coe, hrep]
  change (‖(Real.sqrt (1 - (t : ℝ)) • (x : E),
    Real.sqrt (t : ℝ) • (y : F))‖⁻¹ •
      (Real.sqrt (1 - (t : ℝ)) • (x : E),
        Real.sqrt (t : ℝ) • (y : F))).1 = (x : E)
  rw [Prod.smul_fst, hnorm, smul_smul]
  simp [ne_of_gt hpos]

/-- In the second join hemisphere, radial normalization leaves the second
unit-sphere coordinate exactly unchanged. -/
theorem joinProductDiskBoundary_mk_right_snd
    (x : Metric.sphere (0 : E) 1) (y : Metric.sphere (0 : F) 1)
    (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    ((joinProductDiskBoundary (E := E) (F := F)
      (TopologicalJoin.mk x t y) : productDiskBoundary (E := E) (F := F)) : E × F).2 =
        (y : F) := by
  have hrep :
      (l2ProdLinearHomeomorph (E := E) (F := F))
        ((TopologicalJoin.sphereHomeomorph (E := E) (F := F))
          (TopologicalJoin.mk x t y) : WithLp 2 (E × F)) =
        (Real.sqrt (1 - (t : ℝ)) • (x : E), Real.sqrt (t : ℝ) • (y : F)) := by
    simp [l2ProdLinearHomeomorph, TopologicalJoin.sphereHomeomorph,
      Continuous.homeoOfEquivCompactToT2, TopologicalJoin.sphereMap,
      TopologicalJoin.sphereRepresentative, TopologicalJoin.sphereVector,
      WithLp.linearEquiv]
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hfst : ‖Real.sqrt (1 - (t : ℝ)) • (x : E)‖ = Real.sqrt (1 - (t : ℝ)) := by
    simp [norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsnd : ‖Real.sqrt (t : ℝ) • (y : F)‖ = Real.sqrt (t : ℝ) := by
    simp [norm_smul, hy, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrtle : Real.sqrt (1 - (t : ℝ)) ≤ Real.sqrt (t : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hnorm :
      ‖(Real.sqrt (1 - (t : ℝ)) • (x : E),
        Real.sqrt (t : ℝ) • (y : F))‖ = Real.sqrt (t : ℝ) := by
    rw [Prod.norm_mk, hfst, hsnd, max_eq_right hsqrtle]
  have hpos : 0 < Real.sqrt (t : ℝ) :=
    Real.sqrt_pos.2 (by have h1 := t.property.2; linarith)
  rw [joinProductDiskBoundary_apply_coe, hrep]
  change (‖(Real.sqrt (1 - (t : ℝ)) • (x : E),
    Real.sqrt (t : ℝ) • (y : F))‖⁻¹ •
      (Real.sqrt (1 - (t : ℝ)) • (x : E),
        Real.sqrt (t : ℝ) • (y : F))).2 = (y : F)
  rw [Prod.smul_snd, hnorm, smul_smul]
  simp [ne_of_gt hpos]

end StableAdams.SphereKTheory.HopfProductDiskFaceGeometry
