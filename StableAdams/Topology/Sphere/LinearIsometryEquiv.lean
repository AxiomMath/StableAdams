module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

namespace LinearIsometryEquiv

/-- Restrict a real linear isometry equivalence to unit spheres. -/
def unitSphereHomeomorph {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 where
  toFun x := ⟨e x.1, by
    change dist (e x.1) 0 = 1
    simpa only [← map_zero e, e.dist_map] using (Metric.mem_sphere.mp x.property)⟩
  invFun y := ⟨e.symm y.1, by
    change dist (e.symm y.1) 0 = 1
    simpa only [← map_zero e.symm, e.symm.dist_map] using (Metric.mem_sphere.mp y.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  right_inv y := by
    apply Subtype.ext
    exact e.apply_symm_apply y.1
  continuous_toFun := by
    exact (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

end LinearIsometryEquiv
