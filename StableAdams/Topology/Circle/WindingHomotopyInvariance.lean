module

public import StableAdams.Topology.Circle.PowerMapHomotopy
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Circle.PowerMapWinding
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Homotopy invariance of scalar circle winding

Lift a homotopy of circle maps along the real exponential covering. The
two endpoint paths of the lifted square project to the same circle path.
Covering-lift uniqueness makes their difference stay equal to the initial
integer period. This also proves that any two lifts of the same path have
the same integer endpoint shift.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding

private theorem endpoint_shift_unique (F G : C(unitInterval, ℝ))
    (hproj : ∀ t, Circle.exp (F t) = Circle.exp (G t))
    (k l : ℤ)
    (hF : F 1 = F 0 + (k : ℝ) * (2 * Real.pi))
    (hG : G 1 = G 0 + (l : ℝ) * (2 * Real.pi)) : k = l := by
  have hconst (t : unitInterval) : Circle.exp (F t - G t) = 1 := by
    rw [Circle.exp_sub, hproj t]
    simp
  have hdiff : F 0 - G 0 = F 1 - G 1 := by
    exact Circle.isCoveringMap_exp.const_of_comp
      (F.continuous.sub G.continuous)
      (fun t t' => (hconst t).trans (hconst t').symm) 0 1
  have hperiod : (k : ℝ) * (2 * Real.pi) = (l : ℝ) * (2 * Real.pi) := by
    have hd : F 1 - F 0 = G 1 - G 0 := by linarith
    calc
      (k : ℝ) * (2 * Real.pi) = F 1 - F 0 := by rw [hF]; ring
      _ = G 1 - G 0 := hd
      _ = (l : ℝ) * (2 * Real.pi) := by rw [hG]; ring
  have hcast : (k : ℝ) = (l : ℝ) :=
    mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hperiod
  exact_mod_cast hcast

/-- Pull a homotopy of complex-circle self-maps back along one exponential
traversal of the source circle. -/
private def homotopyPath {f g : C(Circle, Circle)} (H : f.Homotopy g) :
    C(unitInterval × unitInterval, Circle) := by
  have ht : Continuous (fun st : unitInterval × unitInterval => (st.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ⟨fun st => H (st.1, Circle.exp (2 * Real.pi * (st.2 : ℝ))),
    H.continuous.comp (continuous_fst.prodMk
      (Circle.exp.continuous.comp (continuous_const.mul ht)))⟩

private theorem homotopyPath_zero {f g : C(Circle, Circle)}
    (H : f.Homotopy g) (t : unitInterval) :
    homotopyPath H (0, t) = Circle.exp (lift f t) := by
  change H (0, Circle.exp (2 * Real.pi * (t : ℝ))) = _
  exact (H.map_zero_left _).trans (exp_lift f t).symm

private theorem homotopyPath_endpoint {f g : C(Circle, Circle)}
    (H : f.Homotopy g) (s : unitInterval) :
    homotopyPath H (s, 1) = homotopyPath H (s, 0) := by
  change H (s, Circle.exp (2 * Real.pi * (1 : ℝ))) =
    H (s, Circle.exp (2 * Real.pi * (0 : ℝ)))
  simp

/-- Homotopic complex-circle self-maps have equal scalar winding integers. -/
theorem winding_eq_of_homotopy {f g : C(Circle, Circle)}
    (H : f.Homotopy g) : winding f = winding g := by
  let B : C(unitInterval × unitInterval, Circle) := homotopyPath H
  have hzero : ∀ t : unitInterval, B (0, t) = Circle.exp (lift f t) :=
    homotopyPath_zero H
  let L : C(unitInterval × unitInterval, ℝ) :=
    Circle.isCoveringMap_exp.liftHomotopy B (lift f) hzero
  have hproj (s t : unitInterval) : Circle.exp (L (s, t)) = B (s, t) := by
    exact congrFun
      (Circle.isCoveringMap_exp.liftHomotopy_lifts B (lift f) hzero) (s, t)
  have hLzero (t : unitInterval) : L (0, t) = lift f t :=
    Circle.isCoveringMap_exp.liftHomotopy_zero B (lift f) hzero t
  have haCont : Continuous (fun s : unitInterval => L (s, 1)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have hbCont : Continuous (fun s : unitInterval =>
      L (s, 0) + (winding f : ℝ) * (2 * Real.pi)) :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
  have he : Circle.exp ∘ (fun s : unitInterval => L (s, 1)) =
      Circle.exp ∘ (fun s : unitInterval =>
        L (s, 0) + (winding f : ℝ) * (2 * Real.pi)) := by
    funext s
    change Circle.exp (L (s, 1)) =
      Circle.exp (L (s, 0) + (winding f : ℝ) * (2 * Real.pi))
    calc
      Circle.exp (L (s, 1)) = B (s, 1) := hproj s 1
      _ = B (s, 0) := homotopyPath_endpoint H s
      _ = Circle.exp (L (s, 0)) := (hproj s 0).symm
      _ = Circle.exp (L (s, 0) + (winding f : ℝ) * (2 * Real.pi)) := by
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hbase : L (0, 1) = L (0, 0) +
      (winding f : ℝ) * (2 * Real.pi) := by
    rw [hLzero 1, hLzero 0]
    exact lift_endpoint f
  have hshifteq := Circle.isCoveringMap_exp.eq_of_comp_eq
    haCont hbCont he 0 hbase
  have hshift (s : unitInterval) : L (s, 1) = L (s, 0) +
      (winding f : ℝ) * (2 * Real.pi) := congrFun hshifteq s
  let F : C(unitInterval, ℝ) :=
    ⟨fun t => L (1, t), L.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  have hFproj (t : unitInterval) : Circle.exp (F t) = Circle.exp (lift g t) := by
    calc
      Circle.exp (F t) = B (1, t) := hproj 1 t
      _ = g (Circle.exp (2 * Real.pi * (t : ℝ))) := H.map_one_left _
      _ = Circle.exp (lift g t) := (exp_lift g t).symm
  exact endpoint_shift_unique F (lift g) hFproj (winding f) (winding g)
    (hshift 1) (lift_endpoint g)

/-- Winding is well-defined on homotopy classes of complex-circle maps. -/
theorem winding_eq_of_homotopic {f g : C(Circle, Circle)}
    (h : f.Homotopic g) : winding f = winding g := by
  obtain ⟨H⟩ := h
  exact winding_eq_of_homotopy H

/-- A complex-circle loop is homotopic to `z ↦ z ^ k` exactly when its
winding integer is `k`. -/
theorem homotopic_powerLoop_iff (f : C(Circle, Circle)) (k : ℤ) :
    f.Homotopic (powerLoop k) ↔ winding f = k := by
  constructor
  · intro h
    exact (winding_eq_of_homotopic h).trans (winding_powerLoop k)
  · intro hk
    rw [← hk]
    exact ⟨homotopyPowerLoop f⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable.ScalarWinding
