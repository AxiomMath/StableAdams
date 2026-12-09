module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.StereographicComparison
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Non-antipodal maps into a sphere are homotopic

For a real inner product space `E` and the round sphere `SphE E ⊆ E × ℝ`:

* `sphDot`: the inner product of two points; **`sphHomotopy`**: two maps `f g : X → SphE E` with
  `sphDot (f x) (g x) > -1` everywhere are homotopic (normalised straight line);
* `stDot_gt`: for `v w : E` with `0 ≤ ⟪v, w⟫`, the inverse stereographic images are not antipodal;
* **`homotopic_of_good`**: two maps `X → E ∪ {∞}` which at every point are both `∞`, or both finite with
  nonnegative inner product, are homotopic.
-/

noncomputable section

open Topology OnePoint unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of two points of the round sphere. -/
def sphDot (p q : SphE E) : ℝ := inner ℝ p.1.1 q.1.1 + p.1.2 * q.1.2

theorem sphDot_self (p : SphE E) : sphDot p p = 1 := by
  have h := p.2
  simp only [sphDot, real_inner_self_eq_norm_sq]
  nlinarith [h]

/-- The squared norm of the segment point `(1 - s) p + s q`. -/
def segSq (p q : SphE E) (s : ℝ) : ℝ :=
  ‖(1 - s) • p.1.1 + s • q.1.1‖ ^ 2 + ((1 - s) * p.1.2 + s * q.1.2) ^ 2

theorem segSq_eq (p q : SphE E) (s : ℝ) :
    segSq p q s = (1 - 2 * s) ^ 2 + 2 * s * (1 - s) * (1 + sphDot p q) := by
  have hp := p.2; have hq := q.2
  simp only [segSq, sphDot]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm q.1.1 p.1.1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]
  nlinarith [hp, hq]

theorem segSq_pos (p q : SphE E) (h : -1 < sphDot p q) (s : I) : 0 < segSq p q s := by
  rw [segSq_eq]
  have h0 : 0 ≤ (s : ℝ) := s.2.1
  have h1 : (s : ℝ) ≤ 1 := s.2.2
  by_cases hs : (s : ℝ) * (1 - s) = 0
  · rcases mul_eq_zero.1 hs with h' | h'
    · rw [h']; norm_num
    · have : (s : ℝ) = 1 := by linarith
      rw [this]; norm_num
  · have hpos : 0 < (s : ℝ) * (1 - s) := lt_of_le_of_ne (mul_nonneg h0 (by linarith)) (Ne.symm hs)
    nlinarith [sq_nonneg (1 - 2 * (s : ℝ))]

/-- The normalised segment point. -/
def segPt (p q : SphE E) (h : -1 < sphDot p q) (s : I) : SphE E :=
  ⟨((Real.sqrt (segSq p q s))⁻¹ • ((1 - (s : ℝ)) • p.1.1 + (s : ℝ) • q.1.1),
    (Real.sqrt (segSq p q s))⁻¹ * ((1 - (s : ℝ)) * p.1.2 + (s : ℝ) * q.1.2)), by
    have hpos := segSq_pos p q h s
    have hs := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (segSq p q s) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, hs]
    have : segSq p q s = ‖(1 - (s : ℝ)) • p.1.1 + (s : ℝ) • q.1.1‖ ^ 2 +
      ((1 - (s : ℝ)) * p.1.2 + (s : ℝ) * q.1.2) ^ 2 := rfl
    field_simp
    linarith [this]⟩

theorem segPt_zero (p q : SphE E) (h : -1 < sphDot p q) : segPt p q h 0 = p := by
  have hp : segSq p q 0 = 1 := by rw [segSq_eq]; norm_num
  apply Subtype.ext
  simp only [segPt, Set.Icc.coe_zero, hp, Real.sqrt_one, inv_one, one_smul, sub_zero, zero_smul, add_zero,
    one_mul, zero_mul]

theorem segPt_one (p q : SphE E) (h : -1 < sphDot p q) : segPt p q h 1 = q := by
  have hp : segSq p q 1 = 1 := by rw [segSq_eq]; norm_num
  apply Subtype.ext
  simp only [segPt, Set.Icc.coe_one, hp, Real.sqrt_one, inv_one, one_smul, sub_self, zero_smul, zero_add,
    one_mul, zero_mul]

variable {X : Type} [TopologicalSpace X]

/-- **Non-antipodal maps into the round sphere are homotopic.** -/
def sphHomotopy (f g : C(X, SphE E)) (h : ∀ x, -1 < sphDot (f x) (g x)) : ContinuousMap.Homotopy f g where
  toFun p := segPt (f p.2) (g p.2) (h p.2) p.1
  continuous_toFun := by
    have hS : Continuous fun p : I × X => segSq (f p.2) (g p.2) p.1 := by unfold segSq; fun_prop
    have hR : Continuous fun p : I × X => (Real.sqrt (segSq (f p.2) (g p.2) p.1))⁻¹ :=
      (Real.continuous_sqrt.comp hS).inv₀ fun p => (Real.sqrt_pos.2 (segSq_pos _ _ (h p.2) p.1)).ne'
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact hR.smul (by fun_prop)
    · exact hR.mul (by fun_prop)
  map_zero_left x := segPt_zero _ _ _
  map_one_left x := segPt_one _ _ _

/-! ### Stereographic images -/

theorem stDot (v w : E) :
    sphDot (⟨stA v, stA_mem v⟩ : SphE E) ⟨stA w, stA_mem w⟩ =
      (4 * inner ℝ v w + (‖v‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) / ((‖v‖ ^ 2 + 1) * (‖w‖ ^ 2 + 1)) := by
  have hv : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  have hw : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [sphDot, stA, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

theorem stDot_gt (v w : E) (h : 0 ≤ inner ℝ v w) :
    -1 < sphDot (⟨stA v, stA_mem v⟩ : SphE E) ⟨stA w, stA_mem w⟩ := by
  rw [stDot, lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]

/-- The goodness condition on a pair of points of `E ∪ {∞}`. -/
def Good (x y : OnePoint E) : Prop :=
  (x = ∞ ∧ y = ∞) ∨ ∃ v w : E, x = v ∧ y = w ∧ 0 ≤ inner ℝ v w

theorem good_dot {x y : OnePoint E} (h : Good x y) : -1 < sphDot (invSt x) (invSt y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨v, w, rfl, rfl, hvw⟩
  · rw [invSt_infty, sphDot_self]; norm_num
  · rw [invSt_coe, invSt_coe]; exact stDot_gt v w hvw

/-- **Good pairs of maps into `E ∪ {∞}` are homotopic.** -/
theorem homotopic_of_good [FiniteDimensional ℝ E] (f g : C(X, OnePoint E)) (h : ∀ x, Good (f x) (g x)) :
    ContinuousMap.Homotopic f g := by
  let F : C(X, SphE E) := ((stHomeo (E := E)) : C(OnePoint E, SphE E)).comp f
  let G : C(X, SphE E) := ((stHomeo (E := E)) : C(OnePoint E, SphE E)).comp g
  have hFG : ContinuousMap.Homotopic F G := ⟨sphHomotopy F G fun x => good_dot (h x)⟩
  have hf : f = ((stHomeo (E := E)).symm : C(SphE E, OnePoint E)).comp F := by ext x; simp [F]
  have hg : g = ((stHomeo (E := E)).symm : C(SphE E, OnePoint E)).comp G := by ext x; simp [G]
  rw [hf, hg]
  exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) hFG

/-! ### Recognising homotopy equivalences -/

section Recog

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open ContinuousMap in
/-- **If `g ∘ f ≃ h` with `g` and `h` homotopy equivalences, then `f` is one.** -/
def heOfComp (f : C(X, Y)) (g : HomotopyEquiv Y Z) (h : HomotopyEquiv X Z)
    (hc : Homotopic (g.toFun.comp f) h.toFun) : HomotopyEquiv X Y where
  toFun := f
  invFun := h.invFun.comp g.toFun
  left_inv := by
    have e1 : Homotopic ((h.invFun.comp g.toFun).comp f) (h.invFun.comp h.toFun) := by
      rw [comp_assoc]; exact Homotopic.comp (Homotopic.refl _) hc
    exact e1.trans h.left_inv
  right_inv := by
    have e0 : Homotopic (f.comp (h.invFun.comp g.toFun)) ((g.invFun.comp g.toFun).comp (f.comp (h.invFun.comp g.toFun))) := by
      have := Homotopic.comp g.left_inv (Homotopic.refl (f.comp (h.invFun.comp g.toFun)))
      rw [id_comp] at this
      exact this.symm
    have e1 : Homotopic ((g.invFun.comp g.toFun).comp (f.comp (h.invFun.comp g.toFun)))
        (g.invFun.comp ((h.toFun.comp h.invFun).comp g.toFun)) := by
      have : (g.invFun.comp g.toFun).comp (f.comp (h.invFun.comp g.toFun)) =
          g.invFun.comp (((g.toFun.comp f).comp h.invFun).comp g.toFun) := by ext; rfl
      rw [this]
      exact Homotopic.comp (Homotopic.refl _) (Homotopic.comp (Homotopic.comp hc (Homotopic.refl _)) (Homotopic.refl _))
    have e2 : Homotopic (g.invFun.comp ((h.toFun.comp h.invFun).comp g.toFun)) (g.invFun.comp g.toFun) := by
      have := Homotopic.comp (Homotopic.refl g.invFun) (Homotopic.comp h.right_inv (Homotopic.refl g.toFun))
      rwa [id_comp] at this
    exact ((e0.trans e1).trans e2).trans g.left_inv

end Recog

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
