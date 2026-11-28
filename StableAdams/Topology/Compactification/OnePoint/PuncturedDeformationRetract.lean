module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# The basepoint `∞` is a strong deformation retract of the punctured one-point compactification

For a proper real normed space `E` (e.g. `ℂ^i`, the sphere factors `𝕊^{2i} = (ℂ^i)⁺` of the rigid model), the
outward radial homotopy

  `outward (s, x) = ∞` if `s = 1`, and `(1 - s)⁻¹ • x` (extended by `∞ ↦ ∞`) otherwise,

is continuous on `I × (E⁺ \ {0})` (**`continuousAt_outward`**), keeps `E⁺ \ {0}` (`outward_ne_zero`), is the
identity at time `0` (`outward_zero`), is the constant `∞` at time `1` (`outward_one`) and fixes `∞` throughout
(`outward_infty`). So `{∞} ⊆ E⁺ \ {0}` is a strong deformation retract: the open neighbourhood `{x_t ≠ 0}` of the
fat-wedge piece `F_t = {x_t = ∞}` deforms onto it. These are the open thickenings on which the small-simplices
comparison `W = ⋃_t Sing F_t ≃ Sing (fat wedge)` is computed.
-/

open Topology Filter Set OnePoint Metric

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **The outward radial homotopy** on `E⁺`. -/
def outward (p : unitInterval × OnePoint E) : OnePoint E :=
  if (p.1 : ℝ) = 1 then ∞ else OnePoint.map (fun v => (1 - (p.1 : ℝ))⁻¹ • v) p.2

omit [ProperSpace E] in
theorem outward_one (x : OnePoint E) : outward ((1 : unitInterval), x) = ∞ := by
  simp [outward]

omit [ProperSpace E] in
theorem outward_zero (x : OnePoint E) : outward ((0 : unitInterval), x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [outward]
  | coe v => simp [outward]

omit [ProperSpace E] in
theorem outward_infty (s : unitInterval) : outward (s, (∞ : OnePoint E)) = ∞ := by
  unfold outward
  split_ifs <;> rfl

omit [ProperSpace E] in
theorem outward_ne_zero {s : unitInterval} {x : OnePoint E} (hx : x ≠ ((0 : E) : OnePoint E)) :
    outward (s, x) ≠ ((0 : E) : OnePoint E) := by
  unfold outward
  split_ifs with hs
  · exact infty_ne_coe _
  · induction x using OnePoint.rec with
    | infty => exact infty_ne_coe _
    | coe v =>
      intro h
      have hv := coe_injective h
      have hs' : (1 - (s : ℝ)) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
      rw [smul_eq_zero] at hv
      rcases hv with h1 | h1
      · exact inv_ne_zero hs' h1
      · exact hx (by rw [h1])

omit [ProperSpace E] in
theorem one_sub_pos {s : unitInterval} (hs : (s : ℝ) ≠ 1) : 0 < 1 - (s : ℝ) :=
  sub_pos.2 (lt_of_le_of_ne s.2.2 hs)

/-- Points beyond radius `R`. -/
def Far (R : ℝ) (y : OnePoint E) : Prop := y = ∞ ∨ ∃ w : E, y = (w : OnePoint E) ∧ R < ‖w‖

omit [NormedSpace ℝ E] in
theorem far_nhds_infty (R : ℝ) : {y : OnePoint E | Far R y} ∈ 𝓝 (∞ : OnePoint E) := by
  have hK : IsClosed (((↑) : E → OnePoint E) '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image continuous_coe).isClosed
  refine Filter.mem_of_superset (hK.isOpen_compl.mem_nhds (fun ⟨_, _, h⟩ => coe_ne_infty _ h)) ?_
  intro y hy
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe w =>
    refine Or.inr ⟨w, rfl, ?_⟩
    by_contra h
    exact hy ⟨w, by simpa [mem_closedBall, dist_zero_right] using not_lt.1 h, rfl⟩

omit [ProperSpace E] in
theorem far_outward_of_far {R : ℝ} (s : unitInterval) {y : OnePoint E} (hy : Far R y) :
    Far R (outward (s, y)) := by
  unfold outward
  split_ifs with hs
  · exact Or.inl rfl
  · rcases hy with rfl | ⟨w, rfl, hw⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(1 - (s : ℝ))⁻¹ • w, rfl, ?_⟩
      have h0 := one_sub_pos hs
      have h1 : 1 ≤ (1 - (s : ℝ))⁻¹ := one_le_inv₀ h0 |>.2 (by linarith [s.2.1])
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
      nlinarith [norm_nonneg w]

/-- Eventually beyond any radius near a point where the homotopy is `∞`. -/
theorem eventually_far {s : unitInterval} {x : OnePoint E} (hx : x ≠ ((0 : E) : OnePoint E))
    (hinf : outward (s, x) = ∞) (R : ℝ) : ∀ᶠ p in 𝓝 (s, x), Far R (outward p) := by
  induction x using OnePoint.rec with
  | infty =>
    exact ((continuous_snd.tendsto (s, (∞ : OnePoint E))).eventually (far_nhds_infty R)).mono
      fun p hp => far_outward_of_far p.1 hp
  | coe v0 =>
    have hs : (s : ℝ) = 1 := by
      by_contra hs
      unfold outward at hinf
      simp only [hs, ↓reduceIte] at hinf
      exact coe_ne_infty _ hinf
    have hv0 : v0 ≠ 0 := fun h => hx (by rw [h])
    set c := ‖v0‖ / 2 with hc
    have hcpos : 0 < c := by positivity
    set δ := c / (|R| + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have h1 : ∀ᶠ p : unitInterval × OnePoint E in 𝓝 (s, (v0 : OnePoint E)), 1 - δ < (p.1 : ℝ) :=
      ((continuous_subtype_val.comp continuous_fst).tendsto (s, (v0 : OnePoint E))).eventually
        (Ioi_mem_nhds (by simp only [Function.comp_apply]; rw [hs]; linarith))
    have h2 : ∀ᶠ p : unitInterval × OnePoint E in 𝓝 (s, (v0 : OnePoint E)),
        p.2 ∈ ((↑) : E → OnePoint E) '' ball v0 c :=
      (continuous_snd.tendsto (s, (v0 : OnePoint E))).eventually
        ((isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨v0, mem_ball_self hcpos, rfl⟩)
    filter_upwards [h1, h2] with p hp1 hp2
    obtain ⟨v, hv, hpv⟩ := hp2
    unfold outward
    split_ifs with hps
    · exact Or.inl rfl
    · rw [← hpv]
      refine Or.inr ⟨(1 - (p.1 : ℝ))⁻¹ • v, rfl, ?_⟩
      have h0 := one_sub_pos hps
      have hvc : c < ‖v‖ := by
        have := norm_sub_norm_le v0 v
        rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hv
        linarith
      have hlt : 1 - (p.1 : ℝ) < δ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
      have key : (|R| + 1) * (1 - (p.1 : ℝ)) < c := by
        calc (|R| + 1) * (1 - (p.1 : ℝ)) < (|R| + 1) * δ := by
              exact mul_lt_mul_of_pos_left hlt (by positivity)
          _ = c := by rw [hδ]; field_simp
      have hR : R < |R| + 1 := by linarith [le_abs_self R]
      rw [lt_inv_mul_iff₀ h0]
      nlinarith

/-- **The outward homotopy is continuous on `I × (E⁺ \ {0})`.** -/
theorem continuousAt_outward {s : unitInterval} {x : OnePoint E} (hx : x ≠ ((0 : E) : OnePoint E)) :
    ContinuousAt outward (s, x) := by
  by_cases hinf : outward (s, x) = ∞
  · change Tendsto outward (𝓝 (s, x)) (𝓝 (outward (s, x)))
    rw [hinf]
    refine OnePoint.le_nhds_infty.2 fun K hKc hK => ?_
    rw [Filter.mem_map]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (eventually_far hx hinf R).mono fun p hp => ?_
    rcases hp with hp | ⟨w, hw, hwR⟩
    · exact Or.inr hp
    · refine Or.inl ⟨w, fun hwK => ?_, hw.symm⟩
      have := hR hwK
      rw [mem_closedBall, dist_zero_right] at this
      linarith
  · induction x using OnePoint.rec with
    | infty => exact absurd (outward_infty s) hinf
    | coe v0 =>
      have hs : (s : ℝ) ≠ 1 := fun hs => hinf (by simp [outward, hs])
      have he : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) ((↑) : E → OnePoint E)) :=
        IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
      change ContinuousAt outward (Prod.map (id : unitInterval → unitInterval) ((↑) : E → OnePoint E) (s, v0))
      rw [← he.continuousAt_iff]
      have hg : ContinuousAt (fun p : unitInterval × E => ((((1 - (p.1 : ℝ))⁻¹ • p.2 : E)) : OnePoint E))
          (s, v0) := by
        refine continuous_coe.continuousAt.comp ?_
        refine ContinuousAt.smul ?_ continuous_snd.continuousAt
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt).inv₀
          (sub_ne_zero.2 (Ne.symm hs))
      refine hg.congr ?_
      have hopen : IsOpen {p : unitInterval × E | (p.1 : ℝ) ≠ 1} :=
        isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds hs] with p hp
      simp only [Function.comp_apply, Prod.map, id, outward, hp, ↓reduceIte]
      rfl

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
