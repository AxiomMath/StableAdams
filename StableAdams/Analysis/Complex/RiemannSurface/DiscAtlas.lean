module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicTransition

@[expose] public section

/-!
# Finite disc atlases of compact Riemann surfaces

* `trans_mem_maximalAtlas`: composing a maximal-atlas chart with an element of the structure groupoid
  stays in the maximal atlas.
* `affChart c ρ`: the affine coordinate change `w ↦ (w - c) / ρ`, holomorphic with holomorphic
  inverse (`affChart_mem`).
* **`exists_disc_atlas`**: a compact one-dimensional complex manifold has a finite family of charts
  `e i` in the maximal atlas with `ball 0 1 ⊆ (e i).target`, whose quarter discs
  `(e i).symm '' ball 0 (1/4)` cover `X`.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma trans_mem_maximalAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ∞ω}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) n X)
    {a : OpenPartialHomeomorph ℂ ℂ} (ha : a ∈ contDiffGroupoid n 𝓘(ℂ)) :
    e.trans a ∈ IsManifold.maximalAtlas 𝓘(ℂ) n X := by
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  intro e' he'
  have h := (mem_maximalAtlas_iff.1 he) e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℂ)).trans ((contDiffGroupoid n 𝓘(ℂ)).symm ha) h.1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℂ)).trans h.2 ha

/-- The affine coordinate change `w ↦ (w - c) / ρ`. -/
def affHomeo (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (-c)).trans
    (Homeomorph.mulRight₀ ((ρ : ℂ)⁻¹) (inv_ne_zero (by exact_mod_cast hρ.ne')))

lemma affHomeo_apply (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    affHomeo c hρ w = (w + -c) * (ρ : ℂ)⁻¹ := rfl

lemma affHomeo_symm_apply (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) :
    (affHomeo c hρ).symm w = w * ρ + c := by
  apply (affHomeo c hρ).injective
  rw [Homeomorph.apply_symm_apply, affHomeo_apply]
  have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  field_simp
  ring

/-- The affine chart change as an open partial homeomorphism. -/
def affChart (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : OpenPartialHomeomorph ℂ ℂ :=
  (affHomeo c hρ).toOpenPartialHomeomorph

lemma affChart_mem (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    affChart c hρ ∈ contDiffGroupoid n 𝓘(ℂ) := by
  refine mem_groupoid_of_differentiableOn _ ?_ ?_
  · intro w _
    change DifferentiableWithinAt ℂ (fun w => (w + -c) * (ρ : ℂ)⁻¹) _ w
    exact ((differentiableAt_id.add_const _).mul_const _).differentiableWithinAt
  · intro w _
    change DifferentiableWithinAt ℂ (affHomeo c hρ).symm _ w
    have : (affHomeo c hρ).symm = fun w => w * ρ + c := funext (affHomeo_symm_apply c hρ)
    rw [this]
    exact ((differentiableAt_id.mul_const _).add_const _).differentiableWithinAt

/-- **Finite disc atlases**: a compact one-dimensional complex manifold has finitely many charts in the
maximal atlas, each containing the unit disc in its target, whose quarter discs cover. -/
theorem exists_disc_atlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → OpenPartialHomeomorph X ℂ),
      (∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) ∧ (∀ i, ball (0 : ℂ) 1 ⊆ (e i).target) ∧
      ⋃ i, (e i).symm '' ball (0 : ℂ) (1 / 4) = univ := by
  classical
  have hρ : ∀ x : X, ∃ ρ : ℝ, 0 < ρ ∧ ball (chartAt ℂ x x) ρ ⊆ (chartAt ℂ x).target := fun x =>
    Metric.isOpen_iff.1 (chartAt ℂ x).open_target _ (mem_chart_target ℂ x)
  choose ρ hρ0 hρb using hρ
  let E : X → OpenPartialHomeomorph X ℂ := fun x => (chartAt ℂ x).trans (affChart (chartAt ℂ x x) (hρ0 x))
  have hEm : ∀ x, E x ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := fun x =>
    trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (affChart_mem _ _)
  have hEt : ∀ x, ball (0 : ℂ) 1 ⊆ (E x).target := fun x w hw => by
    rw [OpenPartialHomeomorph.trans_target]
    refine ⟨by simp [affChart], ?_⟩
    change (affHomeo (chartAt ℂ x x) (hρ0 x)).symm w ∈ (chartAt ℂ x).target
    rw [affHomeo_symm_apply]
    apply hρb x
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ0 x).le]
    rw [mem_ball, dist_zero_right] at hw
    nlinarith [hρ0 x]
  have hEx : ∀ x, x ∈ (E x).symm '' ball (0 : ℂ) (1 / 4) := fun x => by
    have hsrc : x ∈ (E x).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_chart_source ℂ x, by simp [affChart]⟩
    refine ⟨E x x, ?_, (E x).left_inv hsrc⟩
    change affHomeo (chartAt ℂ x x) (hρ0 x) (chartAt ℂ x x) ∈ _
    rw [affHomeo_apply, add_neg_cancel, zero_mul]
    exact mem_ball_self (by norm_num)
  have hEo : ∀ x, IsOpen ((E x).symm '' ball (0 : ℂ) (1 / 4)) := fun x =>
    (E x).symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by norm_num)).trans (hEt x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (E x).symm '' ball (0 : ℂ) (1 / 4))
    hEo fun y _ => mem_iUnion.2 ⟨y, hEx y⟩
  refine ⟨t, inferInstance, fun i => E i.1, fun i => hEm i.1, fun i => hEt i.1, ?_⟩
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩

end Artin

end StableAdams.EtaleHomotopyType
