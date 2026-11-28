module

public import StableAdams.Geometry.Manifold.PontryaginThom.FiberLocalization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Radial localization around a singleton northern fiber

A radial cutoff on the cube is zero through the closed half-ball about a
chosen Euclidean point and one outside the open three-quarter ball.  When that
point is exactly the northern fiber of a sphere-valued loop, the cutoff gives
`SphereLocalizationData`: the resulting localized loop agrees with the
original loop on the half-ball and is the south-pole basepoint outside the
three-quarter ball.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

/-- The north pole occurs exactly where the cubical point represents `q`. -/
def HasRadialNorthFiber
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D) : Prop :=
  ∀ t : I^(Fin d),
    p t = ptNorthPole ↔ cubeToDiagonalDomain t = q

/-! ## Localization at a variable source radius -/

/-- The radial cutoff rescaled by a positive source radius `r`. -/
def scaledRadialBubbleCutoff (q : D) (r : ℝ) (t : I^(Fin d)) : ℝ :=
  Real.smoothTransition
    (4 * (‖cubeToDiagonalDomain t - q‖ / r) - 2)

theorem continuous_scaledRadialBubbleCutoff (q : D) (r : ℝ) :
    Continuous (scaledRadialBubbleCutoff q r) := by
  unfold scaledRadialBubbleCutoff
  exact Real.smoothTransition.continuous.comp
    ((continuous_const.mul
      ((continuous_cubeToDiagonalDomain.sub continuous_const).norm.div_const r)).sub
        continuous_const)

/-- The scaled radial cutoff bundled as a continuous function. -/
def scaledRadialBubbleCutoffCM (q : D) (r : ℝ) : C(I^(Fin d), ℝ) :=
  ⟨scaledRadialBubbleCutoff q r,
    continuous_scaledRadialBubbleCutoff q r⟩

@[simp] theorem scaledRadialBubbleCutoffCM_apply
    (q : D) (r : ℝ) (t : I^(Fin d)) :
    scaledRadialBubbleCutoffCM q r t = scaledRadialBubbleCutoff q r t :=
  rfl

theorem scaledRadialBubbleCutoff_nonneg
    (q : D) (r : ℝ) (t : I^(Fin d)) :
    0 ≤ scaledRadialBubbleCutoff q r t :=
  Real.smoothTransition.nonneg _

theorem scaledRadialBubbleCutoff_le_one
    (q : D) (r : ℝ) (t : I^(Fin d)) :
    scaledRadialBubbleCutoff q r t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem scaledRadialBubbleCutoff_of_norm_le_half
    {q : D} {r : ℝ} (hr : 0 < r) {t : I^(Fin d)}
    (ht : ‖cubeToDiagonalDomain t - q‖ ≤ r / 2) :
    scaledRadialBubbleCutoff q r t = 0 := by
  have hscaled : ‖cubeToDiagonalDomain t - q‖ / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    nlinarith
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

theorem scaledRadialBubbleCutoff_of_three_quarters_le_norm
    {q : D} {r : ℝ} (hr : 0 < r) {t : I^(Fin d)}
    (ht : 3 * r / 4 ≤ ‖cubeToDiagonalDomain t - q‖) :
    scaledRadialBubbleCutoff q r t = 1 := by
  have hscaled : 3 / 4 ≤ ‖cubeToDiagonalDomain t - q‖ / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  apply Real.smoothTransition.one_of_one_le
  nlinarith

/-- The cubical source outside the open ball of radius `3 * r / 4`. -/
def scaledRadialBubbleExterior (q : D) (r : ℝ) : Set (I^(Fin d)) :=
  {t | 3 * r / 4 ≤ ‖cubeToDiagonalDomain t - q‖}

@[simp] theorem mem_scaledRadialBubbleExterior
    {q : D} {r : ℝ} {t : I^(Fin d)} :
    t ∈ scaledRadialBubbleExterior q r ↔
      3 * r / 4 ≤ ‖cubeToDiagonalDomain t - q‖ :=
  Iff.rfl

/-- Explicit radial localization data at a positive source radius `r`. -/
def scaledRadialBubbleLocalizationData
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q) :
    SphereLocalizationData p (scaledRadialBubbleExterior q r) where
  cutoff := scaledRadialBubbleCutoffCM q r
  cutoff_zero := by
    intro t ht
    change p t = -southPole d at ht
    have hnorth : p t = ptNorthPole := by
      rw [ptNorthPole_eq_neg_southPole (d := d)]
      exact ht
    have hq : cubeToDiagonalDomain t = q := (hfiber t).mp hnorth
    change scaledRadialBubbleCutoff q r t = 0
    apply scaledRadialBubbleCutoff_of_norm_le_half hr
    rw [hq, sub_self, norm_zero]
    positivity
  cutoff_one := by
    intro t ht
    change scaledRadialBubbleCutoff q r t = 1
    exact scaledRadialBubbleCutoff_of_three_quarters_le_norm hr ht
  cutoff_mem_Icc := fun t =>
    ⟨scaledRadialBubbleCutoff_nonneg q r t,
      scaledRadialBubbleCutoff_le_one q r t⟩

/-- The loop radially localized at source radius `r`. -/
def scaledRadialBubbleLocalizedLoop
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q) :
    Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  (scaledRadialBubbleLocalizationData p q r hr hfiber).loop

@[simp] theorem scaledRadialBubbleLocalizedLoop_apply
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q)
    (t : I^(Fin d)) :
    scaledRadialBubbleLocalizedLoop p q r hr hfiber t =
      (scaledRadialBubbleLocalizationData p q r hr hfiber).map t :=
  rfl

/-- Scaled radial localization preserves the original loop through radius
`r / 2`. -/
theorem scaledRadialBubbleLocalizedLoop_eq_of_norm_le_half
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q)
    {t : I^(Fin d)}
    (ht : ‖cubeToDiagonalDomain t - q‖ ≤ r / 2) :
    scaledRadialBubbleLocalizedLoop p q r hr hfiber t = p t := by
  let L := scaledRadialBubbleLocalizationData p q r hr hfiber
  have hcut : L.cutoff t = 0 := by
    exact scaledRadialBubbleCutoff_of_norm_le_half hr ht
  change L.loop t = p t
  apply Subtype.ext
  rw [L.loop_apply, L.map_coe, L.raw_apply, hcut]
  simp

/-- From radius `3 * r / 4` onward, the scaled localized loop is exactly the
south-pole basepoint. -/
theorem scaledRadialBubbleLocalizedLoop_eq_southPole_of_three_quarters_le_norm
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q)
    {t : I^(Fin d)}
    (ht : 3 * r / 4 ≤ ‖cubeToDiagonalDomain t - q‖) :
    scaledRadialBubbleLocalizedLoop p q r hr hfiber t = southPole d := by
  exact (scaledRadialBubbleLocalizationData p q r hr hfiber).loop_eq_base_of_mem ht

/-- Scaled radial localization is homotopic to the original loop. -/
theorem homotopic_scaledRadialBubbleLocalizedLoop
    (p : Ω^ (Fin d) (UnitSphere E) (southPole d)) (q : D)
    (r : ℝ) (hr : 0 < r) (hfiber : HasRadialNorthFiber p q) :
    GenLoop.Homotopic p
      (scaledRadialBubbleLocalizedLoop p q r hr hfiber) :=
  (scaledRadialBubbleLocalizationData p q r hr hfiber).homotopic

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
