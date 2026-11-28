module

public import StableAdams.Geometry.Manifold.Sard.EuclideanSpace
public import StableAdams.Geometry.Manifold.SmoothApprox.SphereLoop
public import StableAdams.Geometry.Manifold.PontryaginThom.SphereCoordinates
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# The equal-dimensional Pontryagin--Thom bridge

This is the diagonal counterpart of the adjacent codimension-one bridge.  A class
in `π_d(S^d)` is represented by a smooth, collared sphere map.  Sard supplies a
small regular value of its first `d` coordinates.  The northern preimage of that
value is the finite framed zero-set used by the later cyclicity argument.
-/

noncomputable section

open scoped Topology unitInterval ContDiff
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

/-- The diagonal sphere homotopy group at the canonical south pole. -/
abbrev DiagonalSpherePi (d : ℕ) :=
  HomotopyGroup (Fin d)
    (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)

/-- Normalize the smooth ambient approximation. -/
def diagonalNRaw
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun v => ‖a.raw v‖⁻¹ • a.raw v

/-- Apply the smooth southern plateau before normalizing once more. -/
def diagonalPRaw
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun v => plateauAux (diagonalNRaw a v)

/-- The everywhere-defined smooth sphere representative. -/
def diagonalNPrep
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) :=
  fun v => ‖diagonalPRaw a v‖⁻¹ • diagonalPRaw a v

variable {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
  (a : Approximation p)

lemma norm_diagonalNRaw (v : Fin d → ℝ) : ‖diagonalNRaw a v‖ = 1 :=
  norm_normalize (a.raw_ne_zero v)

lemma contDiff_diagonalNRaw : ContDiff ℝ ∞ (diagonalNRaw a) :=
  contDiff_normalize_comp a.contDiff_raw a.raw_ne_zero

lemma contDiff_diagonalPRaw : ContDiff ℝ ∞ (diagonalPRaw a) :=
  contDiff_plateauAux.comp (contDiff_diagonalNRaw a)

lemma diagonalPRaw_ne_zero (v : Fin d → ℝ) : diagonalPRaw a v ≠ 0 :=
  plateauAux_ne_zero (norm_diagonalNRaw a v)

lemma norm_diagonalNPrep (v : Fin d → ℝ) : ‖diagonalNPrep a v‖ = 1 :=
  norm_normalize (diagonalPRaw_ne_zero a v)

lemma contDiff_diagonalNPrep : ContDiff ℝ ∞ (diagonalNPrep a) :=
  contDiff_normalize_comp (contDiff_diagonalPRaw a) (diagonalPRaw_ne_zero a)

/-- The plateaued map is the south pole throughout the ambient collar. -/
lemma diagonalNPrep_of_mem_collar {v : Fin d → ℝ}
    (hv : v ∈ closedAmbientCollar (Fin d)) :
    diagonalNPrep a v = -eLast d := by
  have hraw : a.raw v = ((southPole d) : EuclideanSpace ℝ (Fin (d + 1))) :=
    a.raw_eq_basepoint_on_collar v hv
  have hnraw : diagonalNRaw a v = -eLast d := by
    rw [diagonalNRaw, hraw, southPole_coe, norm_neg, norm_eLast]
    simp
  have hvert : vertC (-eLast d : EuclideanSpace ℝ (Fin (d + 1))) = -1 := by
    show (-eLast d) (Fin.last d) = -1
    simp [eLast]
  have hpraw : diagonalPRaw a v = -eLast d := by
    rw [diagonalPRaw, hnraw]
    exact plateauAux_of_le (by rw [hvert]; norm_num)
  show ‖diagonalPRaw a v‖⁻¹ • diagonalPRaw a v = -eLast d
  rw [hpraw, norm_neg, norm_eLast]
  simp

/-- First `d` coordinates of the smooth sphere representative. -/
def diagonalHMap
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
  fun v => initCLM d (diagonalNPrep a v)

lemma contDiff_diagonalHMap : ContDiff ℝ ∞ (diagonalHMap a) :=
  (initCLM d).contDiff.comp (contDiff_diagonalNPrep a)

lemma diagonalHMap_of_mem_collar {v : Fin d → ℝ}
    (hv : v ∈ closedAmbientCollar (Fin d)) : diagonalHMap a v = 0 := by
  rw [diagonalHMap, diagonalNPrep_of_mem_collar a hv, map_neg,
    initCLM_eLast, neg_zero]

/-- Restriction of the plateaued map to the unit cube. -/
def diagonalPrepLoop
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d) :=
  genLoopMap (plateauMap d) plateauMap_southPole a.representative

lemma diagonalPrepLoop_coe (t : I^ (Fin d)) :
    ((diagonalPrepLoop a t) : EuclideanSpace ℝ (Fin (d + 1))) =
      diagonalNPrep a (fun i => (t i : ℝ)) := by
  show ((plateauMap d (a.representative t)) : EuclideanSpace ℝ (Fin (d + 1))) = _
  rw [plateauMap_coe]
  have hcoe : ((a.representative t) : EuclideanSpace ℝ (Fin (d + 1))) =
      diagonalNRaw a (fun i => (t i : ℝ)) := a.representative_coe t
  rw [hcoe]
  rfl

theorem diagonalPrepLoop_class :
    (⟦diagonalPrepLoop a⟧ : DiagonalSpherePi d) = ⟦a.representative⟧ :=
  genLoopMap_plateauMap_class a.representative

/-- Horizontal map in the Euclidean domain model. -/
def diagonalHMapE
    {p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)}
    (a : Approximation p) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x => diagonalHMap a (WithLp.ofLp x)

lemma contDiff_diagonalHMapE : ContDiff ℝ ∞ (diagonalHMapE a) :=
  (contDiff_diagonalHMap a).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff

/-- A small nonzero regular horizontal value. -/
theorem exists_diagonal_regular_value (hd : 0 < d) :
    ∃ y : EuclideanSpace ℝ (Fin d),
      0 < ‖y‖ ∧ ‖y‖ < 1 / 8 ∧ IsRegularValue (diagonalHMapE a) y := by
  set z₀ : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 / 16 : ℝ) with hz₀
  have hz₀norm : ‖z₀‖ = 1 / 16 := by
    rw [hz₀, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  obtain ⟨y, hy_ball, hy_reg⟩ :=
    sard_exists_regular_value_in_ball (contDiff_diagonalHMapE a) z₀
      (by norm_num : (0 : ℝ) < 1 / 32)
  have hdist : ‖y - z₀‖ < 1 / 32 := by
    rw [← dist_eq_norm]
    exact mem_ball.mp hy_ball
  have habs : |‖y‖ - ‖z₀‖| ≤ ‖y - z₀‖ := abs_norm_sub_norm_le y z₀
  rw [abs_le, hz₀norm] at habs
  refine ⟨y, ?_, ?_, hy_reg⟩
  · linarith [habs.1]
  · linarith [habs.2]

/-- Data produced from an arbitrary diagonal homotopy class. -/
structure DiagonalRegularValueData (d : ℕ) (z : DiagonalSpherePi d) where
  p : Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d)
  approx : Approximation p
  y : EuclideanSpace ℝ (Fin d)
  norm_y_pos : 0 < ‖y‖
  norm_y_lt : ‖y‖ < 1 / 8
  regular_y : IsRegularValue (diagonalHMapE approx) y
  class_eq : z = ⟦approx.representative⟧

namespace DiagonalRegularValueData

variable {z : DiagonalSpherePi d} (B : DiagonalRegularValueData d z)

lemma y_ne_zero : B.y ≠ 0 := by
  intro h
  simpa [h] using B.norm_y_pos

lemma norm_y_lt_one : ‖B.y‖ < 1 := B.norm_y_lt.trans (by norm_num)

/-- The everywhere-defined source sphere map. -/
def northSource (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  diagonalNPrep B.approx (WithLp.ofLp x)

lemma norm_northSource (x : EuclideanSpace ℝ (Fin d)) : ‖B.northSource x‖ = 1 :=
  norm_diagonalNPrep B.approx (WithLp.ofLp x)

lemma contDiff_northSource : ContDiff ℝ ∞ B.northSource :=
  (contDiff_diagonalNPrep B.approx).comp
    (EuclideanSpace.equiv (Fin d) ℝ).contDiff

lemma continuous_northSource : Continuous B.northSource :=
  B.contDiff_northSource.continuous

/-- The northern regular fiber. -/
def northFiber : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | B.northSource x = northPoint B.y}

lemma northFiber_subset_horizontal :
    B.northFiber ⊆ {x | diagonalHMapE B.approx x = B.y} := by
  intro x hx
  change B.northSource x = northPoint B.y at hx
  change initCLM d (B.northSource x) = B.y
  rw [hx, initCLM_northPoint]

lemma northFiber_isClosed : IsClosed B.northFiber := by
  exact isClosed_eq B.continuous_northSource continuous_const

/-- Every horizontal fiber point lies in the bounded cube collar complement. -/
lemma horizontalFiber_coord_abs_le_one {x : EuclideanSpace ℝ (Fin d)}
    (hx : diagonalHMapE B.approx x = B.y) (i : Fin d) : |x i| ≤ 1 := by
  have hnc : WithLp.ofLp x ∉ closedAmbientCollar (Fin d) := by
    intro hc
    apply B.y_ne_zero
    rw [← hx]
    exact (diagonalHMap_of_mem_collar B.approx hc).symm ▸ rfl
  have h1 : ¬(x i ≤ 1 / 5 ∨ 4 / 5 ≤ x i) := fun h => hnc ⟨i, h⟩
  rw [not_or, not_le, not_le] at h1
  exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma northFiber_isBounded (hd : 0 < d) : Bornology.IsBounded B.northFiber := by
  apply (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (d : ℝ))).subset
  intro x hx
  have hh := B.northFiber_subset_horizontal hx
  have hcoord : ∀ i, |x i| ≤ 1 := B.horizontalFiber_coord_abs_le_one hh
  have hnormsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
    rw [norm_sq_eq_sum]
    calc
      ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hcoord i
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
      _ = d := by simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) ^ 2 :=
    hnormsq.trans (by nlinarith)
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

lemma northFiber_isCompact (hd : 0 < d) : IsCompact B.northFiber :=
  isCompact_iff_isClosed_bounded.mpr ⟨B.northFiber_isClosed, B.northFiber_isBounded hd⟩

/-- The original class is represented by the plateaued loop. -/
theorem prepLoop_class_eq : (⟦diagonalPrepLoop B.approx⟧ : DiagonalSpherePi d) = z :=
  (diagonalPrepLoop_class B.approx).trans B.class_eq.symm

end DiagonalRegularValueData

/-- Every positive-dimensional diagonal class admits bridge data. -/
theorem exists_diagonalBridgeData (hd : 0 < d) (z : DiagonalSpherePi d) :
    Nonempty (DiagonalRegularValueData d z) := by
  obtain ⟨p, a, hz⟩ := exists_approximation_of_homotopy_class z
  obtain ⟨y, hy0, hy8, hyreg⟩ := exists_diagonal_regular_value a hd
  exact ⟨⟨p, a, y, hy0, hy8, hyreg, hz⟩⟩

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
