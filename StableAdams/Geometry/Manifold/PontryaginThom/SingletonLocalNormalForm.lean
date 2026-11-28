module

public import StableAdams.Geometry.Manifold.PontryaginThom.CompactifiedAffineMap
public import StableAdams.Geometry.Manifold.PontryaginThom.SingletonFiber
public import StableAdams.Geometry.Manifold.PontryaginThom.RadialLocalization
public import StableAdams.Geometry.Manifold.PontryaginThom.SphereDilation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# The singleton local normal form

This file assembles stereographic pinching, radial localization, protected
linearization, and the two determinant-sign components of the real general
linear group.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Filter Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

namespace SmoothRegularLoop

/-- The global smooth north chart of a smooth sphere representative. -/
def singletonChartMap (P : SmoothRegularLoop d) : D → D :=
  globalNorthStereoChart ∘ P.ambient

/-- Its derivative at the singleton northern point. -/
def singletonChartDerivative (P : SmoothRegularLoop d)
    (hcard : P.cubeNorthFiber.card = 1) : D →L[ℝ] D :=
  fderiv ℝ P.singletonChartMap (P.singletonNorthPoint hcard)

theorem singletonNorthPoint_ambient_eq_eLast
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    P.ambient (P.singletonNorthPoint hcard) = eLast d :=
  (P.northFiber_spec _).mpr (P.singletonNorthPoint_mem_northFiber hcard)

@[simp] theorem singletonChartMap_singletonNorthPoint
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonChartMap (P.singletonNorthPoint hcard) = 0 := by
  rw [singletonChartMap, Function.comp_apply,
    P.singletonNorthPoint_ambient_eq_eLast hcard,
    globalNorthStereoChart_eLast]

theorem contDiff_singletonChartMap (P : SmoothRegularLoop d) :
    ContDiff ℝ ∞ P.singletonChartMap :=
  contDiff_globalNorthStereoChart.comp P.contDiff_ambient

theorem hasFDerivAt_singletonChartMap
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    HasFDerivAt P.singletonChartMap (P.singletonChartDerivative hcard)
      (P.singletonNorthPoint hcard) :=
  (P.contDiff_singletonChartMap.differentiable (by simp)
    (P.singletonNorthPoint hcard)).hasFDerivAt

theorem singletonChartDerivative_eq
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    P.singletonChartDerivative hcard =
      (1 / 8 : ℝ) • fderiv ℝ P.horizontal
        (P.singletonNorthPoint hcard) := by
  rw [singletonChartDerivative, singletonChartMap,
    fderiv_globalNorthStereoChart_comp
      (P.contDiff_ambient.differentiable (by simp)).differentiableAt
      (P.singletonNorthPoint_ambient_eq_eLast hcard)]
  have hchain := ((initCLM d).hasFDerivAt.comp
    (P.singletonNorthPoint hcard)
    (P.contDiff_ambient.differentiable (by simp)
      (P.singletonNorthPoint hcard)).hasFDerivAt).fderiv
  change fderiv ℝ P.horizontal (P.singletonNorthPoint hcard) =
    (initCLM d).comp
      (fderiv ℝ P.ambient (P.singletonNorthPoint hcard)) at hchain
  rw [hchain]

theorem singletonChartDerivative_det_eq
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    (P.singletonChartDerivative hcard).det =
      (1 / 8 : ℝ) ^ d * P.singletonJacobian hcard := by
  rw [P.singletonChartDerivative_eq hcard]
  unfold singletonJacobian
  rw [ContinuousLinearMap.det]
  change LinearMap.det
      ((1 / 8 : ℝ) •
        (fderiv ℝ P.horizontal (P.singletonNorthPoint hcard)).toLinearMap) = _
  rw [LinearMap.det_smul]
  simp [finrank_euclideanSpace_fin]

theorem singletonChartDerivative_det_pos
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    (hpos : 0 < P.singletonJacobian hcard) :
    0 < (P.singletonChartDerivative hcard).det := by
  rw [P.singletonChartDerivative_det_eq hcard]
  positivity

theorem singletonChartDerivative_det_neg
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    (hneg : P.singletonJacobian hcard < 0) :
    (P.singletonChartDerivative hcard).det < 0 := by
  rw [P.singletonChartDerivative_det_eq hcard]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- A quantitative positive distance from the unique cube point to every
face of the cube. -/
theorem exists_singletonInteriorMargin
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1) :
    ∃ m > 0, m ≤ 1 / 2 ∧
      (∀ i : Fin d, m ≤ P.singletonNorthPoint hcard i) ∧
      (∀ i : Fin d, m ≤ 1 - P.singletonNorthPoint hcard i) := by
  let values : Finset ℝ := Finset.univ.image fun i : Fin d =>
    min (P.singletonNorthPoint hcard i)
      (1 - P.singletonNorthPoint hcard i)
  have hvalues : values.Nonempty := by
    refine ⟨min (P.singletonNorthPoint hcard ⟨0, hd⟩)
      (1 - P.singletonNorthPoint hcard ⟨0, hd⟩), ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, rfl⟩
  let m : ℝ := values.min' hvalues
  have hm_mem : m ∈ values := Finset.min'_mem values hvalues
  obtain ⟨i, -, hm_eq⟩ := Finset.mem_image.mp hm_mem
  have hqi_pos : 0 < P.singletonNorthPoint hcard i := by
    simpa [singletonNorthPoint, cubeToDiagonalDomain_apply] using
      P.singletonCubePoint_coord_pos hcard i
  have hqi_lt : P.singletonNorthPoint hcard i < 1 := by
    simpa [singletonNorthPoint, cubeToDiagonalDomain_apply] using
      P.singletonCubePoint_coord_lt_one hcard i
  have hm : 0 < m := by
    rw [← hm_eq]
    exact lt_min hqi_pos (sub_pos.mpr hqi_lt)
  have hm_le_min (j : Fin d) :
      m ≤ min (P.singletonNorthPoint hcard j)
        (1 - P.singletonNorthPoint hcard j) := by
    apply Finset.min'_le values
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hq₀ : ∀ j : Fin d, m ≤ P.singletonNorthPoint hcard j :=
    fun j => (hm_le_min j).trans (min_le_left _ _)
  have hq₁ : ∀ j : Fin d, m ≤ 1 - P.singletonNorthPoint hcard j :=
    fun j => (hm_le_min j).trans (min_le_right _ _)
  have hmhalf : m ≤ 1 / 2 := by
    have h0 := hq₀ ⟨0, hd⟩
    have h1 := hq₁ ⟨0, hd⟩
    linarith
  exact ⟨m, hm, hmhalf, hq₀, hq₁⟩

/-- In a sufficiently small Euclidean ball around the singleton point the
sphere representative lies in the cap where the global and ordinary north
charts coincide. -/
theorem exists_singletonNorthernCapRadius
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1) :
    ∃ R > 0, ∀ y ∈ ball (P.singletonNorthPoint hcard) R,
      -(1 / 4) ≤ vertC (P.ambient y) := by
  have hc : ContinuousAt (fun y : D => vertC (P.ambient y))
      (P.singletonNorthPoint hcard) :=
    (contDiff_vertC.comp P.contDiff_ambient).continuous.continuousAt
  have hval : vertC (P.ambient (P.singletonNorthPoint hcard)) = 1 := by
    rw [P.singletonNorthPoint_ambient_eq_eLast hcard, vertC_eLast]
  have hev : ∀ᶠ y in 𝓝 (P.singletonNorthPoint hcard),
      -(1 / 4) < vertC (P.ambient y) := by
    apply continuousAt_const.eventually_lt hc
    rw [hval]
    norm_num
  rcases eventually_nhds_iff_ball.mp hev with ⟨R, hR, hcap⟩
  exact ⟨R, hR, fun y hy => (hcap y hy).le⟩

/-- Pinching does not change the singleton radial north fiber. -/
theorem hasRadialNorthFiber_spherePinchedLoop
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    (a : ℝ) (ha : 0 < a) :
    HasRadialNorthFiber (spherePinchedLoop P.loop a ha)
      (P.singletonNorthPoint hcard) := by
  intro t
  rw [spherePinchedLoop_eq_ptNorthPole_iff]
  constructor
  · intro ht
    have htmem : t ∈ P.cubeNorthFiber := (P.cubeNorthFiber_spec t).mpr ht
    have heq := P.eq_singletonCubePoint_of_mem_cubeNorthFiber hcard htmem
    subst t
    rfl
  · intro ht
    have heq : t = P.singletonCubePoint hcard := by
      apply cubeToDiagonalDomain_injective (d := d)
      simpa [singletonNorthPoint] using ht
    subst t
    exact P.singletonCubePoint_loop_eq_ptNorthPole hcard

theorem cubePoint_mem_singletonCap_of_rescaled_norm_le
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (t : I^(Fin d)) (ht : ‖rescaledCubeAt (P.singletonNorthPoint hcard) r t‖ ≤ 1) :
    cubeToDiagonalDomain t ∈ ball (P.singletonNorthPoint hcard) R := by
  rw [mem_ball, dist_eq_norm]
  rw [← add_smul_rescaledCubeAt hr.ne' t, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left ht hr.le).trans_lt (by simpa using hrR)

/-- On the protected source ball, the pinched sphere map is exactly the
nonlinear local bubble in north stereographic coordinates. -/
theorem spherePinchedLoop_eq_localBubbleCore
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (t : I^(Fin d))
    (hcap : -(1 / 4) ≤ vertC (P.ambient (cubeToDiagonalDomain t))) :
    spherePinchedLoop P.loop (localBubbleGain c * r⁻¹)
        (mul_pos (localBubbleGain_pos hc) (inv_pos.mpr hr)) t =
      localBubbleCore P.singletonChartMap (P.singletonNorthPoint hcard)
        (P.singletonChartDerivative hcard) r c 0
        (rescaledCubeAt (P.singletonNorthPoint hcard) r t) := by
  have hz : -1 < vertC (P.loop t : E) := by
    change -1 < vertC (P.ambient (cubeToDiagonalDomain t))
    linarith
  rw [spherePinchedLoop_eq_diagonalGeneratorMap P.loop
    (mul_pos (localBubbleGain_pos hc) (inv_pos.mpr hr)) t hz]
  unfold localBubbleCore
  rw [localLinearInterpolation_zero]
  unfold rescaledLocalMap
  rw [add_smul_rescaledCubeAt hr.ne' t]
  rw [singletonChartMap, Function.comp_apply,
    globalNorthStereoChart_eq_northStereoChart hcap]
  simp only [P.loop_apply, P.sphereMap_coe]
  congr 1
  rw [smul_smul]

/-- Radial localization turns the globally pinched loop into exactly the
transported nonlinear local bubble. -/
theorem scaledLocalizedPinched_eq_transportedLocalBubbleLoop_zero
    (P : SmoothRegularLoop d) (hcard : P.cubeNorthFiber.card = 1)
    {r c R : ℝ} (hr : 0 < r) (hc : 0 < c) (hrR : r < R)
    (hcap : ∀ y ∈ ball (P.singletonNorthPoint hcard) R,
      -(1 / 4) ≤ vertC (P.ambient y))
    (hannulus : ∀ (s : I) (x : D),
      1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
        localBubbleCore P.singletonChartMap (P.singletonNorthPoint hcard)
          (P.singletonChartDerivative hcard) r c s x = southPole d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt (P.singletonNorthPoint hcard) r t‖) :
    let a := localBubbleGain c * r⁻¹
    let ha : 0 < a := mul_pos (localBubbleGain_pos hc) (inv_pos.mpr hr)
    let fiber := P.hasRadialNorthFiber_spherePinchedLoop hcard a ha
    scaledRadialBubbleLocalizedLoop
        (spherePinchedLoop P.loop a ha) (P.singletonNorthPoint hcard)
        r hr fiber =
      transportedLocalBubbleLoop P.singletonChartMap
        (P.singletonNorthPoint hcard) (P.singletonChartDerivative hcard)
        r c P.contDiff_singletonChartMap.continuous hannulus hboundary 0 := by
  dsimp only
  let a : ℝ := localBubbleGain c * r⁻¹
  have ha : 0 < a := mul_pos (localBubbleGain_pos hc) (inv_pos.mpr hr)
  let p := spherePinchedLoop P.loop a ha
  let q := P.singletonNorthPoint hcard
  let fiber : HasRadialNorthFiber p q :=
    P.hasRadialNorthFiber_spherePinchedLoop hcard a ha
  apply GenLoop.ext
  intro t
  rw [transportedLocalBubbleLoop_apply]
  let x := rescaledCubeAt q r t
  have hdist : ‖cubeToDiagonalDomain t - q‖ = r * ‖x‖ := by
    exact norm_cube_sub_eq_mul_norm_rescaledCubeAt hr t
  by_cases hx : ‖x‖ < 1 / 2
  · have hhalf : ‖cubeToDiagonalDomain t - q‖ ≤ r / 2 := by
      rw [hdist]
      nlinarith
    rw [scaledRadialBubbleLocalizedLoop_eq_of_norm_le_half
      p q r hr fiber hhalf]
    have hxone : ‖rescaledCubeAt q r t‖ ≤ 1 := by
      change ‖x‖ ≤ 1
      linarith
    have hcap_t := hcap _
      (P.cubePoint_mem_singletonCap_of_rescaled_norm_le hcard hr hrR t hxone)
    change p t = localBubbleMap P.singletonChartMap q
      (P.singletonChartDerivative hcard) r c 0 x
    rw [show p t = localBubbleCore P.singletonChartMap q
        (P.singletonChartDerivative hcard) r c 0 x by
      exact P.spherePinchedLoop_eq_localBubbleCore hcard hr hc t hcap_t]
    exact (localBubbleMap_of_norm_le P.singletonChartMap q
      (P.singletonChartDerivative hcard) r c 0 hxone).symm
  · have hxhalf : 1 / 2 ≤ ‖x‖ := le_of_not_gt hx
    rw [localBubbleMap_eq_southPole_of_half_le hannulus 0 hxhalf]
    by_cases hthree : 3 * r / 4 ≤ ‖cubeToDiagonalDomain t - q‖
    · exact scaledRadialBubbleLocalizedLoop_eq_southPole_of_three_quarters_le_norm
        p q r hr fiber hthree
    · have hxthree : ‖x‖ < 3 / 4 := by
        rw [hdist] at hthree
        have := lt_of_not_ge hthree
        nlinarith
      have hxone : ‖rescaledCubeAt q r t‖ ≤ 1 := by
        change ‖x‖ ≤ 1
        linarith
      have hcap_t := hcap _
        (P.cubePoint_mem_singletonCap_of_rescaled_norm_le hcard hr hrR t hxone)
      have hp : p t = southPole d := by
        rw [show p t = localBubbleCore P.singletonChartMap q
            (P.singletonChartDerivative hcard) r c 0 x by
          exact P.spherePinchedLoop_eq_localBubbleCore hcard hr hc t hcap_t]
        exact hannulus 0 x hxhalf (by linarith)
      let data := scaledRadialBubbleLocalizationData p q r hr fiber
      change data.loop t = southPole d
      exact data.map_eq_base_of_map_eq_base hp

/-- All geometric steps common to the positive and negative orientation
branches. -/
theorem homotopic_standard_of_singleton
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    {G : D →L[ℝ] D}
    (hpath : ContinuousLinearMapInvertiblePath
      (P.singletonChartDerivative hcard) G)
    (hGnorm : ∀ x : D, ‖G x‖ = ‖x‖)
    {target : Ω^ (Fin d) (UnitSphere E) (southPole d)}
    (htarget : ∀ hend :
        ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
          1 / 2 ≤ ‖G
            (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖,
      affineBubbleLoop G (diagonalCubeCenterAmbient d) hend = target) :
    GenLoop.Homotopic P.loop target := by
  obtain ⟨m, hm, hmhalf, hq₀, hq₁⟩ :=
    P.exists_singletonInteriorMargin hd hcard
  obtain ⟨R, hR, hcap⟩ := P.exists_singletonNorthernCapRadius hcard
  obtain ⟨b, hb, hpathLower⟩ :=
    exists_pos_mul_norm_le_of_continuousLinearMapInvertiblePath hpath
  let upper : ℝ := min R (min m (4 * b * m))
  have h4bm : 0 < 4 * b * m := by positivity
  have hupper : 0 < upper := lt_min hR (lt_min hm h4bm)
  have hLdet : (P.singletonChartDerivative hcard).det ≠ 0 := by
    simpa using hpath.choose_spec (0 : I)
  obtain ⟨c, hc, hc_one, r, hr, hrupper, hL, hrem, hannulus⟩ :=
    exists_localBubble_parameters_lt_one
      (P.singletonChartMap_singletonNorthPoint hcard)
      (P.hasFDerivAt_singletonChartMap hcard) hLdet hupper
  have hrR : r < R := hrupper.trans_le (min_le_left _ _)
  have hrm : r < m := hrupper.trans_le
    ((min_le_right R _).trans (min_le_left _ _))
  have hr4bm : r < 4 * b * m := hrupper.trans_le
    ((min_le_right R _).trans (min_le_right _ _))
  let α : ℝ := localBubbleGain c * r⁻¹
  have hα : 0 < α := mul_pos (localBubbleGain_pos hc) (inv_pos.mpr hr)
  have hcr : c * r ≤ r := by
    simpa using mul_le_mul_of_nonneg_right hc_one hr.le
  have hden : 0 < c * r := mul_pos hc hr
  have hαeq : α = 2 / (c * r) := by
    dsimp only [α, localBubbleGain]
    field_simp [hc.ne', hr.ne']
  have hαone : 1 ≤ α := by
    rw [hαeq, le_div_iff₀ hden]
    nlinarith
  have hαbm : 1 / 2 ≤ α * b * m := by
    rw [hαeq]
    rw [show (2 / (c * r)) * b * m = (2 * b * m) / (c * r) by ring]
    rw [le_div_iff₀ hden]
    nlinarith
  have hαm : 1 / 2 ≤ α * m := by
    rw [hαeq]
    rw [show (2 / (c * r)) * m = (2 * m) / (c * r) by ring]
    rw [le_div_iff₀ hden]
    nlinarith
  have hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt (P.singletonNorthPoint hcard) r t‖ := by
    intro t ht
    rw [norm_rescaledCubeAt hr]
    have hmargin : m ≤ ‖cubeToDiagonalDomain t -
        P.singletonNorthPoint hcard‖ :=
      le_norm_cube_sub_of_mem_boundary hm.le hq₀ hq₁ ht
    calc
      1 / 2 ≤ 1 := by norm_num
      _ ≤ r⁻¹ * m := by
        rw [← div_eq_inv_mul]
        exact ((lt_div_iff₀ hr).mpr (by simpa using hrm)).le
      _ ≤ r⁻¹ * ‖cubeToDiagonalDomain t -
          P.singletonNorthPoint hcard‖ :=
        mul_le_mul_of_nonneg_left hmargin (inv_nonneg.mpr hr.le)
  have hstart : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖(α • P.singletonChartDerivative hcard)
        (cubeToDiagonalDomain t - P.singletonNorthPoint hcard)‖ := by
    intro t ht
    let v : D := cubeToDiagonalDomain t - P.singletonNorthPoint hcard
    have hmv : m ≤ ‖v‖ :=
      le_norm_cube_sub_of_mem_boundary hm.le hq₀ hq₁ ht
    have hbv := hpathLower (0 : I) v
    have hbv' : b * ‖v‖ ≤ ‖P.singletonChartDerivative hcard v‖ := by
      simpa using hbv
    change 1 / 2 ≤ ‖α • P.singletonChartDerivative hcard v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    calc
      1 / 2 ≤ α * (b * m) := by simpa [mul_assoc] using hαbm
      _ ≤ α * (b * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmv hb.le) hα.le
      _ ≤ α * ‖P.singletonChartDerivative hcard v‖ :=
        mul_le_mul_of_nonneg_left hbv' hα.le
  let ha : 0 < α := hα
  let pinched := spherePinchedLoop P.loop α ha
  let fiber : HasRadialNorthFiber pinched (P.singletonNorthPoint hcard) :=
    P.hasRadialNorthFiber_spherePinchedLoop hcard α ha
  have Hpinch : GenLoop.Homotopic P.loop pinched :=
    homotopic_spherePinchedLoop P.loop α ha
  have Hlocal : GenLoop.Homotopic pinched
      (scaledRadialBubbleLocalizedLoop pinched
        (P.singletonNorthPoint hcard) r hr fiber) :=
    homotopic_scaledRadialBubbleLocalizedLoop pinched
      (P.singletonNorthPoint hcard) r hr fiber
  have hlocalized := P.scaledLocalizedPinched_eq_transportedLocalBubbleLoop_zero
    hcard hr hc hrR hcap hannulus hboundary
  change scaledRadialBubbleLocalizedLoop pinched
      (P.singletonNorthPoint hcard) r hr fiber = _ at hlocalized
  rw [hlocalized] at Hlocal
  have Hbubble := transportedLocalBubbleLoop_homotopic
    P.singletonChartMap (P.singletonNorthPoint hcard)
    (P.singletonChartDerivative hcard) r c
    P.contDiff_singletonChartMap.continuous hannulus hboundary
  have haffine : transportedLocalBubbleLoop P.singletonChartMap
      (P.singletonNorthPoint hcard) (P.singletonChartDerivative hcard)
      r c P.contDiff_singletonChartMap.continuous hannulus hboundary 1 =
      affineBubbleLoop (α • P.singletonChartDerivative hcard)
        (P.singletonNorthPoint hcard) hstart := by
    apply transportedLocalBubbleLoop_one_eq_affineBubbleLoop
      P.singletonChartMap (P.singletonNorthPoint hcard)
      (P.singletonChartDerivative hcard) hr hc
      P.contDiff_singletonChartMap.continuous hannulus hboundary hL
  rw [haffine] at Hbubble
  have hend : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖G
        (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖ := by
    intro t ht
    rw [hGnorm]
    exact diagonalCubeCenter_one_boundary t ht
  have Hstandard := affineBubbleLoop_homotopic_standard
    hm hmhalf hq₀ hq₁ hα hαone hαbm hαm hpath hpathLower hGnorm
    hstart hend
  have Hend : affineBubbleLoop G (diagonalCubeCenterAmbient d) hend = target :=
    htarget hend
  rw [Hend] at Hstandard
  exact Hpinch.trans (Hlocal.trans (Hbubble.trans Hstandard))

/-- A singleton regular loop with positive Jacobian is homotopic to the
explicit diagonal generator. -/
theorem homotopic_diagonalGeneratorLoop_of_singletonJacobian_pos
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hpos : 0 < P.singletonJacobian hcard) :
    GenLoop.Homotopic P.loop (diagonalGeneratorLoop d) := by
  apply P.homotopic_standard_of_singleton hd hcard
  · exact continuousLinearMap_invertiblePath_one_of_det_pos
      (P.singletonChartDerivative hcard)
      (P.singletonChartDerivative_det_pos hcard hpos)
  · intro x
    rw [one_apply_eq_self]
  · intro hend
    exact affineBubbleLoop_one_eq_diagonalGeneratorLoop hend

/-- A singleton regular loop with negative Jacobian is homotopic to the
coordinate-reflected generator, hence to the explicit inverse generator. -/
theorem homotopic_diagonalGeneratorInverseLoop_of_singletonJacobian_neg
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1)
    (hneg : P.singletonJacobian hcard < 0) :
    GenLoop.Homotopic P.loop (diagonalGeneratorInverseLoop hd) := by
  apply P.homotopic_standard_of_singleton hd hcard
  · exact continuousLinearMap_invertiblePath_reflection_of_det_neg hd
      (P.singletonChartDerivative hcard)
      (P.singletonChartDerivative_det_neg hcard hneg)
  · exact norm_euclideanAxisReflection hd
  · intro hend
    exact affineBubbleLoop_reflection_eq_diagonalGeneratorInverseLoop hd hend

/-- The completed signed local normal form for every singleton regular
fiber. -/
theorem hasSignedLocalNormalForm
    (P : SmoothRegularLoop d) (hd : 0 < d)
    (hcard : P.cubeNorthFiber.card = 1) :
    P.HasSignedLocalNormalForm hd hcard := by
  constructor
  · exact P.homotopic_diagonalGeneratorLoop_of_singletonJacobian_pos
      hd hcard
  · exact P.homotopic_diagonalGeneratorInverseLoop_of_singletonJacobian_neg
      hd hcard

/-- The singleton local-normal-form principle holds in every positive
dimension. -/
theorem singletonLocalNormalFormPrinciple (d : ℕ) :
    SingletonLocalNormalFormPrinciple d := by
  intro hd P hcard
  exact P.hasSignedLocalNormalForm hd hcard

end SmoothRegularLoop

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
