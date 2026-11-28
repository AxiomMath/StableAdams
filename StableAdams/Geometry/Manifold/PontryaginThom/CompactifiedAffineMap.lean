module

public import StableAdams.Geometry.Manifold.PontryaginThom.LocalLinearization
public import StableAdams.Geometry.Manifold.PontryaginThom.LinearOrientationPath
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Affine compactified bubbles

This file packages the elementary homotopies between compactified affine
maps.  The only boundary hypothesis is the quantitative condition which puts
the affine argument in the constant southern region of
`diagonalGeneratorMap`.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

/-- Cube coordinates centred at `q` and rescaled by `r`. -/
def rescaledCubeAt (q : D) (r : ℝ) (t : I^(Fin d)) : D :=
  r⁻¹ • (cubeToDiagonalDomain t - q)

theorem continuous_rescaledCubeAt (q : D) (r : ℝ) :
    Continuous (rescaledCubeAt q r) := by
  unfold rescaledCubeAt
  have hc : Continuous (fun _ : I^(Fin d) => (r⁻¹ : ℝ)) := continuous_const
  exact hc.smul
    ((continuous_cubeToDiagonalDomain (d := d)).sub continuous_const)

theorem norm_rescaledCubeAt {q : D} {r : ℝ} (hr : 0 < r)
    (t : I^(Fin d)) :
    ‖rescaledCubeAt q r t‖ = r⁻¹ * ‖cubeToDiagonalDomain t - q‖ := by
  rw [rescaledCubeAt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]

theorem add_smul_rescaledCubeAt {q : D} {r : ℝ} (hr : r ≠ 0)
    (t : I^(Fin d)) :
    q + r • rescaledCubeAt q r t = cubeToDiagonalDomain t := by
  unfold rescaledCubeAt
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  abel

theorem norm_cube_sub_eq_mul_norm_rescaledCubeAt
    {q : D} {r : ℝ} (hr : 0 < r) (t : I^(Fin d)) :
    ‖cubeToDiagonalDomain t - q‖ = r * ‖rescaledCubeAt q r t‖ := by
  rw [← add_smul_rescaledCubeAt hr.ne' t, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr]

def rescaledCubeCM (q : D) (r : ℝ) : C(I^(Fin d), D) :=
  ⟨rescaledCubeAt q r, continuous_rescaledCubeAt q r⟩

/-- Transport the protected local bubble to the cube by the affine source
coordinate `r⁻¹ (t-q)`. -/
def transportedLocalBubbleLoop
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (s : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c s x = southPole d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt q r t‖)
    (s : I) : Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  ⟨(protectedLocalBubbleCM f q L r c hf hannulus s).comp
      (rescaledCubeCM q r),
    fun t ht => localBubbleMap_eq_southPole_of_half_le
      hannulus s (hboundary t ht)⟩

@[simp] theorem transportedLocalBubbleLoop_apply
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (s : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c s x = southPole d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt q r t‖)
    (s : I) (t : I^(Fin d)) :
    transportedLocalBubbleLoop f q L r c hf hannulus hboundary s t =
      localBubbleMap f q L r c s (rescaledCubeAt q r t) :=
  rfl

/-- The protected local linearization homotopy remains based after transport
to a sufficiently interior cube point. -/
theorem transportedLocalBubbleLoop_homotopic
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (s : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c s x = southPole d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt q r t‖) :
    GenLoop.Homotopic
      (transportedLocalBubbleLoop f q L r c hf hannulus hboundary 0)
      (transportedLocalBubbleLoop f q L r c hf hannulus hboundary 1) := by
  refine ⟨{
    toFun := fun z => protectedLocalBubbleHomotopy
      f q L r c hf hannulus (z.1, rescaledCubeAt q r z.2)
    continuous_toFun := ?_
    map_zero_left := by intro t; rfl
    map_one_left := by intro t; rfl
    prop' := ?_ }⟩
  · have h₁ : Continuous (fun z : I × I^(Fin d) => z.1) := continuous_fst
    have h₂ : Continuous (fun z : I × I^(Fin d) =>
        rescaledCubeAt q r z.2) :=
      (continuous_rescaledCubeAt q r).comp continuous_snd
    have hpair : Continuous (fun z : I × I^(Fin d) =>
        (z.1, rescaledCubeAt q r z.2)) := h₁.prodMk h₂
    exact (protectedLocalBubbleHomotopy (d := d)
      f q L r c hf hannulus).continuous_toFun.comp hpair
  · intro s t ht
    change localBubbleMap f q L r c s (rescaledCubeAt q r t) =
      localBubbleMap f q L r c 0 (rescaledCubeAt q r t)
    rw [localBubbleMap_eq_southPole_of_half_le hannulus s (hboundary t ht),
      localBubbleMap_eq_southPole_of_half_le hannulus 0 (hboundary t ht)]

/-- A compactified affine map on the cube. -/
def affineBubbleMap (A : D →L[ℝ] D) (q : D) (t : I^(Fin d)) :
    UnitSphere E :=
  diagonalGeneratorMap d (A (cubeToDiagonalDomain t - q))

theorem continuous_affineBubbleMap (A : D →L[ℝ] D) (q : D) :
    Continuous (affineBubbleMap A q) := by
  apply continuous_diagonalGeneratorMap.comp
  exact A.continuous.comp (continuous_cubeToDiagonalDomain.sub continuous_const)

/-- Bundle an affine bubble as a cubical loop once its boundary is known to
land in the southern plateau. -/
def affineBubbleLoop (A : D →L[ℝ] D) (q : D)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖A (cubeToDiagonalDomain t - q)‖) :
    Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  ⟨⟨affineBubbleMap A q, continuous_affineBubbleMap A q⟩,
    fun t ht => diagonalGeneratorMap_eq_southPole_of_norm_ge
      (hboundary t ht)⟩

@[simp] theorem affineBubbleLoop_apply
    (A : D →L[ℝ] D) (q : D)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖A (cubeToDiagonalDomain t - q)‖)
    (t : I^(Fin d)) :
    affineBubbleLoop A q hboundary t =
      diagonalGeneratorMap d (A (cubeToDiagonalDomain t - q)) :=
  rfl

/-- The derivative endpoint of a transported local bubble is the direct
compactified affine map. -/
theorem transportedLocalBubbleLoop_one_eq_affineBubbleLoop
    (f : D → D) (q : D) (L : D →L[ℝ] D) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hf : Continuous f)
    (hannulus : ∀ (s : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c s x = southPole d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖rescaledCubeAt q r t‖)
    (hL : ∀ x : D, c * ‖x‖ ≤ ‖L x‖)
    (hAffineBoundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖((localBubbleGain c * r⁻¹) • L)
        (cubeToDiagonalDomain t - q)‖) :
    transportedLocalBubbleLoop f q L r c hf hannulus hboundary 1 =
      affineBubbleLoop ((localBubbleGain c * r⁻¹) • L) q
        hAffineBoundary := by
  apply GenLoop.ext
  intro t
  rw [transportedLocalBubbleLoop_apply,
    localBubbleMap_one_eq_derivativeLinearBubble, affineBubbleLoop_apply]
  let x := rescaledCubeAt q r t
  have harg : ((localBubbleGain c * r⁻¹) • L)
      (cubeToDiagonalDomain t - q) = localBubbleGain c • L x := by
    dsimp only [x, rescaledCubeAt]
    simp only [smul_apply, map_smul, smul_smul]
  rw [harg]
  by_cases hx : ‖x‖ ≤ 1
  · rw [derivativeLinearBubble, ite_eq_left (by simpa [x] using hx)]
  · rw [derivativeLinearBubble, ite_eq_right (by simpa [x] using hx)]
    apply (diagonalGeneratorMap_eq_southPole_of_norm_ge ?_).symm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (localBubbleGain_pos hc)]
    have hxone : 1 < ‖x‖ := lt_of_not_ge hx
    calc
      1 / 2 ≤ 2 * ‖x‖ := by nlinarith [norm_nonneg x]
      _ = localBubbleGain c * (c * ‖x‖) := by
        unfold localBubbleGain
        field_simp [hc.ne']
      _ ≤ localBubbleGain c * ‖L x‖ :=
        mul_le_mul_of_nonneg_left (hL x) (localBubbleGain_pos hc).le

/-- Simultaneously varying the invertible affine part and the centre gives a
based homotopy whenever every boundary slice stays in the southern plateau. -/
theorem affineBubbleLoop_homotopic
    {A₀ A₁ : D →L[ℝ] D} {q₀ q₁ : D}
    (pA : Path A₀ A₁) (pq : Path q₀ q₁)
    (hboundary : ∀ (s : I) (t : I^(Fin d)),
      t ∈ Cube.boundary (Fin d) →
        1 / 2 ≤ ‖pA s (cubeToDiagonalDomain t - pq s)‖) :
    GenLoop.Homotopic
      (affineBubbleLoop A₀ q₀ (fun t ht => by
        simpa using hboundary 0 t ht))
      (affineBubbleLoop A₁ q₁ (fun t ht => by
        simpa using hboundary 1 t ht)) := by
  refine ⟨{
    toFun := fun z =>
      diagonalGeneratorMap d
        (pA z.1 (cubeToDiagonalDomain z.2 - pq z.1))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply continuous_diagonalGeneratorMap.comp
    exact (pA.continuous.comp continuous_fst).clm_apply
      ((continuous_cubeToDiagonalDomain.comp continuous_snd).sub
        (pq.continuous.comp continuous_fst))
  · intro t
    simp
  · intro t
    simp
  · intro s t ht
    change diagonalGeneratorMap d
      (pA s (cubeToDiagonalDomain t - pq s)) =
        affineBubbleLoop A₀ q₀ _ t
    rw [diagonalGeneratorMap_eq_southPole_of_norm_ge
      (hboundary s t ht)]
    exact (affineBubbleLoop A₀ q₀ _).2 t ht |>.symm

/-- The ambient Euclidean point represented by the centre of the cube. -/
def diagonalCubeCenterAmbient (d : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  cubeToDiagonalDomain (diagonalCubeCenter d)

@[simp] theorem diagonalCubeCenterAmbient_apply (i : Fin d) :
    diagonalCubeCenterAmbient d i = 1 / 2 :=
  rfl

theorem cube_sub_diagonalCubeCenterAmbient (t : I^(Fin d)) :
    cubeToDiagonalDomain t - diagonalCubeCenterAmbient d =
      diagonalCenteredCube t := by
  ext i
  rfl

/-- Coordinatewise distance from all faces controls Euclidean distance from
the cubical boundary. -/
theorem le_norm_cube_sub_of_mem_boundary
    {q : D} {m : ℝ} (hm : 0 ≤ m)
    (hq₀ : ∀ i : Fin d, m ≤ q i)
    (hq₁ : ∀ i : Fin d, m ≤ 1 - q i)
    {t : I^(Fin d)} (ht : t ∈ Cube.boundary (Fin d)) :
    m ≤ ‖cubeToDiagonalDomain t - q‖ := by
  obtain ⟨i, hi | hi⟩ := ht
  · have hcoord := PiLp.norm_apply_le (cubeToDiagonalDomain t - q) i
    rw [PiLp.sub_apply, cubeToDiagonalDomain_apply, hi, Set.Icc.coe_zero,
      zero_sub, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hm.trans (hq₀ i))]
      at hcoord
    exact (hq₀ i).trans hcoord
  · have hcoord := PiLp.norm_apply_le (cubeToDiagonalDomain t - q) i
    have hnonneg : 0 ≤ 1 - q i := hm.trans (hq₁ i)
    rw [PiLp.sub_apply, cubeToDiagonalDomain_apply, hi, Set.Icc.coe_one,
      Real.norm_eq_abs, abs_of_nonneg hnonneg] at hcoord
    exact (hq₁ i).trans hcoord

/-- The straight path between two points in a real normed vector space. -/
def straightPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) : Path x y where
  toFun s := (1 - (s : ℝ)) • x + (s : ℝ) • y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp] theorem straightPath_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (s : I) :
    straightPath x y s = (1 - (s : ℝ)) • x + (s : ℝ) • y :=
  rfl

/-- A lower face margin is preserved while a point is moved linearly to the
cube centre. -/
theorem le_straightPath_center_coord
    {q : D} {m : ℝ} (hm : 0 ≤ m) (hmhalf : m ≤ 1 / 2)
    (hq : ∀ i : Fin d, m ≤ q i) (s : I) (i : Fin d) :
    m ≤ straightPath q (diagonalCubeCenterAmbient d) s i := by
  rw [straightPath_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply,
    diagonalCubeCenterAmbient_apply, smul_eq_mul]
  have hs₀ : 0 ≤ (s : ℝ) := s.property.1
  have hs₁ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  nlinarith [mul_le_mul_of_nonneg_left (hq i) hs₁,
    mul_le_mul_of_nonneg_left hmhalf hs₀]

/-- An upper face margin is preserved while a point is moved linearly to the
cube centre. -/
theorem le_one_sub_straightPath_center_coord
    {q : D} {m : ℝ} (hm : 0 ≤ m) (hmhalf : m ≤ 1 / 2)
    (hq : ∀ i : Fin d, m ≤ 1 - q i) (s : I) (i : Fin d) :
    m ≤ 1 - straightPath q (diagonalCubeCenterAmbient d) s i := by
  rw [straightPath_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply,
    diagonalCubeCenterAmbient_apply, smul_eq_mul]
  have hs₀ : 0 ≤ (s : ℝ) := s.property.1
  have hs₁ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  nlinarith [mul_le_mul_of_nonneg_left (hq i) hs₁,
    mul_le_mul_of_nonneg_left hmhalf hs₀]

theorem diagonalCubeCenter_one_boundary
    (t : I^(Fin d)) (ht : t ∈ Cube.boundary (Fin d)) :
    1 / 2 ≤ ‖(1 : D →L[ℝ] D)
      (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖ := by
  rw [one_apply_eq_self, cube_sub_diagonalCubeCenterAmbient]
  exact diagonalCenteredCube_norm_ge_half_of_mem_boundary ht

/-- Normalize a compactified affine bubble along an invertible linear path,
then move its centre to the cube centre and remove the remaining positive
scale. -/
theorem affineBubbleLoop_homotopic_standard
    {L G : D →L[ℝ] D} {q : D} {m α b : ℝ}
    (hm : 0 < m) (hmhalf : m ≤ 1 / 2)
    (hq₀ : ∀ i : Fin d, m ≤ q i)
    (hq₁ : ∀ i : Fin d, m ≤ 1 - q i)
    (hα : 0 < α) (hαone : 1 ≤ α)
    (hαbm : 1 / 2 ≤ α * b * m)
    (hαm : 1 / 2 ≤ α * m)
    (hpath : ContinuousLinearMapInvertiblePath L G)
    (hb : ∀ (s : I) (x : D), b * ‖x‖ ≤ ‖hpath.choose s x‖)
    (hGnorm : ∀ x : D, ‖G x‖ = ‖x‖)
    (hstart : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖(α • L) (cubeToDiagonalDomain t - q)‖)
    (hend : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖G (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖) :
    GenLoop.Homotopic
      (affineBubbleLoop (α • L) q hstart)
      (affineBubbleLoop G (diagonalCubeCenterAmbient d) hend) := by
  have hbpos : 0 < b := by
    by_contra hbnot
    have hble : b ≤ 0 := le_of_not_gt hbnot
    have : α * b * m ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hα.le hble) hm.le
    linarith
  let pScaled : Path (α • L) (α • G) := {
    toFun s := α • hpath.choose s
    continuous_toFun := by
      have hc : Continuous (fun _ : I => α) := continuous_const
      exact hc.smul hpath.choose.continuous
    source' := by simp
    target' := by simp }
  have hbScaled : ∀ (s : I) (t : I^(Fin d)),
      t ∈ Cube.boundary (Fin d) →
        1 / 2 ≤ ‖pScaled s (cubeToDiagonalDomain t - (Path.refl q) s)‖ := by
    intro s t ht
    let v : D := cubeToDiagonalDomain t - q
    have hmv : m ≤ ‖v‖ := le_norm_cube_sub_of_mem_boundary
      hm.le hq₀ hq₁ ht
    have hbv : b * ‖v‖ ≤ ‖hpath.choose s v‖ := hb s v
    change 1 / 2 ≤ ‖α • hpath.choose s v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    calc
      1 / 2 ≤ α * (b * m) := by simpa [mul_assoc] using hαbm
      _ ≤ α * (b * ‖v‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmv hbpos.le) hα.le
      _ ≤ α * ‖hpath.choose s v‖ :=
        mul_le_mul_of_nonneg_left hbv hα.le
  have Hlinear := affineBubbleLoop_homotopic pScaled (Path.refl q) hbScaled
  let pq := straightPath q (diagonalCubeCenterAmbient d)
  have hbCenter : ∀ (s : I) (t : I^(Fin d)),
      t ∈ Cube.boundary (Fin d) →
        1 / 2 ≤ ‖(Path.refl (α • G)) s
          (cubeToDiagonalDomain t - pq s)‖ := by
    intro s t ht
    have hq₀s : ∀ i : Fin d, m ≤ pq s i :=
      le_straightPath_center_coord hm.le hmhalf hq₀ s
    have hq₁s : ∀ i : Fin d, m ≤ 1 - pq s i :=
      le_one_sub_straightPath_center_coord hm.le hmhalf hq₁ s
    have hmv : m ≤ ‖cubeToDiagonalDomain t - pq s‖ :=
      le_norm_cube_sub_of_mem_boundary hm.le hq₀s hq₁s ht
    change 1 / 2 ≤ ‖α • G (cubeToDiagonalDomain t - pq s)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, hGnorm]
    exact hαm.trans (mul_le_mul_of_nonneg_left hmv hα.le)
  have Hcenter := affineBubbleLoop_homotopic
    (Path.refl (α • G)) pq hbCenter
  let pScale := straightPath (α • G) G
  have hbScale : ∀ (s : I) (t : I^(Fin d)),
      t ∈ Cube.boundary (Fin d) →
        1 / 2 ≤ ‖pScale s
          (cubeToDiagonalDomain t - (Path.refl (diagonalCubeCenterAmbient d)) s)‖ := by
    intro s t ht
    let v : D := cubeToDiagonalDomain t - diagonalCubeCenterAmbient d
    let scale : ℝ := (1 - (s : ℝ)) * α + (s : ℝ)
    have hs₀ : 0 ≤ (s : ℝ) := s.property.1
    have hs₁ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    have hscale : 1 ≤ scale := by
      dsimp only [scale]
      nlinarith [mul_le_mul_of_nonneg_left hαone hs₁]
    have hpv : pScale s v = scale • G v := by
      dsimp only [pScale]
      rw [straightPath_apply]
      dsimp only [scale]
      rw [add_apply, smul_apply,
        smul_apply]
      rw [show (((s : ℝ) • G) v) = (s : ℝ) • G v by rfl]
      module
    change 1 / 2 ≤ ‖pScale s v‖
    rw [hpv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hscale),
      hGnorm]
    have hv : 1 / 2 ≤ ‖v‖ := by
      dsimp only [v]
      rw [cube_sub_diagonalCubeCenterAmbient]
      exact diagonalCenteredCube_norm_ge_half_of_mem_boundary ht
    exact hv.trans (by nlinarith [norm_nonneg v])
  have Hscale := affineBubbleLoop_homotopic pScale
    (Path.refl (diagonalCubeCenterAmbient d)) hbScale
  simpa using Hlinear.trans (Hcenter.trans Hscale)

/-- The identity affine bubble at the cube centre is exactly the chosen
generator. -/
theorem affineBubbleLoop_one_eq_diagonalGeneratorLoop
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖(1 : D →L[ℝ] D)
        (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖) :
    affineBubbleLoop (1 : D →L[ℝ] D) (diagonalCubeCenterAmbient d)
        hboundary = diagonalGeneratorLoop d := by
  apply GenLoop.ext
  intro t
  rw [affineBubbleLoop_apply, diagonalGeneratorLoop_apply,
    one_apply_eq_self, cube_sub_diagonalCubeCenterAmbient]

/-- The reflected affine bubble at the cube centre is exactly the explicit
coordinate-reversed generator. -/
theorem affineBubbleLoop_reflection_eq_diagonalGeneratorInverseLoop
    (hd : 0 < d)
    (hboundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
      1 / 2 ≤ ‖euclideanAxisReflection d hd
        (cubeToDiagonalDomain t - diagonalCubeCenterAmbient d)‖) :
    affineBubbleLoop (euclideanAxisReflection d hd)
        (diagonalCubeCenterAmbient d) hboundary =
      diagonalGeneratorInverseLoop hd := by
  apply GenLoop.ext
  intro t
  rw [affineBubbleLoop_apply]
  simp only [diagonalGeneratorInverseLoop, GenLoop.symmAt, GenLoop.coe_copy,
    diagonalGeneratorLoop_apply]
  congr 1
  ext j
  rw [euclideanAxisReflection_apply]
  by_cases hj : j = (⟨0, hd⟩ : Fin d)
  · subst j
    simp [cubeToDiagonalDomain_apply, diagonalCubeCenterAmbient_apply,
      diagonalCenteredCube_apply]
    ring
  · simp [hj, cubeToDiagonalDomain_apply, diagonalCubeCenterAmbient_apply,
      diagonalCenteredCube_apply]

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
