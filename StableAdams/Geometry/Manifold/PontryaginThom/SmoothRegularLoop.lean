module

public import StableAdams.Geometry.Manifold.PontryaginThom.RegularFiberFinite
public import StableAdams.Geometry.Manifold.PontryaginThom.ThomCollapse
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.FiniteFiberSplit
public import StableAdams.Geometry.Manifold.SmoothApprox.FiniteSetCutoff
public import Std.Internal.Order.Automation
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.CutLocalization
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.MissesPoint
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Smooth cubical sphere loops with a finite regular north fiber

This module packages the analytic data which must survive the finite-fiber cuts:
an everywhere smooth ambient sphere map, its finite *global* north-pole fiber,
and invertibility of the horizontal derivative at every fiber point.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy Filter

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

/-- Analytic data for a smooth cubical loop based at the south pole.  The global
north fiber, rather than only its part in the cube, is stored so that smooth
chord localization is nonvanishing on the whole ambient Euclidean space. -/
structure SmoothRegularLoop (d : ℕ) where
  ambient : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))
  contDiff_ambient : ContDiff ℝ ∞ ambient
  norm_ambient : ∀ x, ‖ambient x‖ = 1
  boundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
    ambient (cubeToDiagonalDomain t) = -eLast d
  northFiber : Finset (EuclideanSpace ℝ (Fin d))
  northFiber_spec : ∀ x, ambient x = eLast d ↔ x ∈ northFiber
  regular : ∀ x ∈ northFiber,
    (fderiv ℝ (fun y => initCLM d (ambient y)) x).det ≠ 0

namespace SmoothRegularLoop

variable (P : SmoothRegularLoop d)

/-! ## Coordinate affine equivalences -/

/-- Scale one coordinate of the underlying product by a nonzero scalar. -/
def coordinateScalePiLinearEquiv (i : Fin d) (a : ℝ) (ha : a ≠ 0) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.piCongrRight fun j =>
    if j = i then LinearEquiv.smulOfNeZero ℝ ℝ a ha else LinearEquiv.refl ℝ ℝ

/-- The coordinate scaling transported to Euclidean space. -/
def coordinateScaleCLE (i : Fin d) (a : ℝ) (ha : a ≠ 0) : D ≃L[ℝ] D :=
  (EuclideanSpace.equiv (Fin d) ℝ).trans
    ((coordinateScalePiLinearEquiv i a ha).toContinuousLinearEquiv |>.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm)

@[simp] lemma coordinateScaleCLE_apply_same (i : Fin d) (a : ℝ) (ha : a ≠ 0)
    (x : D) : coordinateScaleCLE i a ha x i = a * x i := by
  simp [coordinateScaleCLE, coordinateScalePiLinearEquiv]

@[simp] lemma coordinateScaleCLE_apply_of_ne (i : Fin d) (a : ℝ) (ha : a ≠ 0)
    (x : D) {j : Fin d} (hji : j ≠ i) :
    coordinateScaleCLE i a ha x j = x j := by
  simp [coordinateScaleCLE, coordinateScalePiLinearEquiv, hji]

lemma det_coe_continuousLinearEquiv_ne_zero (e : D ≃L[ℝ] D) :
    (e : D →L[ℝ] D).det ≠ 0 := by
  intro hdet
  have hrange : LinearMap.range ((e : D →L[ℝ] D).toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.mpr e.surjective
  have hlt := LinearMap.range_lt_top_of_det_eq_zero
    (f := (e : D →L[ℝ] D).toLinearMap) hdet
  rw [hrange] at hlt
  exact lt_irrefl _ hlt

/-- The left affine reparametrization `x_i ↦ c x_i`. -/
def leftAffineEquiv (i : Fin d) (c : ℝ) (hc : c ≠ 0) : D ≃ D :=
  (coordinateScaleCLE i c hc).toEquiv

/-- The right affine reparametrization `x_i ↦ c + (1-c)x_i`. -/
def rightAffineEquiv (i : Fin d) (c : ℝ) (hc : 1 - c ≠ 0) : D ≃ D where
  toFun x := EuclideanSpace.single i c + coordinateScaleCLE i (1 - c) hc x
  invFun y := (coordinateScaleCLE i (1 - c) hc).symm
    (y - EuclideanSpace.single i c)
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma leftAffineEquiv_apply (i : Fin d) (c : ℝ) (hc : c ≠ 0) (x : D) :
    leftAffineEquiv i c hc x = coordinateScaleCLE i c hc x := rfl

@[simp] lemma rightAffineEquiv_apply (i : Fin d) (c : ℝ) (hc : 1 - c ≠ 0)
    (x : D) :
    rightAffineEquiv i c hc x =
      EuclideanSpace.single i c + coordinateScaleCLE i (1 - c) hc x := rfl

lemma leftAffineEquiv_cube (i : Fin d) (c : ℝ) (hc : c ≠ 0)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : I^(Fin d)) :
    leftAffineEquiv i c hc (cubeToDiagonalDomain t) =
      cubeToDiagonalDomain (leftCutPoint i c t) := by
  ext j
  by_cases hji : j = i
  · subst j
    rw [leftAffineEquiv_apply, coordinateScaleCLE_apply_same,
      cubeToDiagonalDomain_apply, cubeToDiagonalDomain_apply,
      leftCutPoint_coord i c hc0 hc1]
  · rw [leftAffineEquiv_apply, coordinateScaleCLE_apply_of_ne i c hc _ hji,
      cubeToDiagonalDomain_apply, cubeToDiagonalDomain_apply, leftCutPoint,
      Function.update_of_ne hji]

lemma rightAffineEquiv_cube (i : Fin d) (c : ℝ) (hc : 1 - c ≠ 0)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : I^(Fin d)) :
    rightAffineEquiv i c hc (cubeToDiagonalDomain t) =
      cubeToDiagonalDomain (rightCutPoint i c t) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp only [rightAffineEquiv_apply, PiLp.add_apply, PiLp.single_apply,
      ite_eq_left, coordinateScaleCLE_apply_same, cubeToDiagonalDomain_apply,
      rightCutPoint_coord i c hc0 hc1]
  · simp only [rightAffineEquiv_apply, PiLp.add_apply, PiLp.single_apply,
      ite_eq_right hji, zero_add, coordinateScaleCLE_apply_of_ne i (1 - c) hc _ hji,
      cubeToDiagonalDomain_apply, rightCutPoint, Function.update_of_ne hji]

/-- The ambient norm-one map as a map into the metric sphere. -/
def sphereMap (x : D) : UnitSphere E :=
  ⟨P.ambient x, mem_sphere_zero_iff_norm.mpr (P.norm_ambient x)⟩

@[simp] lemma sphereMap_coe (x : D) : (P.sphereMap x : E) = P.ambient x := rfl

lemma continuous_sphereMap : Continuous P.sphereMap :=
  Continuous.subtype_mk P.contDiff_ambient.continuous _

/-- Restriction to the unit cube, packaged as a generalized loop. -/
def loop : Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  ⟨⟨fun t => P.sphereMap (cubeToDiagonalDomain t),
      P.continuous_sphereMap.comp continuous_cubeToDiagonalDomain⟩,
    fun t ht => by
      apply Subtype.ext
      simpa [P.sphereMap_coe, southPole_coe] using P.boundary t ht⟩

@[simp] lemma loop_apply (t : I^(Fin d)) :
    P.loop t = P.sphereMap (cubeToDiagonalDomain t) := rfl

lemma loop_eq_ptNorthPole_iff (t : I^(Fin d)) :
    P.loop t = ptNorthPole ↔ cubeToDiagonalDomain t ∈ P.northFiber := by
  rw [← P.northFiber_spec]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

lemma cubeToDiagonalDomain_injective :
    Function.Injective (cubeToDiagonalDomain (d := d)) := by
  intro s t h
  ext i
  exact congrFun (congrArg WithLp.ofLp h) i

/-- The part of the global north fiber lying in the unit cube. -/
def cubeNorthFiber : Finset (I^(Fin d)) :=
  (Set.Finite.preimage
    (Set.injOn_of_injective (cubeToDiagonalDomain_injective (d := d)))
    P.northFiber.finite_toSet).toFinset

@[simp] lemma mem_cubeNorthFiber (t : I^(Fin d)) :
    t ∈ P.cubeNorthFiber ↔ cubeToDiagonalDomain t ∈ P.northFiber := by
  simp [cubeNorthFiber]

lemma cubeNorthFiber_spec (t : I^(Fin d)) :
    t ∈ P.cubeNorthFiber ↔ P.loop t = ptNorthPole := by
  rw [P.mem_cubeNorthFiber, P.loop_eq_ptNorthPole_iff]

lemma cubeNorthFiber_isAntipode : IsAntipodeFiber P.loop P.cubeNorthFiber := by
  have hpn : ptNorthPole (d := d) = -southPole d := by
    apply Subtype.ext
    simp [ptNorthPole_coe, southPole_coe, coe_neg_sphere]
  intro t
  rw [P.cubeNorthFiber_spec, ← hpn]

/-- A cube fiber with at least two points admits a separating coordinate cut
which avoids the entire global north fiber. -/
theorem exists_smooth_separating_cut
    (hlarge : 1 < P.cubeNorthFiber.card) :
    ∃ (i : Fin d) (c : ℝ) (lo hi : I^(Fin d)),
      lo ∈ P.cubeNorthFiber ∧ hi ∈ P.cubeNorthFiber ∧
      (lo i : ℝ) < c ∧ c < (hi i : ℝ) ∧
      0 < c ∧ c < 1 ∧ SmoothCutAvoids P.northFiber i c := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlarge
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have hi' : (a i : ℝ) ≠ (b i : ℝ) := by
    intro h
    exact hi (Subtype.ext h)
  let coords : Finset ℝ := P.northFiber.image fun q => q i
  have hdense : Dense ((Set.univ : Set ℝ) \ (coords : Set ℝ)) :=
    dense_univ.sdiff_finset coords
  have chooseCut : ∀ {u v : I}, (u : ℝ) < (v : ℝ) →
      ∃ c : ℝ, (u : ℝ) < c ∧ c < (v : ℝ) ∧
        SmoothCutAvoids P.northFiber i c := by
    intro u v huv
    obtain ⟨c, hc, huc, hcv⟩ := hdense.exists_between huv
    refine ⟨c, huc, hcv, ?_⟩
    intro q hq hqc
    exact hc.2 (Finset.mem_image.mpr ⟨q, hq, hqc⟩)
  rcases lt_or_gt_of_ne hi' with hab' | hba'
  · obtain ⟨c, hac, hcb, hcut⟩ := chooseCut hab'
    refine ⟨i, c, a, b, ha, hb, hac, hcb, ?_, ?_, hcut⟩
    · exact lt_of_le_of_lt (unitInterval.nonneg (a i)) hac
    · exact lt_of_lt_of_le hcb (unitInterval.le_one (b i))
  · obtain ⟨c, hbc, hca, hcut⟩ := chooseCut hba'
    refine ⟨i, c, b, a, hb, ha, hbc, hca, ?_, ?_, hcut⟩
    · exact lt_of_le_of_lt (unitInterval.nonneg (b i)) hbc
    · exact lt_of_lt_of_le hca (unitInterval.le_one (a i))

/-! ## Smooth chord localization -/

variable {P : SmoothRegularLoop d} {i : Fin d} {c : ℝ}

/-- The unnormalized chord from `P` toward the south pole. -/
def smoothLocalizedRaw (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ) (x : D) : E :=
  let a := smoothCutParameter P.northFiber i c x
  (1 - a) • P.ambient x + a • (-eLast d)

lemma contDiff_smoothLocalizedRaw (havoid : SmoothCutAvoids P.northFiber i c) :
    ContDiff ℝ ∞ (smoothLocalizedRaw P i c) := by
  unfold smoothLocalizedRaw
  exact (contDiff_const.sub (contDiff_smoothCutParameter _ _ _ havoid)).smul
      P.contDiff_ambient |>.add
    ((contDiff_smoothCutParameter _ _ _ havoid).smul contDiff_const)

lemma smoothLocalizedRaw_ne_zero (havoid : SmoothCutAvoids P.northFiber i c)
    (x : D) : smoothLocalizedRaw P i c x ≠ 0 := by
  apply weightedChord_ne_zero (P.norm_ambient x) (by rw [norm_neg, norm_eLast])
    (smoothCutParameter_nonneg _ _ _ havoid x)
    (smoothCutParameter_le_one _ _ _ havoid x)
  intro hanti
  have hnorth : P.ambient x = eLast d := by simpa using hanti
  exact smoothCutParameter_of_mem ((P.northFiber_spec x).mp hnorth)

/-- The normalized smooth localization. -/
def smoothLocalizedAmbient (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ) (x : D) : E :=
  ‖smoothLocalizedRaw P i c x‖⁻¹ • smoothLocalizedRaw P i c x

lemma contDiff_smoothLocalizedAmbient (havoid : SmoothCutAvoids P.northFiber i c) :
    ContDiff ℝ ∞ (smoothLocalizedAmbient P i c) :=
  contDiff_normalize_comp (contDiff_smoothLocalizedRaw havoid)
    (smoothLocalizedRaw_ne_zero havoid)

lemma norm_smoothLocalizedAmbient (havoid : SmoothCutAvoids P.northFiber i c)
    (x : D) : ‖smoothLocalizedAmbient P i c x‖ = 1 :=
  norm_normalize (smoothLocalizedRaw_ne_zero havoid x)

lemma smoothLocalizedAmbient_eq_north_iff
    (havoid : SmoothCutAvoids P.northFiber i c) (x : D) :
    smoothLocalizedAmbient P i c x = eLast d ↔ P.ambient x = eLast d := by
  constructor
  · intro hloc
    by_contra horig
    have hanti : P.ambient x ≠ -(-eLast d) := by simpa using horig
    have hne := normalize_weightedChord_ne_neg_right
      (P.norm_ambient x) (by rw [norm_neg, norm_eLast])
      (smoothCutParameter_nonneg _ _ _ havoid x)
      (smoothCutParameter_le_one _ _ _ havoid x) hanti
    exact hne (by simpa [smoothLocalizedAmbient, smoothLocalizedRaw] using hloc)
  · intro horig
    have hxF : x ∈ P.northFiber := (P.northFiber_spec x).mp horig
    have ha : smoothCutParameter P.northFiber i c x = 0 :=
      smoothCutParameter_of_mem hxF
    simp [smoothLocalizedAmbient, smoothLocalizedRaw, ha, horig, norm_eLast]

lemma smoothLocalizedAmbient_of_coord_eq
    (havoid : SmoothCutAvoids P.northFiber i c) {x : D} (hx : x i = c) :
    smoothLocalizedAmbient P i c x = -eLast d := by
  have ha : smoothCutParameter P.northFiber i c x = 1 :=
    smoothCutParameter_of_coord_eq havoid hx
  simp [smoothLocalizedAmbient, smoothLocalizedRaw, ha, norm_eLast]

lemma smoothLocalizedAmbient_boundary
    (havoid : SmoothCutAvoids P.northFiber i c) (t : I^(Fin d))
    (ht : t ∈ Cube.boundary (Fin d)) :
    smoothLocalizedAmbient P i c (cubeToDiagonalDomain t) = -eLast d := by
  have hp := P.boundary t ht
  have hraw : smoothLocalizedRaw P i c (cubeToDiagonalDomain t) = -eLast d := by
    rw [smoothLocalizedRaw, hp]
    module
  rw [smoothLocalizedAmbient, hraw, norm_neg, norm_eLast, inv_one, one_smul]

/-- Horizontal coordinates of a smooth regular loop. -/
def horizontal (P : SmoothRegularLoop d) (x : D) : D := initCLM d (P.ambient x)

lemma contDiff_horizontal (P : SmoothRegularLoop d) : ContDiff ℝ ∞ P.horizontal :=
  (initCLM d).contDiff.comp P.contDiff_ambient

lemma initCLM_smoothLocalizedRaw (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (x : D) :
    initCLM d (smoothLocalizedRaw P i c x) =
      (1 - smoothCutParameter P.northFiber i c x) • P.horizontal x := by
  simp [smoothLocalizedRaw, horizontal, initCLM_eLast]

lemma fderiv_initCLM_smoothLocalizedRaw_of_mem
    (havoid : SmoothCutAvoids P.northFiber i c) {x : D} (hx : x ∈ P.northFiber) :
    fderiv ℝ (fun q => initCLM d (smoothLocalizedRaw P i c q)) x =
      fderiv ℝ P.horizontal x := by
  have haDiff : DifferentiableAt ℝ
      (fun q => 1 - smoothCutParameter P.northFiber i c q) x :=
    (contDiff_const.sub (contDiff_smoothCutParameter _ _ _ havoid)).differentiable
      (by simp) |>.differentiableAt
  have hhDiff : DifferentiableAt ℝ P.horizontal x :=
    P.contDiff_horizontal.differentiable (by simp) |>.differentiableAt
  have hfun : (fun q => initCLM d (smoothLocalizedRaw P i c q)) =
      fun q => (1 - smoothCutParameter P.northFiber i c q) • P.horizontal q := by
    funext q
    exact initCLM_smoothLocalizedRaw P i c q
  have ha : smoothCutParameter P.northFiber i c x = 0 :=
    smoothCutParameter_of_mem hx
  have hnorth : P.ambient x = eLast d := (P.northFiber_spec x).mpr hx
  have hh : P.horizontal x = 0 := by simp [horizontal, hnorth, initCLM_eLast]
  rw [hfun, fderiv_fun_smul haDiff hhDiff, ha, sub_zero, one_smul, hh,
    ContinuousLinearMap.smulRight_zero, add_zero]

lemma fderiv_smoothLocalizedHorizontal_of_mem
    (havoid : SmoothCutAvoids P.northFiber i c) {x : D} (hx : x ∈ P.northFiber) :
    fderiv ℝ (fun q => initCLM d (smoothLocalizedAmbient P i c q)) x =
      fderiv ℝ P.horizontal x := by
  have hrawDiff : DifferentiableAt ℝ (smoothLocalizedRaw P i c) x :=
    (contDiff_smoothLocalizedRaw havoid).differentiable (by simp) |>.differentiableAt
  have hscalar : DifferentiableAt ℝ
      (fun q => ‖smoothLocalizedRaw P i c q‖⁻¹) x :=
    ((hrawDiff.norm ℝ (smoothLocalizedRaw_ne_zero havoid x)).inv
      (norm_ne_zero_iff.mpr (smoothLocalizedRaw_ne_zero havoid x)))
  have hhorDiff : DifferentiableAt ℝ
      (fun q => initCLM d (smoothLocalizedRaw P i c q)) x :=
    (initCLM d).differentiable.differentiableAt.comp x hrawDiff
  have hfun : (fun q => initCLM d (smoothLocalizedAmbient P i c q)) = fun q =>
      ‖smoothLocalizedRaw P i c q‖⁻¹ •
        initCLM d (smoothLocalizedRaw P i c q) := by
    funext q
    rw [smoothLocalizedAmbient, map_smul]
  have hnorth : P.ambient x = eLast d := (P.northFiber_spec x).mpr hx
  have ha : smoothCutParameter P.northFiber i c x = 0 :=
    smoothCutParameter_of_mem hx
  have hraw : smoothLocalizedRaw P i c x = eLast d := by
    simp [smoothLocalizedRaw, ha, hnorth]
  have hhor : initCLM d (smoothLocalizedRaw P i c x) = 0 := by
    rw [hraw, initCLM_eLast]
  have hnormraw : ‖smoothLocalizedRaw P i c x‖ = 1 := by rw [hraw, norm_eLast]
  rw [hfun, fderiv_fun_smul hscalar hhorDiff, hnormraw, inv_one,
    one_smul, hhor, ContinuousLinearMap.smulRight_zero, add_zero,
    fderiv_initCLM_smoothLocalizedRaw_of_mem havoid hx]

/-- Smooth localization preserves the global regular north fiber. -/
def smoothLocalized (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (havoid : SmoothCutAvoids P.northFiber i c) : SmoothRegularLoop d where
  ambient := smoothLocalizedAmbient P i c
  contDiff_ambient := contDiff_smoothLocalizedAmbient havoid
  norm_ambient := norm_smoothLocalizedAmbient havoid
  boundary := smoothLocalizedAmbient_boundary havoid
  northFiber := P.northFiber
  northFiber_spec := fun x =>
    (smoothLocalizedAmbient_eq_north_iff havoid x).trans (P.northFiber_spec x)
  regular := fun x hx => by
    rw [fderiv_smoothLocalizedHorizontal_of_mem havoid hx]
    exact P.regular x hx

/-- The raw chord at homotopy time `s`. -/
def smoothLocalizationHomotopyRaw (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (st : I × I^(Fin d)) : E :=
  let a := (st.1 : ℝ) *
    smoothCutParameter P.northFiber i c (cubeToDiagonalDomain st.2)
  (1 - a) • P.ambient (cubeToDiagonalDomain st.2) + a • (-eLast d)

lemma continuous_smoothLocalizationHomotopyRaw
    (hcut : SmoothCutAvoids P.northFiber i c) :
    Continuous (smoothLocalizationHomotopyRaw P i c) := by
  have ha : Continuous fun st : I × I^(Fin d) => (st.1 : ℝ) *
      smoothCutParameter P.northFiber i c (cubeToDiagonalDomain st.2) :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((contDiff_smoothCutParameter _ _ _ hcut).continuous.comp
        (continuous_cubeToDiagonalDomain.comp continuous_snd))
  have hp : Continuous fun st : I × I^(Fin d) =>
      P.ambient (cubeToDiagonalDomain st.2) :=
    P.contDiff_ambient.continuous.comp
      (continuous_cubeToDiagonalDomain.comp continuous_snd)
  exact ((continuous_const.sub ha).smul hp).add (ha.smul continuous_const)

lemma smoothLocalizationHomotopyRaw_ne_zero
    (hcut : SmoothCutAvoids P.northFiber i c) (st : I × I^(Fin d)) :
    smoothLocalizationHomotopyRaw P i c st ≠ 0 := by
  let a := (st.1 : ℝ) *
    smoothCutParameter P.northFiber i c (cubeToDiagonalDomain st.2)
  have ha0 : 0 ≤ a := mul_nonneg st.1.2.1
    (smoothCutParameter_nonneg _ _ _ hcut _)
  have ha1 : a ≤ 1 := mul_le_one₀ st.1.2.2
    (smoothCutParameter_nonneg _ _ _ hcut _)
    (smoothCutParameter_le_one _ _ _ hcut _)
  apply weightedChord_ne_zero (P.norm_ambient _) (by rw [norm_neg, norm_eLast])
    ha0 ha1
  intro hanti
  have hnorth : P.ambient (cubeToDiagonalDomain st.2) = eLast d := by
    simpa using hanti
  have hmem : cubeToDiagonalDomain st.2 ∈ P.northFiber :=
    (P.northFiber_spec _).mp hnorth
  have hparam : smoothCutParameter P.northFiber i c
      (cubeToDiagonalDomain st.2) = 0 := smoothCutParameter_of_mem hmem
  simp [a, hparam]

/-- Normalized ambient chord used for the localization homotopy. -/
def smoothLocalizationHomotopyMap (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hcut : SmoothCutAvoids P.northFiber i c) :
    C(I × I^(Fin d), UnitSphere E) where
  toFun st :=
    ⟨‖smoothLocalizationHomotopyRaw P i c st‖⁻¹ •
        smoothLocalizationHomotopyRaw P i c st,
      mem_sphere_zero_iff_norm.mpr
        (norm_normalize (smoothLocalizationHomotopyRaw_ne_zero hcut st))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_smoothLocalizationHomotopyRaw hcut).norm).inv₀ fun st =>
      norm_ne_zero_iff.mpr (smoothLocalizationHomotopyRaw_ne_zero hcut st)).smul
        (continuous_smoothLocalizationHomotopyRaw hcut)

/-- Smooth localization is homotopic to the original loop relative to the cube boundary. -/
def smoothLocalizationHomotopy (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hcut : SmoothCutAvoids P.northFiber i c) :
    ContinuousMap.HomotopyRel P.loop.1 (P.smoothLocalized i c hcut).loop.1
      (Cube.boundary (Fin d)) where
  toFun := smoothLocalizationHomotopyMap P i c hcut
  continuous_toFun := map_continuous _
  map_zero_left t := by
    apply Subtype.ext
    change ‖smoothLocalizationHomotopyRaw P i c (0, t)‖⁻¹ •
      smoothLocalizationHomotopyRaw P i c (0, t) = P.ambient (cubeToDiagonalDomain t)
    simp [smoothLocalizationHomotopyRaw, P.norm_ambient]
  map_one_left t := by
    apply Subtype.ext
    change ‖smoothLocalizationHomotopyRaw P i c (1, t)‖⁻¹ •
      smoothLocalizationHomotopyRaw P i c (1, t) =
        smoothLocalizedAmbient P i c (cubeToDiagonalDomain t)
    have hraw : smoothLocalizationHomotopyRaw P i c (1, t) =
        smoothLocalizedRaw P i c (cubeToDiagonalDomain t) := by
      simp [smoothLocalizationHomotopyRaw, smoothLocalizedRaw]
    rw [hraw]
    rfl
  prop' s t ht := by
    apply Subtype.ext
    have hp := P.boundary t ht
    have hraw : smoothLocalizationHomotopyRaw P i c (s, t) = -eLast d := by
      rw [smoothLocalizationHomotopyRaw, hp]
      module
    change ‖smoothLocalizationHomotopyRaw P i c (s, t)‖⁻¹ •
      smoothLocalizationHomotopyRaw P i c (s, t) = P.ambient (cubeToDiagonalDomain t)
    rw [hraw, norm_neg, norm_eLast, inv_one, one_smul, hp]

theorem smoothLocalized_homotopic (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hcut : SmoothCutAvoids P.northFiber i c) :
    GenLoop.Homotopic P.loop (P.smoothLocalized i c hcut).loop :=
  ⟨smoothLocalizationHomotopy P i c hcut⟩

/-! ## Smooth affine restrictions -/

/-- Restrict a smooth loop to the left side of a cut. -/
def leftRestricted (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ x : D, x i = c → P.ambient x = -eLast d) :
    SmoothRegularLoop d := by
  let e : D ≃L[ℝ] D := coordinateScaleCLE i c hc0.ne'
  let ee : D ≃ D := leftAffineEquiv i c hc0.ne'
  let G : Finset D := P.northFiber.map ee.symm.toEmbedding
  have hG : ∀ x : D, ee x ∈ P.northFiber ↔ x ∈ G := by
    intro x
    simp [G, ee]
  refine
    { ambient := fun x => P.ambient (ee x)
      contDiff_ambient := P.contDiff_ambient.comp e.contDiff
      norm_ambient := fun x => P.norm_ambient (ee x)
      boundary := ?_
      northFiber := G
      northFiber_spec := fun x => (P.northFiber_spec (ee x)).trans (hG x)
      regular := ?_ }
  · intro t ht
    let hcutLoop : ∀ u : I^(Fin d), (u i : ℝ) = c → P.loop u = southPole d := by
      intro u hu
      apply Subtype.ext
      exact hcut (cubeToDiagonalDomain u) hu
    have hb := (leftGenLoop P.loop i c hc0.le hc1.le hcutLoop).2 t ht
    have hbcoe := congrArg Subtype.val hb
    rw [leftAffineEquiv_cube i c hc0.ne' hc0.le hc1.le]
    simpa [leftGenLoop_apply, leftCutPoint, southPole_coe] using hbcoe
  · intro x hx
    have hex : ee x ∈ P.northFiber := (hG x).mpr hx
    have heDeriv : HasFDerivAt (ee : D → D) (e : D →L[ℝ] D) x := by
      exact e.hasFDerivAt
    have hpDeriv : HasFDerivAt P.horizontal
        (fderiv ℝ P.horizontal (ee x)) (ee x) :=
      (P.contDiff_horizontal.differentiable (by simp) |>.differentiableAt).hasFDerivAt
    have hcomp := (hpDeriv.comp x heDeriv).fderiv
    change (fderiv ℝ (P.horizontal ∘ ee) x).det ≠ 0
    rw [hcomp, ContinuousLinearMap.det]
    change LinearMap.det
      ((fderiv ℝ P.horizontal (ee x)).toLinearMap ∘ₗ (e : D →L[ℝ] D).toLinearMap) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero (P.regular (ee x) hex) (det_coe_continuousLinearEquiv_ne_zero e)

theorem leftRestricted_loop_eq_leftGenLoop (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ x : D, x i = c → P.ambient x = -eLast d) :
    (P.leftRestricted i c hc0 hc1 hcut).loop =
      leftGenLoop P.loop i c hc0.le hc1.le (fun t ht => by
        apply Subtype.ext
        exact hcut (cubeToDiagonalDomain t) ht) := by
  ext t j
  rw [leftGenLoop_apply]
  change P.ambient (leftAffineEquiv i c hc0.ne' (cubeToDiagonalDomain t)) j =
    P.ambient (cubeToDiagonalDomain (leftCutPoint i c t)) j
  rw [leftAffineEquiv_cube i c hc0.ne' hc0.le hc1.le]

/-- Restrict a smooth loop to the right side of a cut. -/
def rightRestricted (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ x : D, x i = c → P.ambient x = -eLast d) :
    SmoothRegularLoop d := by
  have hcscale : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  let e : D ≃L[ℝ] D := coordinateScaleCLE i (1 - c) hcscale
  let ee : D ≃ D := rightAffineEquiv i c hcscale
  let G : Finset D := P.northFiber.map ee.symm.toEmbedding
  have hG : ∀ x : D, ee x ∈ P.northFiber ↔ x ∈ G := by
    intro x
    simp [G, ee]
  refine
    { ambient := fun x => P.ambient (ee x)
      contDiff_ambient := P.contDiff_ambient.comp (contDiff_const.add e.contDiff)
      norm_ambient := fun x => P.norm_ambient (ee x)
      boundary := ?_
      northFiber := G
      northFiber_spec := fun x => (P.northFiber_spec (ee x)).trans (hG x)
      regular := ?_ }
  · intro t ht
    let hcutLoop : ∀ u : I^(Fin d), (u i : ℝ) = c → P.loop u = southPole d := by
      intro u hu
      apply Subtype.ext
      exact hcut (cubeToDiagonalDomain u) hu
    have hb := (rightGenLoop P.loop i c hc0.le hc1.le hcutLoop).2 t ht
    have hbcoe := congrArg Subtype.val hb
    rw [rightAffineEquiv_cube i c hcscale hc0.le hc1.le]
    simpa [rightGenLoop_apply, rightCutPoint, southPole_coe] using hbcoe
  · intro x hx
    have hex : ee x ∈ P.northFiber := (hG x).mpr hx
    have heDeriv : HasFDerivAt (ee : D → D) (e : D →L[ℝ] D) x := by
      change HasFDerivAt
        (fun y : D => EuclideanSpace.single i c + e y) (e : D →L[ℝ] D) x
      exact e.hasFDerivAt.const_add (EuclideanSpace.single i c)
    have hpDeriv : HasFDerivAt P.horizontal
        (fderiv ℝ P.horizontal (ee x)) (ee x) :=
      (P.contDiff_horizontal.differentiable (by simp) |>.differentiableAt).hasFDerivAt
    have hcomp := (hpDeriv.comp x heDeriv).fderiv
    change (fderiv ℝ (P.horizontal ∘ ee) x).det ≠ 0
    rw [hcomp, ContinuousLinearMap.det]
    change LinearMap.det
      ((fderiv ℝ P.horizontal (ee x)).toLinearMap ∘ₗ (e : D →L[ℝ] D).toLinearMap) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero (P.regular (ee x) hex) (det_coe_continuousLinearEquiv_ne_zero e)

theorem rightRestricted_loop_eq_rightGenLoop (P : SmoothRegularLoop d) (i : Fin d) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : ∀ x : D, x i = c → P.ambient x = -eLast d) :
    (P.rightRestricted i c hc0 hc1 hcut).loop =
      rightGenLoop P.loop i c hc0.le hc1.le (fun t ht => by
        apply Subtype.ext
        exact hcut (cubeToDiagonalDomain t) ht) := by
  have hcscale : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  ext t j
  rw [rightGenLoop_apply]
  change P.ambient (rightAffineEquiv i c hcscale (cubeToDiagonalDomain t)) j =
    P.ambient (cubeToDiagonalDomain (rightCutPoint i c t)) j
  rw [rightAffineEquiv_cube i c hcscale hc0.le hc1.le]

/-! ## Signed-regular finite-fiber splitting -/

/-- One smooth cut splits a fiber of cardinality at least two into two strictly
smaller smooth regular fibers, with the same ordered class formula as the
topological split. -/
theorem exists_strict_smooth_regular_split [Nonempty (Fin d)]
    (P : SmoothRegularLoop d) (hlarge : 1 < P.cubeNorthFiber.card) :
    ∃ L R : SmoothRegularLoop d,
      L.cubeNorthFiber.card < P.cubeNorthFiber.card ∧
      R.cubeNorthFiber.card < P.cubeNorthFiber.card ∧
      homotopyClassOfGenLoop P.loop =
        ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d → DiagonalSpherePi d)
          (homotopyClassOfGenLoop R.loop) (homotopyClassOfGenLoop L.loop) := by
  obtain ⟨i, c, lo, hi, hloF, hhiF, hlo, hhi, hc0, hc1, hcut⟩ :=
    P.exists_smooth_separating_cut hlarge
  let Q : SmoothRegularLoop d := P.smoothLocalized i c hcut
  have hcutAmbient : ∀ x : D, x i = c → Q.ambient x = -eLast d := by
    intro x hx
    exact smoothLocalizedAmbient_of_coord_eq hcut hx
  let L : SmoothRegularLoop d := Q.leftRestricted i c hc0 hc1 hcutAmbient
  let R : SmoothRegularLoop d := Q.rightRestricted i c hc0 hc1 hcutAmbient
  let F : Finset (I^(Fin d)) := P.cubeNorthFiber
  let FL : Finset (I^(Fin d)) := leftRestrictionFiber F i c hc0 hc1
  let FR : Finset (I^(Fin d)) := rightRestrictionFiber F i c hc0 hc1
  have hPF : IsAntipodeFiber P.loop F := P.cubeNorthFiber_isAntipode
  have hQF : IsAntipodeFiber Q.loop F := by
    intro t
    calc
      t ∈ F ↔ t ∈ P.cubeNorthFiber := Iff.rfl
      _ ↔ t ∈ Q.cubeNorthFiber := by
        simp [Q, mem_cubeNorthFiber, smoothLocalized]
      _ ↔ Q.loop t = -southPole d := Q.cubeNorthFiber_isAntipode t
  let hcutLoop : ∀ t : I^(Fin d), (t i : ℝ) = c → Q.loop t = southPole d := by
    intro t ht
    apply Subtype.ext
    exact hcutAmbient (cubeToDiagonalDomain t) ht
  have hFLanti : IsAntipodeFiber L.loop FL := by
    rw [leftRestricted_loop_eq_leftGenLoop Q i c hc0 hc1 hcutAmbient]
    exact leftRestrictionFiber_spec Q.loop F hQF i c hc0 hc1 hcutLoop
  have hFRanti : IsAntipodeFiber R.loop FR := by
    rw [rightRestricted_loop_eq_rightGenLoop Q i c hc0 hc1 hcutAmbient]
    exact rightRestrictionFiber_spec Q.loop F hQF i c hc0 hc1 hcutLoop
  have hLF : L.cubeNorthFiber = FL := by
    ext t
    exact (L.cubeNorthFiber_isAntipode t).trans (hFLanti t).symm
  have hRF : R.cubeNorthFiber = FR := by
    ext t
    exact (R.cubeNorthFiber_isAntipode t).trans (hFRanti t).symm
  refine ⟨L, R, ?_, ?_, ?_⟩
  · rw [hLF]
    exact leftRestrictionFiber_card_lt F i c hc0 hc1 hhiF hhi
  · rw [hRF]
    exact rightRestrictionFiber_card_lt F i c hc0 hc1 hloF hlo
  · have hPQ : homotopyClassOfGenLoop P.loop = homotopyClassOfGenLoop Q.loop :=
      Quotient.sound (smoothLocalized_homotopic P i c hcut)
    have hQsplit : homotopyClassOfGenLoop Q.loop =
        ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d → DiagonalSpherePi d)
          (homotopyClassOfGenLoop R.loop) (homotopyClassOfGenLoop L.loop) := by
      have hs := genLoopClass_eq_right_mul_left Q.loop i c hc0 hc1 hcutLoop
      rw [← rightRestricted_loop_eq_rightGenLoop Q i c hc0 hc1 hcutAmbient,
        ← leftRestricted_loop_eq_leftGenLoop Q i c hc0 hc1 hcutAmbient] at hs
      exact hs
    exact hPQ.trans hQsplit

/-- Ordered decomposition into smooth factors with exactly one regular north
preimage in the cube. -/
theorem smooth_regular_fiber_decomposition [Nonempty (Fin d)]
    (P : SmoothRegularLoop d) :
    ∃ factors : List (SmoothRegularLoop d),
      (∀ Q ∈ factors, Q.cubeNorthFiber.card = 1) ∧
      homotopyClassOfGenLoop P.loop =
        List.prod (α := DiagonalSpherePi d)
          (factors.map fun Q => homotopyClassOfGenLoop Q.loop) := by
  have aux : ∀ n : ℕ, ∀ P : SmoothRegularLoop d,
      P.cubeNorthFiber.card = n →
      ∃ factors : List (SmoothRegularLoop d),
        (∀ Q ∈ factors, Q.cubeNorthFiber.card = 1) ∧
        homotopyClassOfGenLoop P.loop =
          List.prod (α := DiagonalSpherePi d)
            (factors.map fun Q => homotopyClassOfGenLoop Q.loop) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro P hcard
        by_cases hn0 : n = 0
        · have hempty : P.cubeNorthFiber = ∅ :=
            Finset.card_eq_zero.mp (hcard.trans hn0)
          have hmiss : ∀ t, P.loop t ≠ -southPole d := by
            intro t ht
            have htF : t ∈ P.cubeNorthFiber :=
              (P.cubeNorthFiber_isAntipode t).mpr ht
            simpa [hempty] using htF
          refine ⟨[], by simp, ?_⟩
          change homotopyClassOfGenLoop P.loop = (1 : DiagonalSpherePi d)
          exact homotopy_class_eq_one_of_misses P.loop (-southPole d) hmiss
        · by_cases hn1 : n = 1
          · refine ⟨[P], ?_, ?_⟩
            · intro Q hQ
              have hQP : Q = P := by simpa using hQ
              subst Q
              exact hcard.trans hn1
            · change homotopyClassOfGenLoop P.loop =
                ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d →
                  DiagonalSpherePi d)
                  (homotopyClassOfGenLoop P.loop) (1 : DiagonalSpherePi d)
              exact ((HomotopyGroup.group (Fin d)).mul_one
                (homotopyClassOfGenLoop P.loop)).symm
          · have hlarge : 1 < P.cubeNorthFiber.card := by
              rw [hcard]
              omega
            obtain ⟨L, R, hLlt, hRlt, hsplit⟩ :=
              P.exists_strict_smooth_regular_split hlarge
            have hLn : L.cubeNorthFiber.card < n := by simpa [hcard] using hLlt
            have hRn : R.cubeNorthFiber.card < n := by simpa [hcard] using hRlt
            obtain ⟨lfactors, hlone, hLprod⟩ :=
              ih L.cubeNorthFiber.card hLn L rfl
            obtain ⟨rfactors, hrone, hRprod⟩ :=
              ih R.cubeNorthFiber.card hRn R rfl
            refine ⟨rfactors ++ lfactors, ?_, ?_⟩
            · intro Q hQ
              rcases List.mem_append.mp hQ with hQ | hQ
              · exact hrone Q hQ
              · exact hlone Q hQ
            · rw [List.map_append, List.prod_append]
              calc
                homotopyClassOfGenLoop P.loop =
                    ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d →
                      DiagonalSpherePi d)
                      (homotopyClassOfGenLoop R.loop)
                      (homotopyClassOfGenLoop L.loop) := hsplit
                _ = ((· * ·) : DiagonalSpherePi d → DiagonalSpherePi d →
                      DiagonalSpherePi d)
                      (List.prod (α := DiagonalSpherePi d)
                        (rfactors.map fun Q => homotopyClassOfGenLoop Q.loop))
                      (List.prod (α := DiagonalSpherePi d)
                        (lfactors.map fun Q => homotopyClassOfGenLoop Q.loop)) := by
                    rw [hRprod, hLprod]
  exact aux P.cubeNorthFiber.card P rfl

end SmoothRegularLoop

namespace DiagonalRegularValueData

variable {z : DiagonalSpherePi d} (B : DiagonalRegularValueData d z)

/-- Horizontal coordinates of the normalized northern Thom collapse. -/
def northThomHorizontal (x : D) : D :=
  initCLM d (B.northThom x : E)

/-- At a north-fiber point, normalizing the Thom raw map only multiplies its
horizontal derivative by a positive scalar. -/
lemma fderiv_northThomHorizontal_of_northFiber {x : D} (hx : x ∈ B.northFiber) :
    fderiv ℝ B.northThomHorizontal x =
      ‖B.northThomRaw x‖⁻¹ • fderiv ℝ (diagonalHMapE B.approx) x := by
  have hrawDiff : DifferentiableAt ℝ B.northThomRaw x :=
    B.contDiff_northThomRaw.differentiable (by simp) |>.differentiableAt
  have hscalar : DifferentiableAt ℝ (fun q => ‖B.northThomRaw q‖⁻¹) x :=
    (hrawDiff.norm ℝ (B.northThomRaw_ne_zero x)).inv
      (norm_ne_zero_iff.mpr (B.northThomRaw_ne_zero x))
  have hhorizontal : DifferentiableAt ℝ
      (fun q => initCLM d (B.northThomRaw q)) x :=
    (initCLM d).differentiable.differentiableAt.comp x hrawDiff
  have hfun : B.northThomHorizontal = fun q =>
      ‖B.northThomRaw q‖⁻¹ • initCLM d (B.northThomRaw q) := by
    funext q
    rw [northThomHorizontal, northThom_coe, map_smul]
  rw [hfun, fderiv_fun_smul hscalar hhorizontal,
    B.initCLM_northThomRaw, B.horizontalEquation_of_northFiber hx,
    smul_zero, ContinuousLinearMap.smulRight_zero, add_zero,
    B.fderiv_initCLM_northThomRaw_of_northFiber hx]

lemma det_fderiv_northThomHorizontal_ne_zero {x : D} (hx : x ∈ B.northFiber) :
    (fderiv ℝ B.northThomHorizontal x).det ≠ 0 := by
  have hh : diagonalHMapE B.approx x = B.y :=
    B.northFiber_subset_horizontal hx
  have hbase : (fderiv ℝ (diagonalHMapE B.approx) x).det ≠ 0 := by
    intro hdet
    have hsurj : Function.Surjective (fderiv ℝ (diagonalHMapE B.approx) x) :=
      B.regular_y x hh
    have hrange : LinearMap.range
        ((fderiv ℝ (diagonalHMapE B.approx) x) : D →ₗ[ℝ] D) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hlt := LinearMap.range_lt_top_of_det_eq_zero
      (f := (fderiv ℝ (diagonalHMapE B.approx) x).toLinearMap) hdet
    rw [hrange] at hlt
    exact lt_irrefl _ hlt
  rw [B.fderiv_northThomHorizontal_of_northFiber hx, ContinuousLinearMap.det]
  change LinearMap.det
      (‖B.northThomRaw x‖⁻¹ •
        (fderiv ℝ (diagonalHMapE B.approx) x).toLinearMap) ≠ 0
  rw [LinearMap.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr
    (B.northThomRaw_ne_zero x)))) hbase

/-- The northern Thom collapse, with all of its regular-fiber data packaged. -/
def northThomSmoothRegularLoop (hd : 0 < d) : SmoothRegularLoop d where
  ambient := fun x => (B.northThom x : E)
  contDiff_ambient := B.contDiff_northThom
  norm_ambient := fun x => UnitSphere.norm_coe (B.northThom x)
  boundary := fun t ht => by
    have h := congrArg Subtype.val (B.northThom_cube_boundary ht)
    simpa [southPole_coe] using h
  northFiber := (B.northFiber_finite hd).toFinset
  northFiber_spec := fun x => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro h
      exact (B.northThom_eq_ptNorthPole_iff x).mp (Subtype.ext h)
    · intro h
      exact congrArg Subtype.val ((B.northThom_eq_ptNorthPole_iff x).mpr h)
  regular := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx
    exact B.det_fderiv_northThomHorizontal_ne_zero hx

theorem northThomSmoothRegularLoop_loop (hd : 0 < d) :
    (B.northThomSmoothRegularLoop hd).loop = B.northThomLoop := by
  ext t
  rfl

end DiagonalRegularValueData

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
