module

public import StableAdams.Geometry.Manifold.SmoothApprox.SphereLoop
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.Manifold.PontryaginThom.SphereCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Relative smooth approximation of based sphere homotopies

This file supplies the reusable collaring and reindexing layer needed to apply
Mathlib's relative smooth approximation theorem to a homotopy of based cubical
sphere maps.

The scalar collar `smoothUnitCollarReal` is globally smooth, is identically zero
on `(-∞, 1/4]`, identically one on `[3/4, ∞)`, and takes values in `[0,1]`.
Precomposing a continuous relative homotopy with this collar in its time and
spatial variables gives `smoothHomotopyExtension`, a globally continuous,
norm-one ambient map.  It equals the smoothly collared endpoint maps near the
time faces and the basepoint near every spatial face.

The local assertion `SmoothHomotopyExtensionSmoothNearBoundary` says that the
collared extension is smooth on the open ambient collar.  It is proved below
by identifying the extension locally with a smooth endpoint map or a constant
map.  Theorem `exists_smoothRelativeHomotopy` then applies
`Continuous.exists_contDiff_approx_and_eqOn`, normalizes the approximation, and
produces a globally smooth norm-one map which agrees exactly on all faces.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy Filter

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-! ## A genuinely smooth collar of the unit interval -/

/-- A globally smooth collar map which is zero below `1/4` and one above
`3/4`. -/
def smoothUnitCollarReal (r : ℝ) : ℝ :=
  Real.smoothTransition (2 * r - 1 / 2)

theorem contDiff_smoothUnitCollarReal :
    ContDiff ℝ ∞ smoothUnitCollarReal := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem continuous_smoothUnitCollarReal : Continuous smoothUnitCollarReal :=
  contDiff_smoothUnitCollarReal.continuous

theorem smoothUnitCollarReal_nonneg (r : ℝ) :
    0 ≤ smoothUnitCollarReal r :=
  Real.smoothTransition.nonneg _

theorem smoothUnitCollarReal_le_one (r : ℝ) :
    smoothUnitCollarReal r ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothUnitCollarReal_of_le {r : ℝ} (hr : r ≤ 1 / 4) :
    smoothUnitCollarReal r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    linarith)

theorem smoothUnitCollarReal_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) :
    smoothUnitCollarReal r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    linarith)

/-- The smooth real collar, bundled as a point of the unit interval. -/
def smoothUnitCollar (r : ℝ) : I :=
  ⟨smoothUnitCollarReal r,
    smoothUnitCollarReal_nonneg r, smoothUnitCollarReal_le_one r⟩

@[simp] theorem smoothUnitCollar_coe (r : ℝ) :
    (smoothUnitCollar r : ℝ) = smoothUnitCollarReal r :=
  rfl

theorem continuous_smoothUnitCollar : Continuous smoothUnitCollar :=
  Continuous.subtype_mk continuous_smoothUnitCollarReal _

theorem smoothUnitCollar_of_le {r : ℝ} (hr : r ≤ 1 / 4) :
    smoothUnitCollar r = 0 := by
  apply Subtype.ext
  exact smoothUnitCollarReal_of_le hr

theorem smoothUnitCollar_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) :
    smoothUnitCollar r = 1 := by
  apply Subtype.ext
  exact smoothUnitCollarReal_of_ge hr

/-- Coordinatewise smooth collar, as a cube-valued map. -/
def smoothCubeCollar {N : Type*} (v : N → ℝ) : I^N :=
  fun i => smoothUnitCollar (v i)

/-- Coordinatewise smooth collar, retaining real-valued coordinates. -/
def smoothAmbientCollarMap {N : Type*} (v : N → ℝ) : N → ℝ :=
  fun i => smoothUnitCollarReal (v i)

theorem contDiff_smoothAmbientCollarMap {N : Type*} [Fintype N] :
    ContDiff ℝ ∞ (smoothAmbientCollarMap (N := N)) := by
  apply contDiff_pi.2
  intro i
  exact contDiff_smoothUnitCollarReal.comp (contDiff_apply ℝ (fun _ => ℝ) i)

/-! ## Smooth ambient endpoints and their cubical restrictions -/

/-- Two smooth norm-one ambient maps, based on the spatial cubical boundary. -/
structure SmoothHomotopyEndpoints (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : UnitSphere E) where
  left : (Fin d → ℝ) → E
  right : (Fin d → ℝ) → E
  contDiff_left : ContDiff ℝ ∞ left
  contDiff_right : ContDiff ℝ ∞ right
  norm_left : ∀ v, ‖left v‖ = 1
  norm_right : ∀ v, ‖right v‖ = 1
  left_boundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
    left (fun i => (t i : ℝ)) = (x : E)
  right_boundary : ∀ t : I^(Fin d), t ∈ Cube.boundary (Fin d) →
    right (fun i => (t i : ℝ)) = (x : E)

namespace SmoothHomotopyEndpoints

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : UnitSphere E}

/-- Restriction of the left ambient endpoint to a generalized loop. -/
def leftLoop (A : SmoothHomotopyEndpoints d E x) :
    Ω^ (Fin d) (UnitSphere E) x :=
  ⟨⟨fun t =>
      ⟨A.left (fun i => (t i : ℝ)),
        mem_sphere_zero_iff_norm.mpr (A.norm_left _)⟩,
    Continuous.subtype_mk
      (A.contDiff_left.continuous.comp
        (continuous_pi fun i =>
          continuous_subtype_val.comp (continuous_apply i))) _⟩,
    fun t ht => Subtype.ext (A.left_boundary t ht)⟩

/-- Restriction of the right ambient endpoint to a generalized loop. -/
def rightLoop (A : SmoothHomotopyEndpoints d E x) :
    Ω^ (Fin d) (UnitSphere E) x :=
  ⟨⟨fun t =>
      ⟨A.right (fun i => (t i : ℝ)),
        mem_sphere_zero_iff_norm.mpr (A.norm_right _)⟩,
    Continuous.subtype_mk
      (A.contDiff_right.continuous.comp
        (continuous_pi fun i =>
          continuous_subtype_val.comp (continuous_apply i))) _⟩,
    fun t ht => Subtype.ext (A.right_boundary t ht)⟩

@[simp] theorem leftLoop_coe (A : SmoothHomotopyEndpoints d E x)
    (t : I^(Fin d)) :
    (A.leftLoop t : E) = A.left (fun i => (t i : ℝ)) :=
  rfl

@[simp] theorem rightLoop_coe (A : SmoothHomotopyEndpoints d E x)
    (t : I^(Fin d)) :
    (A.rightLoop t : E) = A.right (fun i => (t i : ℝ)) :=
  rfl

/-- The smoothly collared version of an ambient endpoint. -/
def smoothCollaredAmbient (P : (Fin d → ℝ) → E) (v : Fin d → ℝ) : E :=
  P (smoothAmbientCollarMap v)

theorem contDiff_smoothCollaredAmbient {P : (Fin d → ℝ) → E}
    (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (smoothCollaredAmbient P) :=
  hP.comp contDiff_smoothAmbientCollarMap

/-! ## Time-last reindexing and the collared homotopy extension -/

/-- Extract the last coordinate as homotopy time. -/
def smoothHomotopyTime (v : Fin (d + 1) → ℝ) : I :=
  smoothUnitCollar (v (Fin.last d))

/-- Extract and smoothly collar the first `d` spatial coordinates. -/
def smoothHomotopySpace (v : Fin (d + 1) → ℝ) : I^(Fin d) :=
  fun i => smoothUnitCollar (v i.castSucc)

/-- The collared time/space parameters associated to an ambient `(d+1)`-tuple. -/
def smoothHomotopyParameters (v : Fin (d + 1) → ℝ) :
    I × I^(Fin d) :=
  (smoothHomotopyTime v, smoothHomotopySpace v)

theorem continuous_smoothHomotopyParameters :
    Continuous (smoothHomotopyParameters (d := d)) := by
  exact
    (continuous_smoothUnitCollar.comp (continuous_apply (Fin.last d))).prodMk
      (continuous_pi fun i =>
        continuous_smoothUnitCollar.comp (continuous_apply i.castSucc))

/-- A relative homotopy, extended continuously and with smooth collars to all of
`ℝ^(d+1)`. -/
def smoothHomotopyExtension (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    (v : Fin (d + 1) → ℝ) : E :=
  (H (smoothHomotopyParameters v) : UnitSphere E)

theorem continuous_smoothHomotopyExtension
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) :
    Continuous (smoothHomotopyExtension A H) :=
  continuous_subtype_val.comp
    (H.continuous_toFun.comp continuous_smoothHomotopyParameters)

theorem norm_smoothHomotopyExtension
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    (v : Fin (d + 1) → ℝ) :
    ‖smoothHomotopyExtension A H v‖ = 1 :=
  UnitSphere.norm_coe _

theorem smoothHomotopyExtension_of_time_le
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    {v : Fin (d + 1) → ℝ} (hv : v (Fin.last d) ≤ 1 / 4) :
    smoothHomotopyExtension A H v =
      smoothCollaredAmbient A.left (fun i => v i.castSucc) := by
  have ht : smoothHomotopyTime v = 0 := smoothUnitCollar_of_le hv
  change ((H (smoothHomotopyTime v, smoothHomotopySpace v) :
    UnitSphere E) : E) = _
  rw [ht]
  exact congrArg Subtype.val (H.map_zero_left (smoothHomotopySpace v))

theorem smoothHomotopyExtension_of_time_ge
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    {v : Fin (d + 1) → ℝ} (hv : 3 / 4 ≤ v (Fin.last d)) :
    smoothHomotopyExtension A H v =
      smoothCollaredAmbient A.right (fun i => v i.castSucc) := by
  have ht : smoothHomotopyTime v = 1 := smoothUnitCollar_of_ge hv
  change ((H (smoothHomotopyTime v, smoothHomotopySpace v) :
    UnitSphere E) : E) = _
  rw [ht]
  exact congrArg Subtype.val (H.map_one_left (smoothHomotopySpace v))

theorem smoothHomotopyExtension_of_spatial_le
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    {v : Fin (d + 1) → ℝ} {i : Fin d} (hv : v i.castSucc ≤ 1 / 4) :
    smoothHomotopyExtension A H v = (x : E) := by
  have hi : smoothHomotopySpace v i = 0 := smoothUnitCollar_of_le hv
  have hb : smoothHomotopySpace v ∈ Cube.boundary (Fin d) :=
    ⟨i, Or.inl hi⟩
  have hrel := H.prop' (smoothHomotopyTime v) (smoothHomotopySpace v) hb
  have hbase := A.leftLoop.2 (smoothHomotopySpace v) hb
  exact congrArg Subtype.val (hrel.trans hbase)

theorem smoothHomotopyExtension_of_spatial_ge
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    {v : Fin (d + 1) → ℝ} {i : Fin d} (hv : 3 / 4 ≤ v i.castSucc) :
    smoothHomotopyExtension A H v = (x : E) := by
  have hi : smoothHomotopySpace v i = 1 := smoothUnitCollar_of_ge hv
  have hb : smoothHomotopySpace v ∈ Cube.boundary (Fin d) :=
    ⟨i, Or.inr hi⟩
  have hrel := H.prop' (smoothHomotopyTime v) (smoothHomotopySpace v) hb
  have hbase := A.leftLoop.2 (smoothHomotopySpace v) hb
  exact congrArg Subtype.val (hrel.trans hbase)

/-! ## Smoothness near the boundary and relative approximation -/

/-- The collared extension is smooth on the open ambient collar. -/
def SmoothHomotopyExtensionSmoothNearBoundary
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) : Prop :=
  ContDiffOn ℝ ∞ (smoothHomotopyExtension A H)
    (ambientCollar (Fin (d + 1)))

/-- The collared extension is smooth near every face: near a time face it is
one of the smooth endpoint maps, and near a spatial face it is constant. -/
theorem smoothHomotopyExtensionSmoothNearBoundary
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) :
    SmoothHomotopyExtensionSmoothNearBoundary A H := by
  have hspace : ContDiff ℝ ∞
      (fun v : Fin (d + 1) → ℝ => fun i : Fin d => v i.castSucc) := by
    apply contDiff_pi.2
    intro i
    exact contDiff_apply ℝ (fun _ => ℝ) i.castSucc
  intro v hv
  obtain ⟨i, hi | hi⟩ := hv
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have heq : smoothHomotopyExtension A H =ᶠ[𝓝 v]
          (fun _ => (x : E)) := by
        filter_upwards [
          (isOpen_lt (continuous_apply i.castSucc) continuous_const).mem_nhds hi]
          with w hw
        exact smoothHomotopyExtension_of_spatial_le A H hw.le
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    · have heq : smoothHomotopyExtension A H =ᶠ[𝓝 v]
          (fun w => smoothCollaredAmbient A.left
            (fun j => w j.castSucc)) := by
        filter_upwards [
          (isOpen_lt (continuous_apply (Fin.last d)) continuous_const).mem_nhds hi]
          with w hw
        exact smoothHomotopyExtension_of_time_le A H hw.le
      have hsmooth : ContDiffAt ℝ ∞
          (fun w => smoothCollaredAmbient A.left (fun j => w j.castSucc)) v :=
        ((contDiff_smoothCollaredAmbient A.contDiff_left).comp hspace).contDiffAt
      exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have heq : smoothHomotopyExtension A H =ᶠ[𝓝 v]
          (fun _ => (x : E)) := by
        filter_upwards [
          (isOpen_lt (continuous_const (y := (3 / 4 : ℝ))) (continuous_apply i.castSucc)).mem_nhds hi]
          with w hw
        exact smoothHomotopyExtension_of_spatial_ge A H hw.le
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    · have heq : smoothHomotopyExtension A H =ᶠ[𝓝 v]
          (fun w => smoothCollaredAmbient A.right
            (fun j => w j.castSucc)) := by
        filter_upwards [
          (isOpen_lt (continuous_const (y := (3 / 4 : ℝ))) (continuous_apply (Fin.last d))).mem_nhds hi]
          with w hw
        exact smoothHomotopyExtension_of_time_ge A H hw.le
      have hsmooth : ContDiffAt ℝ ∞
          (fun w => smoothCollaredAmbient A.right (fun j => w j.castSucc)) v :=
        ((contDiff_smoothCollaredAmbient A.contDiff_right).comp hspace).contDiffAt
      exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt

/-- A globally smooth norm-one ambient representative of the relative
homotopy, with exact values on all time and spatial faces. -/
structure SmoothRelativeHomotopy
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) where
  map : (Fin (d + 1) → ℝ) → E
  contDiff_map : ContDiff ℝ ∞ map
  norm_map : ∀ v, ‖map v‖ = 1
  time_zero : ∀ v : Fin d → ℝ,
    map (Fin.snoc v 0) = smoothCollaredAmbient A.left v
  time_one : ∀ v : Fin d → ℝ,
    map (Fin.snoc v 1) = smoothCollaredAmbient A.right v
  spatial_boundary : ∀ (s : ℝ) (v : Fin d → ℝ) (i : Fin d),
    v i = 0 ∨ v i = 1 → map (Fin.snoc v s) = (x : E)

theorem snoc_time_zero_mem_closedAmbientCollar (v : Fin d → ℝ) :
    Fin.snoc v 0 ∈ closedAmbientCollar (Fin (d + 1)) := by
  refine ⟨Fin.last d, Or.inl ?_⟩
  simp

theorem snoc_time_one_mem_closedAmbientCollar (v : Fin d → ℝ) :
    Fin.snoc v 1 ∈ closedAmbientCollar (Fin (d + 1)) := by
  refine ⟨Fin.last d, Or.inr ?_⟩
  norm_num

theorem snoc_spatial_boundary_mem_closedAmbientCollar
    (s : ℝ) (v : Fin d → ℝ) (i : Fin d) (hi : v i = 0 ∨ v i = 1) :
    Fin.snoc v s ∈ closedAmbientCollar (Fin (d + 1)) := by
  refine ⟨i.castSucc, ?_⟩
  rcases hi with hi | hi
  · left
    simp [hi]
  · right
    norm_num [hi]

/-- Relative smooth approximation after the single local smoothness obligation
has been discharged. -/
theorem exists_smoothRelativeHomotopy
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d)))
    (hsmooth : SmoothHomotopyExtensionSmoothNearBoundary A H) :
    Nonempty (SmoothRelativeHomotopy A H) := by
  obtain ⟨g, hgSmooth, hgClose, hgEq, -⟩ :=
    (continuous_smoothHomotopyExtension A H).exists_contDiff_approx_and_eqOn
      (ε := fun _ => 1 / 8) ⊤ continuous_const (fun _ => by norm_num)
      isClosed_closedAmbientCollar
      (isOpen_ambientCollar.mem_nhdsSet.mpr closedAmbientCollar_subset)
      hsmooth
  have hgNe : ∀ v, g v ≠ 0 := by
    intro v hv
    have hclose := hgClose v
    rw [hv, dist_zero_left, norm_smoothHomotopyExtension] at hclose
    norm_num at hclose
  let K : (Fin (d + 1) → ℝ) → E := fun v => ‖g v‖⁻¹ • g v
  have hKSmooth : ContDiff ℝ ∞ K :=
    contDiff_normalize_comp hgSmooth hgNe
  have hKNorm : ∀ v, ‖K v‖ = 1 := fun v => norm_normalize (hgNe v)
  have hKFixed : ∀ v ∈ closedAmbientCollar (Fin (d + 1)),
      K v = smoothHomotopyExtension A H v := by
    intro v hv
    dsimp only [K]
    rw [hgEq hv, norm_smoothHomotopyExtension, inv_one, one_smul]
  refine ⟨⟨K, hKSmooth, hKNorm, ?_, ?_, ?_⟩⟩
  · intro v
    rw [hKFixed _ (snoc_time_zero_mem_closedAmbientCollar v)]
    simpa using smoothHomotopyExtension_of_time_le A H
      (v := Fin.snoc v 0) (by simp)
  · intro v
    rw [hKFixed _ (snoc_time_one_mem_closedAmbientCollar v)]
    simpa using smoothHomotopyExtension_of_time_ge A H
      (v := Fin.snoc v 1) (by norm_num)
  · intro s v i hi
    rw [hKFixed _ (snoc_spatial_boundary_mem_closedAmbientCollar s v i hi)]
    rcases hi with hi | hi
    · apply smoothHomotopyExtension_of_spatial_le A H (i := i)
      simp [hi]
    · apply smoothHomotopyExtension_of_spatial_ge A H (i := i)
      norm_num [hi]

/-- Every relative homotopy between smooth cubical sphere maps admits a
globally smooth, norm-one representative which is fixed on all faces. -/
theorem exists_smoothRelativeHomotopy_unconditional
    (A : SmoothHomotopyEndpoints d E x)
    (H : ContinuousMap.HomotopyRel A.leftLoop.1 A.rightLoop.1
      (Cube.boundary (Fin d))) :
    Nonempty (SmoothRelativeHomotopy A H) :=
  exists_smoothRelativeHomotopy A H
    (smoothHomotopyExtensionSmoothNearBoundary A H)

end SmoothHomotopyEndpoints

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
