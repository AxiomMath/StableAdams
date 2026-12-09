module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex

@[expose] public section

/-!
# Points of CW complexes are closed HEP subspaces

For a point `x₀` of a CW complex `C` in a Hausdorff space (more generally, a point of
`C \ D` for a relative CW complex `(C, D)`), the singleton `{x₀} ⊂ C` is closed and has the
homotopy extension property for targets in every universe; the same holds after `k`-ification.

Route: `x₀` lies in an open `n`-cell `e = Φ(B°)`, `x₀ = Φ(v₀)`. On the `n`-skeleton
`K = skeletonLT C (n + 1)` regular NDR data for `{x₀}` are written directly, supported in the
image of the sup-norm ball of radius `2a` around `v₀` (`a = (1 - ‖v₀‖) / 3`):
`u = min(1, ‖v - v₀‖ / a)` in the cell, `1` elsewhere, and
`h(v, t) = v₀ + (1 - χ(v) min(1, t / u(v))) (v - v₀)` with the cutoff
`χ(v) = min(1, max(0, 2 - ‖v - v₀‖ / a))`, identity off the cell. Continuity on `K × I` is
tested on the closed cells of `K` (`continuousOn_prod_of_closedCell`): every closed cell of `K`
other than `ē` is disjoint from `e`, and on `ē` the data factor through the characteristic map.
The inclusion `K ⊂ C` is a subcomplex inclusion, hence closed HEP (`isClosedHEP_subcomplex`), and
closed HEP inclusions compose (`isClosedHEP_trans`). No cell is subdivided and no CW structure is
changed.
-/

open unitInterval Topology Set Metric StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels
  StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CWHEP

open StableAdams.ArithmeticFractureSquare.Serre (continuousOn_range_of_comp)
open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP projI_of_one_le projI_of_nonpos)

/-! ### Interval helpers -/

theorem projI_eq_zero_iff' {z : ℝ} : projI z = 0 ↔ z ≤ 0 := by
  rw [Subtype.ext_iff, show ((projI z : I) : ℝ) = max 0 (min 1 z) from rfl, Icc.coe_zero]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have h1 : 0 < min 1 z := lt_min one_pos hz
    have h2 := le_max_right 0 (min 1 z)
    linarith
  · intro h
    rw [min_eq_right (by linarith), max_eq_left h]

theorem lt_one_of_projI_lt_one' {z : ℝ} (h : projI z < 1) : z < 1 := by
  by_contra hz
  push Not at hz
  rw [projI_of_one_le hz] at h
  exact lt_irrefl _ h

/-! ### The NDR data in ball coordinates -/

section Ball

variable {n : ℕ} (v₀ : Fin n → ℝ) (a : ℝ)

/-- The zero-set function `v ↦ min(1, ‖v - v₀‖ / a)` in ball coordinates. -/
def ballU : C(Fin n → ℝ, I) := ⟨fun v => projI (‖v - v₀‖ / a), by fun_prop⟩

/-- The cut-off radial deformation `(v, s) ↦ v₀ + (1 - χ(v) s) (v - v₀)`. -/
def ballΦ : C((Fin n → ℝ) × I, Fin n → ℝ) :=
  ⟨fun q => v₀ + (1 - (projI (2 - ‖q.1 - v₀‖ / a) : ℝ) * q.2) • (q.1 - v₀), by fun_prop⟩

variable {a}

theorem ballU_eq_zero_iff (ha : 0 < a) (v : Fin n → ℝ) : ballU v₀ a v = 0 ↔ v = v₀ := by
  change projI _ = 0 ↔ _
  rw [projI_eq_zero_iff', div_le_iff₀ ha, zero_mul, norm_le_zero_iff, sub_eq_zero]

theorem ballU_eq_one (ha : 0 < a) {v : Fin n → ℝ} (hv : a ≤ ‖v - v₀‖) : ballU v₀ a v = 1 :=
  projI_of_one_le ((le_div_iff₀ ha).2 (by linarith))

theorem lt_of_ballU_lt_one (ha : 0 < a) {v : Fin n → ℝ} (hv : ballU v₀ a v < 1) :
    ‖v - v₀‖ < a :=
  (div_lt_one ha).1 (lt_one_of_projI_lt_one' hv)

theorem ballΦ_center (s : I) : ballΦ v₀ a (v₀, s) = v₀ := by
  simp [ballΦ]

/-- The deformation `h(v, t) = Φ(v, min(1, t / u(v)))`. -/
def ballφ (ha : 0 < a) : C((Fin n → ℝ) × I, Fin n → ℝ) :=
  ⟨fun q => ballΦ v₀ a (q.1, projI ((q.2 : ℝ) / ballU v₀ a q.1)),
    continuous_rescale (ballΦ v₀ a) (ballU v₀ a)
      (fun p hp s => by
        rw [(ballU_eq_zero_iff v₀ ha p).1 hp, ballΦ_center, ballΦ_center])
      (g := Prod.fst) (n := fun q : (Fin n → ℝ) × I => (q.2 : ℝ)) continuous_fst
      (by fun_prop)⟩

theorem ballφ_apply (ha : 0 < a) (v : Fin n → ℝ) (t : I) :
    ballφ v₀ ha (v, t) = ballΦ v₀ a (v, projI ((t : ℝ) / ballU v₀ a v)) := rfl

theorem ballφ_zero (ha : 0 < a) (v : Fin n → ℝ) : ballφ v₀ ha (v, 0) = v := by
  rw [ballφ_apply]
  simp [ballΦ, projI_zero]

theorem ballφ_center (ha : 0 < a) (t : I) : ballφ v₀ ha (v₀, t) = v₀ := by
  rw [ballφ_apply, ballΦ_center]

theorem ballφ_of_lt (ha : 0 < a) {v : Fin n → ℝ} (hv : ‖v - v₀‖ < a) {t : I}
    (ht : ballU v₀ a v ≤ t) : ballφ v₀ ha (v, t) = v₀ := by
  by_cases h0 : v = v₀
  · rw [h0]; exact ballφ_center v₀ ha t
  have hpos : (0 : ℝ) < ballU v₀ a v := by
    rcases eq_or_lt_of_le (ballU v₀ a v).2.1 with h | h
    · exact absurd ((ballU_eq_zero_iff v₀ ha v).1 (Subtype.ext h.symm)) h0
    · exact h
  have hs : projI ((t : ℝ) / ballU v₀ a v) = 1 := projI_of_one_le ((one_le_div hpos).2 ht)
  have hχ : projI (2 - ‖v - v₀‖ / a) = 1 :=
    projI_of_one_le (by have := (div_lt_one ha).2 hv; linarith)
  rw [ballφ_apply, hs]
  simp [ballΦ, hχ]

theorem ballφ_of_far (ha : 0 < a) {v : Fin n → ℝ} (hv : 2 * a ≤ ‖v - v₀‖) (t : I) :
    ballφ v₀ ha (v, t) = v := by
  have hχ : projI (2 - ‖v - v₀‖ / a) = 0 :=
    projI_of_nonpos (by have := (le_div_iff₀ ha).2 hv; linarith)
  rw [ballφ_apply]
  simp [ballΦ, hχ]

theorem norm_ballΦ_le (hv₀ : ‖v₀‖ ≤ 1) {v : Fin n → ℝ} (hv : ‖v‖ ≤ 1) (s : I) :
    ‖ballΦ v₀ a (v, s)‖ ≤ 1 := by
  set c : ℝ := (projI (2 - ‖v - v₀‖ / a) : ℝ) * s
  have hc0 : 0 ≤ c := mul_nonneg (projI _).2.1 s.2.1
  have hc1 : c ≤ 1 :=
    (mul_le_mul_of_nonneg_right (projI _).2.2 s.2.1).trans (by simpa using s.2.2)
  have he : ballΦ v₀ a (v, s) = c • v₀ + (1 - c) • v := by
    change v₀ + (1 - c) • (v - v₀) = _
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  rw [he]
  calc ‖c • v₀ + (1 - c) • v‖ ≤ ‖c • v₀‖ + ‖(1 - c) • v‖ := norm_add_le _ _
    _ = c * ‖v₀‖ + (1 - c) * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (by linarith)]
    _ ≤ c * 1 + (1 - c) * 1 := by gcongr
    _ = 1 := by ring

theorem norm_ballφ_le (ha : 0 < a) (hv₀ : ‖v₀‖ ≤ 1) {v : Fin n → ℝ} (hv : ‖v‖ ≤ 1) (t : I) :
    ‖ballφ v₀ ha (v, t)‖ ≤ 1 := by
  rw [ballφ_apply]
  exact norm_ballΦ_le v₀ hv₀ hv _

end Ball

/-! ### The NDR data on the `n`-skeleton -/

section Space

open RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {n : ℕ} (j : cell C n) (v₀ : Fin n → ℝ) {a : ℝ} (ha : 0 < a)

open Classical in
/-- The zero-set function on `X`: `ballU` in the coordinates of the open cell, `1` elsewhere. -/
def ptU (a : ℝ) (q : X × I) : I :=
  if q.1 ∈ openCell n j then ballU v₀ a ((map n j).symm q.1) else 1

open Classical in
/-- The deformation on `X`: `ballφ` in the coordinates of the open cell, the identity elsewhere. -/
def ptH (q : X × I) : X :=
  if q.1 ∈ openCell n j then map n j (ballφ v₀ ha ((map n j).symm q.1, q.2)) else q.1

omit [T2Space X] in
theorem openCell_eq_target : openCell n j = (map n j).target := by
  rw [openCell, ← source_eq n j, PartialEquiv.image_source_eq_target]

omit [T2Space X] in
theorem symm_mem_ball {x : X} (hx : x ∈ openCell n j) : (map n j).symm x ∈ ball 0 1 := by
  rw [← source_eq n j]
  exact (map n j).map_target (openCell_eq_target j ▸ hx)

omit [T2Space X] in
theorem map_symm_of_mem {x : X} (hx : x ∈ openCell n j) : map n j ((map n j).symm x) = x :=
  (map n j).right_inv (openCell_eq_target j ▸ hx)

omit [T2Space X] in
theorem symm_map_of_mem {v : Fin n → ℝ} (hv : v ∈ ball 0 1) : (map n j).symm (map n j v) = v :=
  (map n j).left_inv (by rw [source_eq]; exact hv)

theorem not_mem_openCell_of_sphere {v : Fin n → ℝ} (hv : v ∈ sphere 0 1) :
    map n j v ∉ openCell n j := fun h =>
  (disjoint_skeletonLT_openCell (C := C) (j := j) le_rfl).le_bot
    ⟨cellFrontier_subset_skeletonLT n j (mem_image_of_mem _ hv), h⟩

omit [T2Space X] in
theorem ptU_of_not_mem {q : X × I} (hq : q.1 ∉ openCell n j) : ptU j v₀ a q = 1 := by
  simp [ptU, hq]

omit [T2Space X] in
theorem ptH_of_not_mem {q : X × I} (hq : q.1 ∉ openCell n j) : ptH j v₀ ha q = q.1 := by
  simp [ptH, hq]

/-- The geometric hypothesis on `(v₀, a)`: the sphere is at distance `≥ 2a` from `v₀`. -/
def GoodCenter (v₀ : Fin n → ℝ) (a : ℝ) : Prop :=
  ‖v₀‖ < 1 ∧ ∀ v : Fin n → ℝ, ‖v‖ = 1 → 2 * a ≤ ‖v - v₀‖

theorem goodCenter_of_mem_ball {v₀ : Fin n → ℝ} (hv₀ : v₀ ∈ ball 0 1) :
    0 < (1 - ‖v₀‖) / 3 ∧ GoodCenter v₀ ((1 - ‖v₀‖) / 3) := by
  rw [mem_ball_zero_iff] at hv₀
  refine ⟨by linarith, hv₀, fun v hv => ?_⟩
  have := norm_sub_norm_le v v₀
  linarith

variable {v₀}

theorem ptH_map (hg : GoodCenter v₀ a) {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) (t : I) :
    ptH j v₀ ha (map n j v, t) = map n j (ballφ v₀ ha (v, t)) := by
  by_cases hb : v ∈ ball 0 1
  · have hm : map n j v ∈ openCell n j := mem_image_of_mem _ hb
    simp only [ptH, hm, ite_true, symm_map_of_mem j hb]
  · have hs : v ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff] at hb
      linarith
    rw [ptH_of_not_mem j v₀ ha (not_mem_openCell_of_sphere j hs),
      ballφ_of_far v₀ ha (hg.2 v (mem_sphere_zero_iff_norm.1 hs))]

include ha in
theorem ptU_map (hg : GoodCenter v₀ a) {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) (t : I) :
    ptU j v₀ a (map n j v, t) = ballU v₀ a v := by
  by_cases hb : v ∈ ball 0 1
  · have hm : map n j v ∈ openCell n j := mem_image_of_mem _ hb
    simp only [ptU, hm, ite_true, symm_map_of_mem j hb]
  · have hs : v ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff] at hb
      linarith
    have h2 := hg.2 v (mem_sphere_zero_iff_norm.1 hs)
    rw [ptU_of_not_mem j v₀ (not_mem_openCell_of_sphere j hs), ballU_eq_one v₀ ha (by linarith)]

/-- The `n`-skeleton containing the open cell `e`. -/
abbrev skel (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) : Subcomplex C :=
  skeletonLT C ((n : ℕ∞) + 1)

/-- Every closed cell of the `n`-skeleton other than `ē` is disjoint from `e`. -/
theorem disjoint_closedCell_openCell {m : ℕ} {i : cell C m}
    (hi : closedCell m i ⊆ (skel C n : Set X))
    (hne : (⟨m, i⟩ : Σ m, cell C m) ≠ ⟨n, j⟩) : Disjoint (closedCell m i) (openCell n j) := by
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · have hsub : closedCell m i ⊆ (skeletonLT C n : Set X) :=
      (closedCell_subset_skeletonLT m i).trans
        (skeletonLT_mono (C := C) (by exact_mod_cast Nat.succ_le_of_lt hmn))
    exact (disjoint_skeletonLT_openCell (C := C) (j := j) le_rfl).mono_left hsub
  · rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
    exact ⟨(disjoint_skeletonLT_openCell (C := C) (j := j) le_rfl).mono_left
      (cellFrontier_subset_skeletonLT m i), disjoint_openCell_of_ne hne⟩
  · exfalso
    obtain ⟨y, hy⟩ := openCell_nonempty m i
    exact (disjoint_skeletonLT_openCell (C := C) (n := (n : ℕ∞) + 1) (j := i)
      (by exact_mod_cast Nat.succ_le_of_lt hmn)).le_bot
      ⟨hi (openCell_subset_closedCell _ _ hy), hy⟩

/-- Continuity on `K × I` of a function that is a continuous `F₀` off the open cell and factors
through the characteristic map on the closed cell. -/
theorem continuousOn_skel {Z : Type v} [TopologicalSpace Z] (F : X × I → Z) (F₀ : C(X × I, Z))
    (Fc : (Fin n → ℝ) × I → Z) (hFc : ContinuousOn Fc (closedBall 0 1 ×ˢ univ))
    (hcell : ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, ∀ t, F (map n j v, t) = Fc (v, t))
    (hout : ∀ q : X × I, q.1 ∉ openCell n j → F q = F₀ q) :
    ContinuousOn F ((skel C n : Set X) ×ˢ univ) := by
  have hoff : ∀ S : Set X, Disjoint S (openCell n j) → ContinuousOn F (S ×ˢ univ) := fun S hS =>
    F₀.continuous.continuousOn.congr fun q hq => hout q (hS.notMem_of_mem_left hq.1)
  refine continuousOn_prod_of_closedCell (C := (skel C n : Set X)) (D := D) F ?_ ?_
  · exact hoff D (disjointBase n j).symm
  · intro m i
    change ContinuousOn F (closedCell m i.1 ×ˢ univ)
    by_cases hmi : (⟨m, i.1⟩ : Σ m, cell C m) = ⟨n, j⟩
    · obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 hmi
      rw [eq_of_heq hij]
      have : CompactSpace (closedBall (0 : Fin m → ℝ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      let f : closedBall (0 : Fin m → ℝ) 1 × I → X × I := fun q => (map m j q.1, q.2)
      have hf : Continuous f :=
        ((continuousOn m j).comp_continuous (continuous_subtype_val.comp continuous_fst)
          fun q => q.1.2).prodMk continuous_snd
      have hrange : range f = closedCell m j ×ˢ univ := by
        ext ⟨x, t⟩
        constructor
        · rintro ⟨⟨w, s⟩, h⟩
          simp only [f, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨mem_image_of_mem _ w.2, trivial⟩
        · rintro ⟨⟨w, hw, rfl⟩, -⟩
          exact ⟨(⟨w, hw⟩, t), rfl⟩
      rw [← hrange]
      refine continuousOn_range_of_comp hf F ?_
      have he : F ∘ f = fun q => Fc (q.1.1, q.2) := funext fun q => hcell q.1.1 q.1.2 q.2
      rw [he]
      exact hFc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, trivial⟩
    · exact hoff _ (disjoint_closedCell_openCell j
        (Subcomplex.closedCell_subset_of_mem _ i.2) hmi)

theorem continuousOn_ptH (hg : GoodCenter v₀ a) :
    ContinuousOn (ptH j v₀ ha) ((skel C n : Set X) ×ˢ univ) :=
  continuousOn_skel j _ ContinuousMap.fst (fun q => map n j (ballφ v₀ ha q))
    ((continuousOn n j).comp (ballφ v₀ ha).continuous.continuousOn fun q _ =>
      mem_closedBall_zero_iff.2 (norm_ballφ_le v₀ ha hg.1.le
        (mem_closedBall_zero_iff.1 ‹q ∈ closedBall 0 1 ×ˢ univ›.1) _))
    (fun v hv t => ptH_map j ha hg hv t) fun q hq => ptH_of_not_mem j v₀ ha hq

include ha in
theorem continuousOn_ptU (hg : GoodCenter v₀ a) :
    ContinuousOn (ptU j v₀ a) ((skel C n : Set X) ×ˢ univ) :=
  continuousOn_skel j _ (ContinuousMap.const _ 1) (fun q => ballU v₀ a q.1)
    ((ballU v₀ a).continuous.comp continuous_fst).continuousOn
    (fun _ hv t => ptU_map j ha hg hv t) fun _ hq => ptU_of_not_mem j v₀ hq

theorem ptH_mem (hg : GoodCenter v₀ a) {x : X} (hx : x ∈ (skel C n : Set X)) (t : I) :
    ptH j v₀ ha (x, t) ∈ (skel C n : Set X) := by
  by_cases h : x ∈ openCell n j
  · simp only [ptH, h, ite_true]
    refine closedCell_subset_skeletonLT n j (mem_image_of_mem _ ?_)
    exact mem_closedBall_zero_iff.2 (norm_ballφ_le v₀ ha hg.1.le
      (mem_ball_zero_iff.1 (symm_mem_ball j h)).le t)
  · rw [ptH_of_not_mem j v₀ ha h]; exact hx

/-- Regular NDR data for the point `Φ(v₀)` of the `n`-skeleton. -/
def skelNDR (hg : GoodCenter v₀ a) (hv₀ : v₀ ∈ ball 0 1) :
    NDRPair {y : (skel C n : Set X) | (y : X) = map n j v₀} where
  u := ⟨fun y => ptU j v₀ a (y.1, 0),
    (continuousOn_ptU j ha hg).comp_continuous (by fun_prop) fun y => ⟨y.2, trivial⟩⟩
  h := ⟨fun q => ⟨ptH j v₀ ha (q.1.1, q.2), ptH_mem j ha hg q.1.2 q.2⟩,
    ((continuousOn_ptH j ha hg).comp_continuous (by fun_prop)
      fun q => ⟨q.1.2, trivial⟩).subtype_mk _⟩
  preimage_zero := by
    ext ⟨x, hx⟩
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro h0
      by_cases h : x ∈ openCell n j
      · simp only [ptU, h, ite_true] at h0
        rw [← map_symm_of_mem j h, (ballU_eq_zero_iff v₀ ha _).1 h0]
      · rw [ptU_of_not_mem j v₀ (q := (x, 0)) h] at h0
        exact absurd h0 one_ne_zero
    · rintro rfl
      rw [ptU_map j ha hg (ball_subset_closedBall hv₀), (ballU_eq_zero_iff v₀ ha _).2 rfl]
  h_zero := fun y => by
    apply Subtype.ext
    change ptH j v₀ ha (y.1, 0) = y.1
    by_cases h : y.1 ∈ openCell n j
    · simp only [ptH, h, ite_true, ballφ_zero, map_symm_of_mem j h]
    · exact ptH_of_not_mem j v₀ ha h
  h_fix := fun y hy t => by
    apply Subtype.ext
    change ptH j v₀ ha (y.1, t) = y.1
    have hy' : (y : X) = map n j v₀ := hy
    rw [hy', ptH_map j ha hg (ball_subset_closedBall hv₀), ballφ_center]
  h_mem := fun y t h1 ht => by
    change ptH j v₀ ha (y.1, t) = map n j v₀
    change ptU j v₀ a (y.1, 0) < 1 at h1
    change ptU j v₀ a (y.1, 0) ≤ t at ht
    by_cases h : y.1 ∈ openCell n j
    · simp only [ptU, h, ite_true] at h1 ht
      simp only [ptH, h, ite_true]
      rw [ballφ_of_lt v₀ ha (lt_of_ballU_lt_one v₀ ha h1) ht]
    · rw [ptU_of_not_mem j v₀ (q := (y.1, 0)) h] at h1
      exact absurd h1 (lt_irrefl _)

/-- The homeomorphism between a subset `K ⊆ C` and its preimage in `C`. -/
def subsetHomeo {K : Set X} (hK : K ⊆ C) : K ≃ₜ {c : C | (c : X) ∈ K} where
  toFun y := ⟨⟨y.1, hK y.2⟩, y.2⟩
  invFun b := ⟨b.1.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **A point of an open cell.** For a relative CW complex `(C, D)` in a Hausdorff space and a
point `x₀` of an open cell, `{x₀} ⊂ C` is a closed HEP subspace, for targets in every universe. -/
theorem isClosedHEP_singleton_of_mem_openCell {x₀ : X} (hx : x₀ ∈ openCell n j) :
    IsClosedHEP.{w} ({⟨x₀, openCell_subset_complex n j hx⟩} : Set C) := by
  obtain ⟨v₀, hv₀, rfl⟩ := hx
  obtain ⟨ha, hg⟩ := goodCenter_of_mem_ball hv₀
  have hK : IsClosedHEP.{u} {c : C | (c : X) ∈ (skel C n : Set X)} :=
    isClosedHEP_subcomplex (skel C n)
  have hA : IsClosedHEP.{u} (Subtype.val ⁻¹'
      ({⟨map n j v₀, openCell_subset_complex n j (mem_image_of_mem _ hv₀)⟩} : Set C) :
      Set {c : C | (c : X) ∈ (skel C n : Set X)}) := by
    refine isClosedHEP_of_homeomorph (subsetHomeo (skel C n).subset_complex)
      (T := {y : (skel C n : Set X) | (y : X) = map n j v₀}) ?_
      (skelNDR j ha hg hv₀).isClosedHEP
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, Subtype.ext_iff]
    rfl
  refine isClosedHEP_trans ?_ hK hA
  rintro _ rfl
  exact closedCell_subset_skeletonLT n j (mem_image_of_mem _ (ball_subset_closedBall hv₀))

/-- **Relative CW complexes.** Every point of `C \ D` of a relative CW complex `(C, D)` in a
Hausdorff space gives a closed HEP subspace `{x₀} ⊂ C`. -/
theorem isClosedHEP_singleton_relCW (x₀ : C) (hx : (x₀ : X) ∉ D) :
    IsClosedHEP.{w} ({x₀} : Set C) := by
  have hx' : (x₀ : X) ∈ D ∪ ⋃ (m : ℕ) (i : cell C m), openCell m i := by
    rw [union_iUnion_openCell_eq_complex]; exact x₀.2
  rcases hx' with hD | hx'
  · exact absurd hD hx
  obtain ⟨m, i, hmi⟩ : ∃ m, ∃ i : cell C m, (x₀ : X) ∈ openCell m i := by
    simpa only [mem_iUnion] using hx'
  exact isClosedHEP_singleton_of_mem_openCell i hmi

end Space

section Absolute

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- For any point `x₀` of a CW complex `C` in a Hausdorff
space, the singleton `{x₀} ⊂ C` is closed and has the homotopy extension property, for targets in
every universe. -/
theorem isClosedHEP_singleton_cw (x₀ : C) : IsClosedHEP.{w} ({x₀} : Set C) :=
  isClosedHEP_singleton_relCW x₀ (notMem_empty _)

end Absolute

end StableAdams.ArithmeticFractureSquare.CWHEP
