/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import TauCeti.Topology.Homotopy.Cube.Radius
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The radial push lemma (tom Dieck, *Algebraic Topology*, Lemma 6.9.1, band form)

For a closed band `[α, β] ⊆ (0, 1)` and a cube `I^L`, let `bandCount α β y` be the number of
coordinates of `y` lying in `[α, β]`. Let `f : I^L → Y` and `S ⊆ Y`, and suppose every boundary point
`y ∈ ∂I^L` with `f y ∈ S` has at least `r ≤ |L|` coordinates in the band. Then `f` is homotopic relative to
`∂I^L`, through maps with values in `range f`, to a map `g` such that every `y` with `g y ∈ S` has at least
`r` coordinates in the band (`exists_band_push`).

The homotopy is `f ∘ D_u`, where `D_u` is a deformation of the cube relative to its boundary. After a
coordinatewise piecewise-linear reparametrization `Φ` moving the centre of the band to `1 / 2`, `D_1` is the radial
projection from the centre of the cube which collapses the shell outside a small concentric
cube onto the boundary (`radialPush`, built from `cubeScale`). A point of the inner cube has all its
coordinates in the band. A point `z` of the shell is sent to the boundary by a factor `t ≥ 1` about the centre,
so each coordinate of `z` lies between `1 / 2` and the corresponding coordinate of its image, and
band membership of the image passes to `z`.
-/

noncomputable section

open Set TauCeti
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {L : Type*} [Fintype L]

/-! ### Radial deformation about the centre -/

/-- The radial scale factor `(1 - u) + u / max(r(z), ρ)`. -/
def radScale (ρ : ℝ) (u : I) (z : I^L) : ℝ := (1 - (u : ℝ)) + u / max (cubeRadius z) ρ

theorem continuous_radScale {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous fun q : I × (I^L) => radScale ρ q.1 q.2 := by
  unfold radScale
  refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).div
      ((continuous_cubeRadius.comp continuous_snd).max continuous_const) fun q => ?_)
  exact (lt_max_of_lt_right hρ).ne'

/-- The radial deformation `u ↦ cubeScale (radScale ρ u z) z`. -/
def radialHom {ρ : ℝ} (hρ : 0 < ρ) : C(I × (I^L), I^L) :=
  ⟨fun q => cubeScale (radScale ρ q.1 q.2) q.2,
    continuous_cubeScale.comp ((continuous_radScale hρ).prodMk continuous_snd)⟩

theorem radialHom_zero {ρ : ℝ} (hρ : 0 < ρ) (z : I^L) : radialHom hρ (0, z) = z := by
  change cubeScale (radScale ρ 0 z) z = z
  simp [radScale]

theorem radialHom_boundary {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (u : I) {z : I^L}
    (hz : z ∈ Cube.boundary L) : radialHom hρ (u, z) = z := by
  change cubeScale (radScale ρ u z) z = z
  have hr : cubeRadius z = 1 := (cubeRadius_eq_one_iff z).2 hz
  have : radScale ρ u z = 1 := by
    unfold radScale; rw [hr, max_eq_left hρ1]; ring
  rw [this, cubeScale_one]

/-- **The centred radial property.** Let `[α, β]` contain `[1/2 - ρ/2, 1/2 + ρ/2]`. Then every point
`z` either has all coordinates in `[α, β]`, or is pushed by `radialHom` at time `1` to the boundary,
and every coordinate of its image lying in `[α, β]` comes from a coordinate of `z` in `[α, β]`. -/
theorem radialHom_one_band {ρ α β : ℝ} (hρ : 0 < ρ) (hα : α ≤ 1 / 2 - ρ / 2)
    (hβ : 1 / 2 + ρ / 2 ≤ β) (z : I^L) :
    (∀ i, (z i : ℝ) ∈ Icc α β) ∨
      (radialHom hρ (1, z) ∈ Cube.boundary L ∧
        ∀ i, ((radialHom hρ (1, z) i : I) : ℝ) ∈ Icc α β → (z i : ℝ) ∈ Icc α β) := by
  rcases le_or_gt (cubeRadius z) ρ with hr | hr
  · left
    intro i
    have := abs_sub_half_le_cubeRadius z i
    rw [abs_le] at this
    constructor <;> linarith
  · right
    have hr0 : 0 < cubeRadius z := hρ.trans hr
    have hs : radScale ρ 1 z = 1 / cubeRadius z := by
      unfold radScale; rw [max_eq_left hr.le]; norm_num
    have hsr : 1 / cubeRadius z * cubeRadius z ≤ 1 := by rw [one_div_mul_cancel hr0.ne']
    have happ (i : L) : ((radialHom hρ (1, z) i : I) : ℝ) =
        1 / 2 + ((z i : ℝ) - 1 / 2) * (1 / cubeRadius z) := by
      change ((cubeScale (radScale ρ 1 z) z i : I) : ℝ) = _
      rw [hs, cubeScale_apply_coe (by positivity) hsr]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← cubeRadius_eq_one_iff]
      change cubeRadius (cubeScale (radScale ρ 1 z) z) = 1
      rw [hs, cubeRadius_cubeScale (by positivity) hsr, one_div_mul_cancel hr0.ne']
    · rw [happ] at hi
      have hr1 := cubeRadius_le_one z
      -- `z i = (1 - r) / 2 + r * (image i)`, a convex combination of `1 / 2` and the image coordinate.
      have key : (z i : ℝ) = (1 - cubeRadius z) * (1 / 2) +
          cubeRadius z * (1 / 2 + ((z i : ℝ) - 1 / 2) * (1 / cubeRadius z)) := by
        field_simp; ring
      obtain ⟨h1, h2⟩ := hi
      constructor
      · rw [key]; nlinarith
      · rw [key]; nlinarith

/-! ### Moving a point of the interval to the centre -/

/-- The piecewise linear homeomorphism of `I` sending `a` to `1 / 2`. -/
def toHalf (a : ℝ) (x : ℝ) : ℝ := if x ≤ a then x / (2 * a) else 1 / 2 + (x - a) / (2 * (1 - a))

/-- Its inverse. -/
def fromHalf (a : ℝ) (y : ℝ) : ℝ := if y ≤ 1 / 2 then 2 * a * y else a + (y - 1 / 2) * (2 * (1 - a))

variable {a : ℝ}

theorem continuous_toHalf (ha : 0 < a) (_ha1 : a < 1) : Continuous (toHalf a) := by
  unfold toHalf
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  rw [hx]; field_simp; ring

theorem continuous_fromHalf : Continuous (fromHalf a) := by
  unfold fromHalf
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  rw [hx]; ring

theorem toHalf_mono (ha : 0 < a) (ha1 : a < 1) {x y : ℝ} (h : x ≤ y) : toHalf a x ≤ toHalf a y := by
  have h2a : 0 < 2 * a := by linarith
  have h2b : 0 < 2 * (1 - a) := by linarith
  unfold toHalf
  split_ifs with hx hy hy
  · exact div_le_div_of_nonneg_right h h2a.le
  · have : x / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ h2a]; linarith
    have : 0 ≤ (y - a) / (2 * (1 - a)) := div_nonneg (by linarith) h2b.le
    linarith
  · exact absurd (h.trans hy) hx
  · have := div_le_div_of_nonneg_right (sub_le_sub_right h a) h2b.le
    linarith

theorem fromHalf_mono (ha : 0 < a) (_ha1 : a < 1) {x y : ℝ} (h : x ≤ y) :
    fromHalf a x ≤ fromHalf a y := by
  unfold fromHalf
  split_ifs with hx hy hy
  · nlinarith
  · nlinarith
  · exact absurd (h.trans hy) hx
  · nlinarith

theorem fromHalf_toHalf (ha : 0 < a) (ha1 : a < 1) (x : ℝ) : fromHalf a (toHalf a x) = x := by
  have h2a : (2 * a) ≠ 0 := by positivity
  have h2b : (2 * (1 - a)) ≠ 0 := by
    have : 0 < 1 - a := by linarith
    positivity
  unfold toHalf
  split_ifs with hx
  · have hle : x / (2 * a) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    unfold fromHalf; simp only [hle, ↓reduceIte]; field_simp
  · have hgt : ¬ (1 / 2 + (x - a) / (2 * (1 - a)) ≤ 1 / 2) := by
      push Not
      have : 0 < (x - a) / (2 * (1 - a)) := div_pos (by linarith) (by
        have : 0 < 1 - a := by linarith
        positivity)
      linarith
    have h1a : (1 - a) ≠ 0 := by linarith
    unfold fromHalf; simp only [hgt, ↓reduceIte]; field_simp; ring

theorem toHalf_fromHalf (ha : 0 < a) (ha1 : a < 1) (y : ℝ) : toHalf a (fromHalf a y) = y := by
  have h2a : (2 * a) ≠ 0 := by positivity
  have h1a : 0 < 1 - a := by linarith
  unfold fromHalf
  split_ifs with hy
  · have hle : 2 * a * y ≤ a := by nlinarith
    unfold toHalf; simp only [hle, ↓reduceIte]; field_simp
  · push Not at hy
    have hgt : ¬ (a + (y - 1 / 2) * (2 * (1 - a)) ≤ a) := by
      push Not; nlinarith
    unfold toHalf; simp only [hgt, ↓reduceIte]; field_simp; ring

theorem toHalf_mem (ha : 0 < a) (ha1 : a < 1) (x : I) : toHalf a x ∈ I := by
  have h0 : toHalf a 0 = 0 := by simp [toHalf, ha.le]
  have h1 : toHalf a 1 = 1 := by
    have h1a : (1 - a) ≠ 0 := by linarith
    have hn : ¬ ((1 : ℝ) ≤ a) := by linarith
    unfold toHalf; simp only [hn, ↓reduceIte]; field_simp; ring
  exact ⟨h0 ▸ toHalf_mono ha ha1 x.2.1, h1 ▸ toHalf_mono ha ha1 x.2.2⟩

theorem fromHalf_mem (ha : 0 < a) (ha1 : a < 1) (y : I) : fromHalf a y ∈ I := by
  have h0 : fromHalf a 0 = 0 := by simp [fromHalf]
  have h1 : fromHalf a 1 = 1 := by
    have hn : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    unfold fromHalf; simp only [hn, ↓reduceIte]; ring
  exact ⟨h0 ▸ fromHalf_mono ha ha1 y.2.1, h1 ▸ fromHalf_mono ha ha1 y.2.2⟩

/-- The homeomorphism `I ≃ₜ I` sending `a` to `1 / 2`. -/
def halfHomeo (ha : 0 < a) (ha1 : a < 1) : I ≃ₜ I where
  toFun x := ⟨toHalf a x, toHalf_mem ha ha1 x⟩
  invFun y := ⟨fromHalf a y, fromHalf_mem ha ha1 y⟩
  left_inv x := Subtype.ext (fromHalf_toHalf ha ha1 x)
  right_inv y := Subtype.ext (toHalf_fromHalf ha ha1 y)
  continuous_toFun := ((continuous_toHalf ha ha1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_fromHalf.comp continuous_subtype_val).subtype_mk _

theorem halfHomeo_mem_Icc_iff (ha : 0 < a) (ha1 : a < 1) {α β : ℝ} (x : I) :
    ((halfHomeo ha ha1 x : I) : ℝ) ∈ Icc (toHalf a α) (toHalf a β) ↔ (x : ℝ) ∈ Icc α β := by
  change toHalf a x ∈ Icc (toHalf a α) (toHalf a β) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have := fromHalf_mono ha ha1 h1
    have := fromHalf_mono ha ha1 h2
    rw [fromHalf_toHalf ha ha1, fromHalf_toHalf ha ha1] at *
    exact ⟨by assumption, by assumption⟩
  · rintro ⟨h1, h2⟩
    exact ⟨toHalf_mono ha ha1 h1, toHalf_mono ha ha1 h2⟩

theorem halfHomeo_zero (ha : 0 < a) (ha1 : a < 1) : halfHomeo ha ha1 0 = 0 :=
  Subtype.ext (by simp [halfHomeo, toHalf, ha.le])

theorem halfHomeo_one (ha : 0 < a) (ha1 : a < 1) : halfHomeo ha ha1 1 = 1 := by
  apply Subtype.ext
  change toHalf a 1 = 1
  have hn : ¬ ((1 : ℝ) ≤ a) := by linarith
  unfold toHalf; simp only [hn, ↓reduceIte]
  have : (1 - a) ≠ 0 := by linarith
  field_simp; ring

/-- The coordinatewise reparametrization of the cube. -/
def cubeHalf (ha : 0 < a) (ha1 : a < 1) : (I^L) ≃ₜ (I^L) :=
  Homeomorph.piCongrRight fun _ => halfHomeo ha ha1

omit [Fintype L] in
theorem cubeHalf_mem_boundary (ha : 0 < a) (ha1 : a < 1) (y : I^L) :
    cubeHalf ha ha1 y ∈ Cube.boundary L ↔ y ∈ Cube.boundary L := by
  simp only [Cube.boundary, mem_ofPred_eq]
  refine exists_congr fun i => ?_
  change halfHomeo ha ha1 (y i) = 0 ∨ halfHomeo ha ha1 (y i) = 1 ↔ _
  have h0 : halfHomeo ha ha1 (y i) = 0 ↔ y i = 0 := by
    conv_lhs => rw [← halfHomeo_zero ha ha1]
    exact (halfHomeo ha ha1).injective.eq_iff
  have h1 : halfHomeo ha ha1 (y i) = 1 ↔ y i = 1 := by
    conv_lhs => rw [← halfHomeo_one ha ha1]
    exact (halfHomeo ha ha1).injective.eq_iff
  rw [h0, h1]

/-! ### The band push -/

open Classical in
/-- The number of coordinates of `y` in the band `[α, β]`. -/
def bandCount (α β : ℝ) (y : I^L) : ℕ := (Finset.univ.filter fun i => (y i : ℝ) ∈ Icc α β).card

/-- **The band push lemma.** Let `0 < α < a < β < 1` and `r ≤ |L|`. If every boundary point
`y` with `f y ∈ S` has at least `r` coordinates in `[α, β]`, then `f` is homotopic relative to the
boundary, through maps of the form `f ∘ D`, to a map `g` such that every `y` with `g y ∈ S` has at
least `r` coordinates in `[α, β]`. -/
theorem exists_band_push {Y : Type*} [TopologicalSpace Y] (f : C(I^L, Y)) (S : Set Y)
    {α β : ℝ} (hα : 0 < α) (hαa : α < a) (haβ : a < β) (hβ : β < 1) {r : ℕ}
    (hr : r ≤ Fintype.card L)
    (hbd : ∀ y ∈ Cube.boundary L, f y ∈ S → r ≤ bandCount α β y) :
    ∃ H : C(I × (I^L), Y), (∀ y, H (0, y) = f y) ∧
      (∀ t y, y ∈ Cube.boundary L → H (t, y) = f y) ∧ (∀ z, ∃ y, H z = f y) ∧
      ∀ y, H (1, y) ∈ S → r ≤ bandCount α β y := by
  classical
  have ha : 0 < a := hα.trans hαa
  have ha1 : a < 1 := haβ.trans hβ
  let Φ := cubeHalf (L := L) ha ha1
  -- The band in the reparametrized coordinates contains a neighbourhood of `1 / 2`.
  have hmid : toHalf a a = 1 / 2 := by
    unfold toHalf; simp only [le_rfl, ↓reduceIte]; field_simp
  have hαm : toHalf a α < 1 / 2 := by
    unfold toHalf; simp only [hαa.le, ↓reduceIte]
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hβm : 1 / 2 < toHalf a β := by
    unfold toHalf; simp only [(not_le.2 haβ), ↓reduceIte]
    have : 0 < (β - a) / (2 * (1 - a)) := div_pos (by linarith) (by
      have : 0 < 1 - a := by linarith
      positivity)
    linarith
  set ρ := min (1 - 2 * toHalf a α) (2 * toHalf a β - 1) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ 1 := by
    have h0 : 0 ≤ toHalf a α := by
      have := toHalf_mono ha ha1 hα.le
      rwa [show toHalf a 0 = 0 by simp [toHalf, ha.le]] at this
    exact (min_le_left _ _).trans (by linarith)
  have hρα : toHalf a α ≤ 1 / 2 - ρ / 2 := by
    have := min_le_left (1 - 2 * toHalf a α) (2 * toHalf a β - 1); linarith
  have hρβ : 1 / 2 + ρ / 2 ≤ toHalf a β := by
    have := min_le_right (1 - 2 * toHalf a α) (2 * toHalf a β - 1); linarith
  -- The deformation `D_u = Φ⁻¹ ∘ radial_u ∘ Φ` of the cube relative to its boundary.
  let D : C(I × (I^L), I^L) :=
    ⟨fun q => Φ.symm (radialHom hρ (q.1, Φ q.2)), by
      refine Φ.symm.continuous.comp ((radialHom hρ).continuous.comp ?_)
      exact continuous_fst.prodMk (Φ.continuous.comp continuous_snd)⟩
  have hD (u : I) (y : I^L) : D (u, y) = Φ.symm (radialHom hρ (u, Φ y)) := rfl
  refine ⟨f.comp D, fun y => ?_, fun t y hy => ?_, fun z => ⟨D z, rfl⟩, fun y hy => ?_⟩
  · simp [hD, radialHom_zero]
  · change f (D (t, y)) = f y
    rw [hD, radialHom_boundary hρ hρ1 t ((cubeHalf_mem_boundary ha ha1 y).2 hy),
      Homeomorph.symm_apply_apply]
  · change f (D (1, y)) ∈ S at hy
    have hcoord (i : L) : ((Φ y i : I) : ℝ) ∈ Icc (toHalf a α) (toHalf a β) ↔ (y i : ℝ) ∈ Icc α β :=
      halfHomeo_mem_Icc_iff ha ha1 (y i)
    rcases radialHom_one_band hρ hρα hρβ (Φ y) with hall | ⟨hbdry, hband⟩
    · have : bandCount α β y = Fintype.card L := by
        unfold bandCount
        rw [Finset.filter_true_of_mem fun i _ => (hcoord i).1 (hall i), Finset.card_univ]
      rw [this]; exact hr
    · have hDb : D (1, y) ∈ Cube.boundary L := by
        rw [hD, ← cubeHalf_mem_boundary ha ha1, Homeomorph.apply_symm_apply]; exact hbdry
      refine (hbd _ hDb hy).trans (Finset.card_le_card fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 : ((Φ (D (1, y)) i : I) : ℝ) ∈ Icc (toHalf a α) (toHalf a β) :=
        (halfHomeo_mem_Icc_iff ha ha1 _).2 hi
      rw [hD, Homeomorph.apply_symm_apply] at h1
      exact (hcoord i).1 (hband i h1)

end StableAdams.PLocalPicardGroup.HomotopyExcision
