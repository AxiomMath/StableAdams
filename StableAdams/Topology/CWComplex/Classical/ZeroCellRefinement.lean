module

public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Module
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.Classical.Cylinder

@[expose] public section

/-!
# Refining a CW structure so that a chosen point is a zero-cell

For every point `p` of a CW complex `C` (Mathlib's classical `CWComplex`) in a Hausdorff space
there is a CW structure on the same set `C` (same subspace topology) in which `p` is a `0`-cell.
Only finitely many old cells are changed, all of dimension at most that of the old open cell
containing `p`, and each changed old open cell is a finite union of new open cells of no larger
dimension; every other old cell is a cell of the new structure with the same characteristic map.

Route (in sup-norm ball coordinates).
* `cellPE`: a map continuous on the closed ball, injective on the open ball and with
  `f (ball) ∩ f (sphere) = ∅` is a characteristic map (its inverse is continuous because the
  closed ball is compact and `X` is Hausdorff). No explicit inverse formulas are needed.
* `refine`: replacing one cell `e` by finitely many cells of dimension `≤ dim e` whose open cells
  partition `e`'s open cell, whose closed cells lie in `e`'s closed cell and whose frontiers lie in
  finitely many lower-dimensional (old or new) closed cells, is again a CW structure.
* The geometry: for `a` in the open `n`-ball and the north pole `q`, the vertex `a`, the spoke
  `(a, q)` and the `n`-cell `(u, s) ↦ (1 - r) a + r σ(u)` (`r = (s + 1)/2`) where
  `σ : D^{n-1} → ∂D^n` collapses `∂D^{n-1}` to `q` and is a bijection of the open ball onto
  `∂D^n \ {q}`, `σ(u) = τ(u)/‖τ(u)‖`, `τ(u) = (2‖u‖ - 1, (1 - ‖u‖) u)`.
* The induction on the dimension of the open cell containing `p`: first make `φ(q)` a vertex
  (it lies in a lower-dimensional open cell), then refine the cell of `p`.
-/

open Metric Set Topology Function

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWHEP

namespace ZeroCell

/-! ### Rays from an interior point of the unit ball -/

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_combo_le (a b : E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
  calc _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]

theorem norm_combo_lt_one {a b : E} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) : ‖(1 - t) • a + t • b‖ < 1 := by
  have := norm_combo_le a b h0 h1.le
  nlinarith

theorem norm_combo_le_one {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ‖(1 - t) • a + t • b‖ ≤ 1 := by
  have := norm_combo_le a b h0 h1
  nlinarith

theorem ray_param_le {a b b' : E} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ = 1) {r r' : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r') (h : (1 - r) • a + r • b = (1 - r') • a + r' • b') : r = r' := by
  by_contra hne
  have hlt : r < r' := lt_of_le_of_ne hrr hne
  have key : r' • b' = (r' - r) • a + r • b := by
    have : r' • b' = (1 - r) • a + r • b - (1 - r') • a := by rw [h]; abel
    rw [this]; module
  have h1 : ‖r' • b'‖ = r' := by rw [norm_smul, hb', Real.norm_of_nonneg (by linarith)]; ring
  have h2 : ‖(r' - r) • a + r • b‖ ≤ (r' - r) * ‖a‖ + r * ‖b‖ := by
    calc _ ≤ ‖(r' - r) • a‖ + ‖r • b‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr]
  rw [← key, h1] at h2
  nlinarith

/-- Two points on rays from an interior point `a` to boundary points coincide only if the rays and
parameters do. -/
theorem ray_unique {a b b' : E} (ha : ‖a‖ < 1) (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (h : (1 - r) • a + r • b = (1 - r') • a + r' • b') :
    r = r' ∧ b = b' := by
  have hrr : r = r' := by
    rcases le_total r r' with hle | hle
    · exact ray_param_le ha hb.le hb' hr.le hle h
    · exact (ray_param_le ha hb'.le hb hr'.le hle h.symm).symm
  subst hrr
  refine ⟨rfl, ?_⟩
  have : r • b = r • b' := add_left_cancel h
  exact smul_right_injective E hr.ne' this

/-- Every point `w ≠ a` of the closed unit ball lies on a ray from the interior point `a` to a
boundary point, with parameter `< 1` when `w` is interior. -/
theorem ray_exists {a w : E} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (hwa : w ≠ a) :
    ∃ b : E, ∃ t : ℝ, ‖b‖ = 1 ∧ 0 < t ∧ t ≤ 1 ∧ w = (1 - t) • a + t • b ∧
      (‖w‖ < 1 → t < 1) := by
  set d := ‖w - a‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hwa)
  set f : ℝ → ℝ := fun l => ‖a + l • (w - a)‖ with hf
  have hfc : Continuous f := by fun_prop
  set L : ℝ := 2 / d + 1
  have hL1 : 1 ≤ L := by have : 0 < 2 / d := by positivity
                         linarith
  have hfL : 1 ≤ f L := by
    have h1 : ‖L • (w - a)‖ ≤ ‖a + L • (w - a)‖ + ‖a‖ := by
      calc ‖L • (w - a)‖ = ‖(a + L • (w - a)) - a‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    have h2 : L * d = 2 + d := by
      simp only [L]; field_simp
    change 1 ≤ ‖a + L • (w - a)‖
    nlinarith
  have hf1 : f 1 = ‖w‖ := by simp [hf]
  obtain ⟨l, ⟨hl1, hlL⟩, hfl⟩ :=
    intermediate_value_Icc hL1 hfc.continuousOn ⟨by rw [hf1]; exact hw, hfL⟩
  have hl0 : 0 < l := by linarith
  refine ⟨a + l • (w - a), l⁻¹, hfl, inv_pos.2 hl0, inv_le_one_of_one_le₀ hl1, ?_, ?_⟩
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]; module
  · intro hw1
    have : l ≠ 1 := by
      rintro rfl
      rw [hf1] at hfl
      linarith
    exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne hl1 (Ne.symm this))

end Ray

/-! ### Coordinates on `Fin (m + 1) → ℝ` -/

section Coords

variable {m : ℕ}

theorem norm_cons (z : ℝ) (x : Fin m → ℝ) :
    ‖(Fin.cons z x : Fin (m + 1) → ℝ)‖ = max |z| ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ]
      exact (norm_le_pi_norm x j).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · have := norm_le_pi_norm (Fin.cons z x : Fin (m + 1) → ℝ) 0
      simpa using this
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have := norm_le_pi_norm (Fin.cons z x : Fin (m + 1) → ℝ) j.succ
      simpa using this

theorem norm_eq_max (v : Fin (m + 1) → ℝ) : ‖v‖ = max |v 0| ‖Fin.tail v‖ := by
  conv_lhs => rw [← Fin.cons_self_tail v]
  exact norm_cons _ _

theorem smul_cons (c z : ℝ) (x : Fin m → ℝ) :
    c • (Fin.cons z x : Fin (m + 1) → ℝ) = Fin.cons (c * z) (c • x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem continuous_cons {α : Type*} [TopologicalSpace α] {f : α → ℝ} {g : α → Fin m → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (Fin.cons (f x) (g x) : Fin (m + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp hg

/-- The north pole `(1, 0)` of the sup-norm sphere. -/
def north : Fin (m + 1) → ℝ := Fin.cons 1 0

theorem norm_north : ‖(north : Fin (m + 1) → ℝ)‖ = 1 := by
  simp [north, norm_cons]

/-- `τ(u) = (2‖u‖ - 1, (1 - ‖u‖) u)`, never zero. -/
def tau (u : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons (2 * ‖u‖ - 1) ((1 - ‖u‖) • u)

theorem tau_ne_zero (u : Fin m → ℝ) : tau u ≠ 0 := by
  intro h
  have h0 : tau u 0 = 0 := by rw [h]; rfl
  have ht : Fin.tail (tau u) = 0 := by rw [h]; rfl
  simp only [tau, Fin.cons_zero] at h0
  simp only [tau, Fin.tail_cons] at ht
  have hρ : ‖u‖ = 1 / 2 := by linarith
  rcases smul_eq_zero.1 ht with h1 | h1
  · linarith
  · rw [h1, norm_zero] at hρ; norm_num at hρ

theorem continuous_tau : Continuous (tau : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
  continuous_cons (by fun_prop) (by fun_prop)

/-- `σ(u) = τ(u) / ‖τ(u)‖`: collapses the unit sphere to the north pole and maps the open ball
bijectively onto the unit sphere minus the north pole. -/
def sig (u : Fin m → ℝ) : Fin (m + 1) → ℝ := ‖tau u‖⁻¹ • tau u

theorem continuous_sig : Continuous (sig : (Fin m → ℝ) → Fin (m + 1) → ℝ) := by
  have h : Continuous fun u : Fin m → ℝ => ‖tau u‖ := continuous_tau.norm
  exact (h.inv₀ fun u => norm_ne_zero_iff.2 (tau_ne_zero u)).smul continuous_tau

theorem norm_sig (u : Fin m → ℝ) : ‖sig u‖ = 1 := by
  rw [sig, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (tau_ne_zero u))]

theorem sig_of_norm_eq_one {u : Fin m → ℝ} (hu : ‖u‖ = 1) : sig u = north := by
  have : tau u = north := by simp [tau, north, hu]; norm_num
  rw [sig, this, norm_north, inv_one, one_smul]

theorem tau_eq_smul_of_sig_eq {u u' : Fin m → ℝ} (h : sig u = sig u') :
    tau u = (‖tau u‖ * ‖tau u'‖⁻¹) • tau u' := by
  have hn := norm_ne_zero_iff.2 (tau_ne_zero u)
  rw [mul_smul, ← sig, ← h, sig, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem sig_injOn : InjOn (sig : (Fin m → ℝ) → Fin (m + 1) → ℝ) (ball 0 1) := by
  intro u hu u' hu' h
  rw [mem_ball_zero_iff] at hu hu'
  have hl := tau_eq_smul_of_sig_eq h
  set l := ‖tau u‖ * ‖tau u'‖⁻¹ with hl_def
  have hl0 : 0 < l := mul_pos (norm_pos_iff.2 (tau_ne_zero u))
    (inv_pos.2 (norm_pos_iff.2 (tau_ne_zero u')))
  rw [tau, tau, smul_cons, Fin.cons_inj] at hl
  obtain ⟨hhead, htail⟩ := hl
  set ρ := ‖u‖
  set ρ' := ‖u'‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ0' : 0 ≤ ρ' := norm_nonneg _
  have hnt : (1 - ρ) * ρ = l * ((1 - ρ') * ρ') := by
    have := congrArg norm htail
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hl0.le, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hfac : (ρ - ρ') * (2 * ρ * ρ' + 1 - ρ - ρ') = 0 := by
    linear_combination (ρ' - ρ' ^ 2) * hhead - (2 * ρ' - 1) * hnt
  have hpos : 0 < 2 * ρ * ρ' + 1 - ρ - ρ' := by nlinarith
  have hρρ : ρ = ρ' := by
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · linarith
  rcases eq_or_lt_of_le hρ0 with h0 | h0
  · have hu0 : u = 0 := norm_eq_zero.1 h0.symm
    have hu0' : u' = 0 := norm_eq_zero.1 (show ρ' = 0 by linarith)
    rw [hu0, hu0']
  · have hl1 : l = 1 := by
      rw [← hρρ] at hnt
      have : (1 - ρ) * ρ ≠ 0 := mul_ne_zero (by linarith) h0.ne'
      field_simp at hnt
      nlinarith [hnt]
    rw [hl1, one_smul, ← hρρ] at htail
    exact smul_right_injective _ (by linarith : (1 - ρ) ≠ 0) htail

theorem sig_ne_north {u : Fin m → ℝ} (hu : u ∈ ball (0 : Fin m → ℝ) 1) : sig u ≠ north := by
  intro h
  rw [mem_ball_zero_iff] at hu
  have hn := norm_pos_iff.2 (tau_ne_zero u)
  have h' : tau u = ‖tau u‖ • north := by
    rw [← h, sig, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set N := ‖tau u‖ with hN
  rw [tau, north, smul_cons, Fin.cons_inj] at h'
  obtain ⟨hhead, htail⟩ := h'
  rw [smul_zero] at htail
  rcases smul_eq_zero.1 htail with h1 | h1
  · linarith
  · have : ‖u‖ = 0 := by rw [h1, norm_zero]
    linarith

theorem sig_surj {b : Fin (m + 1) → ℝ} (hb : ‖b‖ = 1) (hbq : b ≠ north) :
    ∃ u ∈ ball (0 : Fin m → ℝ) 1, sig u = b := by
  set z := b 0
  set x := Fin.tail b
  have hbzx : b = Fin.cons z x := (Fin.cons_self_tail b).symm
  have hmax : max |z| ‖x‖ = 1 := by rw [← norm_eq_max]; exact hb
  by_cases hx : x = 0
  · rw [hx, norm_zero] at hmax
    have hz : |z| = 1 := by
      rcases le_total |z| 0 with h | h
      · rw [max_eq_right h] at hmax; norm_num at hmax
      · rwa [max_eq_left h] at hmax
    rcases abs_eq (zero_le_one) |>.1 hz with h | h
    · exact absurd (by rw [hbzx, hx, h]; rfl) hbq
    · refine ⟨0, mem_ball_self one_pos, ?_⟩
      have : tau (0 : Fin m → ℝ) = b := by
        rw [hbzx, hx, h]; simp [tau]
      rw [sig, this, hb, inv_one, one_smul]
  · set c := ‖x‖
    have hc0 : 0 < c := norm_pos_iff.2 hx
    have hc1 : c ≤ 1 := hmax ▸ le_max_right _ _
    have hz1 : |z| ≤ 1 := hmax ▸ le_max_left _ _
    set h : ℝ → ℝ := fun t => (2 * t - 1) * c - z * (t - t ^ 2)
    have hcont : Continuous h := by fun_prop
    obtain ⟨t, ⟨ht0, ht1⟩, hht⟩ :=
      intermediate_value_Ioo (zero_le_one' ℝ) hcont.continuousOn
        (show (0 : ℝ) ∈ Ioo (h 0) (h 1) by
          simp only [h, mem_Ioo]; constructor <;> nlinarith)
    simp only [h] at hht
    set u : Fin m → ℝ := (t / c) • x
    have hnu : ‖u‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      show t / c * c = t
      field_simp
    set μ := t * (1 - t) / c
    have hμ : 0 < μ := by
      have : 0 < 1 - t := by linarith
      positivity
    have htau : tau u = μ • b := by
      rw [hbzx, smul_cons, tau, hnu]
      congr 1
      · simp only [μ]; field_simp; linarith
      · simp only [u, μ, smul_smul]; congr 1; field_simp
    refine ⟨u, by rw [mem_ball_zero_iff, hnu]; exact ht1, ?_⟩
    rw [sig, htau, norm_smul, hb, Real.norm_of_nonneg hμ.le, mul_one, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_smul]

end Coords

/-! ### Maps of the closed ball into itself, and cells built from them -/

section Good

/-- A self-map datum of balls from which a sub-cell of a cell is built: continuous on the closed
ball, preserving the closed and open balls, injective on the open ball, and keeping the images of
the open ball and of the sphere apart. -/
structure IsGood {k n : ℕ} (g : (Fin k → ℝ) → Fin n → ℝ) : Prop where
  cont : ContinuousOn g (closedBall 0 1)
  mapsTo_closedBall : MapsTo g (closedBall 0 1) (closedBall 0 1)
  mapsTo_ball : MapsTo g (ball 0 1) (ball 0 1)
  injOn : InjOn g (ball 0 1)
  disj : Disjoint (g '' ball 0 1) (g '' sphere 0 1)

theorem mem_sphere_of_closedBall_not_ball {k : ℕ} {x : Fin k → ℝ}
    (h1 : x ∈ closedBall (0 : Fin k → ℝ) 1) (h2 : x ∉ ball (0 : Fin k → ℝ) 1) :
    x ∈ sphere (0 : Fin k → ℝ) 1 :=
  (CWCylinder.mem_sphere_iff_closedBall x).2 ⟨h1, h2⟩

theorem mem_ball_zero_dim (x : Fin 0 → ℝ) : x ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim x 0]; exact mem_ball_self one_pos

theorem norm_tail_one (s : Fin 1 → ℝ) : ‖Fin.tail s‖ = 0 := by
  rw [Subsingleton.elim (Fin.tail s) 0, norm_zero]

theorem norm_fin_one (s : Fin 1 → ℝ) : ‖s‖ = |s 0| := by
  rw [norm_eq_max, norm_tail_one, max_eq_left (abs_nonneg _)]

theorem abs_head_le {m : ℕ} (v : Fin (m + 1) → ℝ) : |v 0| ≤ ‖v‖ := by
  rw [norm_eq_max]; exact le_max_left _ _

theorem norm_tail_le {m : ℕ} (v : Fin (m + 1) → ℝ) : ‖Fin.tail v‖ ≤ ‖v‖ := by
  rw [norm_eq_max]; exact le_max_right _ _

end Good

section CellMap

variable {X : Type u} {k n : ℕ}

/-- The partial equivalence of a map injective on the open ball, with source the open ball. -/
def cellPE (f : (Fin k → ℝ) → X) (hf : InjOn f (ball 0 1)) : PartialEquiv (Fin k → ℝ) X :=
  hf.toPartialEquiv f (ball 0 1)

theorem cellPE_source (f : (Fin k → ℝ) → X) (hf : InjOn f (ball 0 1)) :
    (cellPE f hf).source = ball 0 1 := rfl

theorem coe_cellPE (f : (Fin k → ℝ) → X) (hf : InjOn f (ball 0 1)) : ⇑(cellPE f hf) = f := rfl

theorem cellPE_target (f : (Fin k → ℝ) → X) (hf : InjOn f (ball 0 1)) :
    (cellPE f hf).target = f '' ball 0 1 := rfl

variable (φ : PartialEquiv (Fin n → ℝ) X)

theorem injOn_comp (hφ : φ.source = ball 0 1) {g : (Fin k → ℝ) → Fin n → ℝ} (hg : IsGood g) :
    InjOn (φ ∘ g) (ball 0 1) :=
  (hφ ▸ φ.injOn).comp hg.injOn hg.mapsTo_ball

theorem disjoint_image_of_ball (hφ : φ.source = ball 0 1) {A B : Set (Fin n → ℝ)}
    (hA : A ⊆ ball 0 1) (hB : B ⊆ ball 0 1) (h : Disjoint A B) : Disjoint (φ '' A) (φ '' B) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have : y = x := (hφ ▸ φ.injOn) (hB hy) (hA hx) hxy
  exact disjoint_left.1 h hx (this ▸ hy)

theorem disj_comp (hφ : φ.source = ball 0 1)
    (hφd : Disjoint (φ '' ball 0 1) (φ '' sphere 0 1)) {g : (Fin k → ℝ) → Fin n → ℝ}
    (hg : IsGood g) : Disjoint ((φ ∘ g) '' ball 0 1) ((φ ∘ g) '' sphere 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
  have hgx := hg.mapsTo_ball hx
  have hgx' := hg.mapsTo_closedBall (sphere_subset_closedBall hx')
  by_cases hb : g x' ∈ ball (0 : Fin n → ℝ) 1
  · have : g x' = g x := (hφ ▸ φ.injOn) hb hgx hxx
    exact disjoint_left.1 hg.disj ⟨x, hx, rfl⟩ ⟨x', hx', this⟩
  · exact disjoint_left.1 hφd ⟨g x, hgx, rfl⟩
      ⟨g x', mem_sphere_of_closedBall_not_ball hgx' hb, hxx⟩

variable [TopologicalSpace X]

/-- The inverse of a map continuous on the closed ball and injective on the open ball, whose
images of the open ball and of the sphere are disjoint, is continuous (compact to Hausdorff). -/
theorem continuousOn_cellPE_symm [T2Space X] {f : (Fin k → ℝ) → X} (hf : InjOn f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) (hd : Disjoint (f '' ball 0 1) (f '' sphere 0 1)) :
    ContinuousOn (cellPE f hf).symm (cellPE f hf).target := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ closedBall 0 1), (((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
    (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, x, hx, rfl⟩
    have hsx : (cellPE f hf).symm (f x) = x := (cellPE f hf).left_inv hx
    refine ⟨⟨x, ⟨?_, ball_subset_closedBall hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    have : (cellPE f hf).symm (f x) ∈ t := hyt
    rwa [hsx] at this
  · rintro ⟨⟨x, ⟨hxt, hxc⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    have hxb : x ∈ ball (0 : Fin k → ℝ) 1 := by
      by_contra hxb
      exact hd.ne_of_mem hy ⟨x, mem_sphere_of_closedBall_not_ball hxc hxb, rfl⟩ rfl
    have h' : (cellPE f hf).symm (f x) = x := (cellPE f hf).left_inv hxb
    show (cellPE f hf).symm (f x) ∈ t
    rw [h']; exact hxt

theorem continuousOn_comp (hφc : ContinuousOn φ (closedBall 0 1))
    {g : (Fin k → ℝ) → Fin n → ℝ} (hg : IsGood g) : ContinuousOn (φ ∘ g) (closedBall 0 1) :=
  hφc.comp hg.cont hg.mapsTo_closedBall

end CellMap

/-! ### The vertex, the spoke and the slit cell -/

section Pieces

section Combo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem combo_eq_left_iff {a b : E} (hab : b ≠ a) (t : ℝ) : (1 - t) • a + t • b = a ↔ t = 0 := by
  have e : (1 - t) • a + t • b - a = t • (b - a) := by module
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_right hab, fun h => Or.inl h⟩

theorem combo_eq_right_iff {a b : E} (hab : b ≠ a) (t : ℝ) : (1 - t) • a + t • b = b ↔ t = 1 := by
  have e : (1 - t) • a + t • b - b = (1 - t) • (a - b) := by module
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h => (h.resolve_right (Ne.symm hab)).symm, fun h => Or.inl h.symm⟩

omit [NormedSpace ℝ E] in
theorem ne_of_norm_lt {a b : E} (ha : ‖a‖ < 1) (hb : ‖b‖ = 1) : b ≠ a := by
  rintro rfl; linarith

end Combo

variable {m : ℕ} (a : Fin (m + 1) → ℝ)

/-- The vertex: the constant map at `a`. -/
def g0 : (Fin 0 → ℝ) → Fin (m + 1) → ℝ := fun _ => a

/-- The spoke from `a` to the north pole. -/
def g1 (s : Fin 1 → ℝ) : Fin (m + 1) → ℝ :=
  (1 - (s 0 + 1) / 2) • a + ((s 0 + 1) / 2) • north

/-- The slit cell `v ↦ (1 - r) a + r σ(tail v)`, `r = (v 0 + 1) / 2`. -/
def gn (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  (1 - (v 0 + 1) / 2) • a + ((v 0 + 1) / 2) • sig (Fin.tail v)

variable {a}

theorem continuous_tail' : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

theorem continuous_gn : Continuous (gn a) := by
  unfold gn
  have h0 : Continuous fun v : Fin (m + 1) → ℝ => (v 0 + 1) / 2 := by fun_prop
  exact ((continuous_const.sub h0).smul continuous_const).add
    (h0.smul (continuous_sig.comp continuous_tail'))

theorem r_mem_of_closedBall {k : ℕ} {v : Fin (k + 1) → ℝ}
    (hv : v ∈ closedBall (0 : Fin (k + 1) → ℝ) 1) :
    0 ≤ (v 0 + 1) / 2 ∧ (v 0 + 1) / 2 ≤ 1 := by
  have h := (abs_head_le v).trans (mem_closedBall_zero_iff.1 hv)
  rw [abs_le] at h
  constructor <;> linarith

theorem r_mem_of_ball {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : v ∈ ball (0 : Fin (k + 1) → ℝ) 1) :
    0 < (v 0 + 1) / 2 ∧ (v 0 + 1) / 2 < 1 := by
  have h := (abs_head_le v).trans_lt (mem_ball_zero_iff.1 hv)
  rw [abs_lt] at h
  constructor <;> linarith

theorem g0_good (ha : ‖a‖ < 1) : IsGood (g0 a) where
  cont := continuousOn_const
  mapsTo_closedBall := fun _ _ => mem_closedBall_zero_iff.2 ha.le
  mapsTo_ball := fun _ _ => mem_ball_zero_iff.2 ha
  injOn := fun x _ y _ _ => Subsingleton.elim x y
  disj := by
    simp only [sphere_eq_empty_of_subsingleton one_ne_zero, image_empty, disjoint_empty]

theorem g1_eq_a_or_north {s : Fin 1 → ℝ} (hs : s ∈ sphere (0 : Fin 1 → ℝ) 1) :
    g1 a s = a ∨ g1 a s = north := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one] at hs
  rcases abs_eq zero_le_one |>.1 hs with h | h
  · right; simp [g1, h]
  · left; simp [g1, h]

theorem g1_ne_a (ha : ‖a‖ < 1) {s : Fin 1 → ℝ} (hs : s ∈ ball (0 : Fin 1 → ℝ) 1) :
    g1 a s ≠ a := by
  rw [g1, Ne, combo_eq_left_iff (ne_of_norm_lt ha norm_north)]
  exact (r_mem_of_ball hs).1.ne'

theorem g1_ne_north (ha : ‖a‖ < 1) {s : Fin 1 → ℝ} (hs : s ∈ ball (0 : Fin 1 → ℝ) 1) :
    g1 a s ≠ north := by
  rw [g1, Ne, combo_eq_right_iff (ne_of_norm_lt ha norm_north)]
  exact (r_mem_of_ball hs).2.ne

theorem g1_good (ha : ‖a‖ < 1) : IsGood (g1 a) where
  cont := by unfold g1; fun_prop
  mapsTo_closedBall s hs := by
    obtain ⟨h0, h1⟩ := r_mem_of_closedBall hs
    exact mem_closedBall_zero_iff.2 (norm_combo_le_one ha.le norm_north.le h0 h1)
  mapsTo_ball s hs := by
    obtain ⟨h0, h1⟩ := r_mem_of_ball hs
    exact mem_ball_zero_iff.2 (norm_combo_lt_one ha norm_north.le h0.le h1)
  injOn s _ s' _ h := by
    have hq := ne_of_norm_lt ha (norm_north (m := m))
    have h2 : ((s 0 + 1) / 2 - (s' 0 + 1) / 2) • (north - a) = 0 := by
      have e1 : ((s 0 + 1) / 2 - (s' 0 + 1) / 2) • (north - a) = g1 a s - g1 a s' := by
        unfold g1; module
      rw [e1, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · funext i
      rw [Subsingleton.elim i 0]
      linarith
    · exact absurd (sub_eq_zero.1 h3) hq
  disj := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    rcases g1_eq_a_or_north (a := a) hs' with h | h
    · exact g1_ne_a ha hs (by rw [← he]; exact h)
    · exact g1_ne_north ha hs (by rw [← he]; exact h)

theorem tail_mem_ball {v : Fin (m + 1) → ℝ} (hv : v ∈ ball (0 : Fin (m + 1) → ℝ) 1) :
    Fin.tail v ∈ ball (0 : Fin m → ℝ) 1 :=
  mem_ball_zero_iff.2 ((norm_tail_le v).trans_lt (mem_ball_zero_iff.1 hv))

theorem gn_ne_a (ha : ‖a‖ < 1) {v : Fin (m + 1) → ℝ} (hv : v ∈ ball (0 : Fin (m + 1) → ℝ) 1) :
    gn a v ≠ a := by
  rw [gn, Ne, combo_eq_left_iff (ne_of_norm_lt ha (norm_sig _))]
  exact (r_mem_of_ball hv).1.ne'

theorem gn_ne_g1 (ha : ‖a‖ < 1) {v : Fin (m + 1) → ℝ} (hv : v ∈ ball (0 : Fin (m + 1) → ℝ) 1)
    {s : Fin 1 → ℝ} (hs : s ∈ closedBall (0 : Fin 1 → ℝ) 1) : gn a v ≠ g1 a s := by
  obtain ⟨ht0, -⟩ := r_mem_of_closedBall hs
  rcases eq_or_lt_of_le ht0 with ht | ht
  · have : g1 a s = a := by rw [g1, ← ht]; simp
    rw [this]; exact gn_ne_a ha hv
  · intro h
    have := (ray_unique ha (norm_sig _) norm_north (r_mem_of_ball hv).1 ht h).2
    exact sig_ne_north (tail_mem_ball hv) this

theorem gn_sphere {v : Fin (m + 1) → ℝ} (hv : v ∈ sphere (0 : Fin (m + 1) → ℝ) 1) :
    ‖gn a v‖ = 1 ∨ gn a v = a ∨
      (‖Fin.tail v‖ = 1 ∧ ∃ s ∈ closedBall (0 : Fin 1 → ℝ) 1, gn a v = g1 a s) := by
  rw [mem_sphere_zero_iff_norm, norm_eq_max] at hv
  rcases le_total |v 0| ‖Fin.tail v‖ with h | h
  · rw [max_eq_right h] at hv
    right; right
    refine ⟨hv, fun _ => v 0, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_fin_one]; linarith
    · rw [gn, g1, sig_of_norm_eq_one hv]
  · rw [max_eq_left h] at hv
    rcases abs_eq zero_le_one |>.1 hv with h1 | h1
    · left; simp [gn, h1, norm_sig]
    · right; left; simp [gn, h1]

theorem gn_good (ha : ‖a‖ < 1) : IsGood (gn a) where
  cont := continuous_gn.continuousOn
  mapsTo_closedBall v hv := by
    obtain ⟨h0, h1⟩ := r_mem_of_closedBall hv
    exact mem_closedBall_zero_iff.2 (norm_combo_le_one ha.le (norm_sig _).le h0 h1)
  mapsTo_ball v hv := by
    obtain ⟨h0, h1⟩ := r_mem_of_ball hv
    exact mem_ball_zero_iff.2 (norm_combo_lt_one ha (norm_sig _).le h0.le h1)
  injOn v hv v' hv' h := by
    obtain ⟨hr, hs⟩ := ray_unique ha (norm_sig _) (norm_sig _) (r_mem_of_ball hv).1
      (r_mem_of_ball hv').1 h
    have ht := sig_injOn (tail_mem_ball hv) (tail_mem_ball hv') hs
    have h0 : v 0 = v' 0 := by linarith
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v', h0, ht]
  disj := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', he⟩
    rcases gn_sphere (a := a) hv' with h | h | ⟨-, s, hs, h⟩
    · obtain ⟨h0, h1⟩ := r_mem_of_ball hv
      have : ‖gn a v‖ < 1 := norm_combo_lt_one ha (norm_sig _).le h0.le h1
      rw [he] at h
      linarith
    · exact gn_ne_a ha hv (by rw [← he]; exact h)
    · exact gn_ne_g1 ha hv hs (by rw [← he]; exact h)

theorem gn_surj (ha : ‖a‖ < 1) {w : Fin (m + 1) → ℝ} (hw : w ∈ ball (0 : Fin (m + 1) → ℝ) 1)
    (hwa : w ≠ a) (hws : ∀ s ∈ ball (0 : Fin 1 → ℝ) 1, g1 a s ≠ w) :
    ∃ v ∈ ball (0 : Fin (m + 1) → ℝ) 1, gn a v = w := by
  rw [mem_ball_zero_iff] at hw
  obtain ⟨b, t, hb, ht0, -, hwt, ht1⟩ := ray_exists ha hw.le hwa
  have ht1 := ht1 hw
  have habs : |2 * t - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hbq : b ≠ north := by
    rintro rfl
    refine hws (fun _ => 2 * t - 1) ?_ ?_
    · rw [mem_ball_zero_iff, norm_fin_one]; exact habs
    · rw [hwt, g1]; congr 2 <;> ring
  obtain ⟨u, hu, hsu⟩ := sig_surj hb hbq
  refine ⟨Fin.cons (2 * t - 1) u, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_cons]
    exact max_lt habs (mem_ball_zero_iff.1 hu)
  · rw [gn, Fin.cons_zero, Fin.tail_cons, hsu, hwt]
    congr 2 <;> ring

end Pieces

/-! ### Replacing one cell by finitely many cells -/

section Refine

theorem sigma_ne_of_inl {α β : ℕ → Type*} {p : ∀ m, α m → Prop} {m m' : ℕ} {i : {x // p m x}}
    {i' : {x // p m' x}} (h : (⟨m, Sum.inl i⟩ : Σ k, {x // p k x} ⊕ β k) ≠ ⟨m', Sum.inl i'⟩) :
    (⟨m, i.1⟩ : Σ k, α k) ≠ ⟨m', i'.1⟩ := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  rintro ⟨⟩
  exact h rfl

theorem sigma_ne_of_inr {α β : ℕ → Type*} {m m' : ℕ} {k : β m} {k' : β m'}
    (h : (⟨m, Sum.inr k⟩ : Σ j, α j ⊕ β j) ≠ ⟨m', Sum.inr k'⟩) :
    (⟨m, k⟩ : Σ j, β j) ≠ ⟨m', k'⟩ := by
  rintro ⟨⟩
  exact h rfl

theorem finite_sigma_finset {ι : ℕ → Type*} (I : Π m, Finset (ι m)) (n : ℕ) :
    {c : Σ m, ι m | c.1 < n ∧ c.2 ∈ I c.1}.Finite := by
  refine ((finite_Iio n).biUnion fun m _ => ((I m).finite_toSet.image (Sigma.mk m))).subset ?_
  rintro ⟨m, j⟩ ⟨hm, hj⟩
  exact mem_iUnion₂.2 ⟨m, hm, j, hj, rfl⟩

variable {X : Type u} [TopologicalSpace X] {C : Set X}

/-- Finitely many cells of dimension at most `n` replacing the `n`-cell `e` of `S`: their open
cells partition the open cell of `e`, their closed cells lie in the closed cell of `e`, and the
frontier of each lies in finitely many old or new closed cells of lower dimension. -/
structure Pieces (S : CWComplex C) (n : ℕ) (e : S.cell n) where
  /-- The new cells of each dimension. -/
  κ : ℕ → Type u
  finite : Finite (Σ m, κ m)
  /-- Their characteristic maps. -/
  ψ : ∀ m, κ m → PartialEquiv (Fin m → ℝ) X
  source_eq : ∀ m k, (ψ m k).source = ball 0 1
  continuousOn : ∀ m k, ContinuousOn (ψ m k) (closedBall 0 1)
  continuousOn_symm : ∀ m k, ContinuousOn (ψ m k).symm (ψ m k).target
  pairwiseDisjoint : (univ : Set (Σ m, κ m)).PairwiseDisjoint (fun c => ψ c.1 c.2 '' ball 0 1)
  le : ∀ m (_ : κ m), m ≤ n
  iUnion_ball : ⋃ c : Σ m, κ m, ψ c.1 c.2 '' ball 0 1 = S.map n e '' ball 0 1
  closedBall_subset : ∀ m k, ψ m k '' closedBall 0 1 ⊆ S.map n e '' closedBall 0 1
  frontier : ∀ m k, ∃ I : Set (Σ m', S.cell m'), I.Finite ∧ (∀ c ∈ I, c.1 < m) ∧
    ∃ J : Set (Σ m', κ m'), J.Finite ∧ (∀ c ∈ J, c.1 < m) ∧
      ψ m k '' sphere 0 1 ⊆ (⋃ c ∈ I, S.map c.1 c.2 '' closedBall 0 1) ∪
        ⋃ c ∈ J, ψ c.1 c.2 '' closedBall 0 1

section Wrappers

variable (S : CWComplex C)

theorem cw_closedCell_subset (m : ℕ) (i : S.cell m) : S.map m i '' closedBall 0 1 ⊆ C := by
  let _ := S
  exact RelCWComplex.closedCell_subset_complex (C := C) (D := ∅) m i

theorem cw_disjoint_of_ne {c d : Σ m, S.cell m} (h : c ≠ d) :
    Disjoint (S.map c.1 c.2 '' ball 0 1) (S.map d.1 d.2 '' ball 0 1) :=
  S.pairwiseDisjoint' (mem_univ c) (mem_univ d) h

theorem cw_map_zero_mem (m : ℕ) (i : S.cell m) : S.map m i 0 ∈ S.map m i '' ball 0 1 :=
  mem_image_of_mem _ (mem_ball_self one_pos)

/-- Two cells with the same open cell coincide. -/
theorem cw_eq_of_open_eq {c d : Σ m, S.cell m}
    (h : S.map c.1 c.2 '' ball 0 1 = S.map d.1 d.2 '' ball 0 1) : c = d := by
  by_contra hne
  have := cw_disjoint_of_ne S hne
  rw [h] at this
  exact disjoint_left.1 this (h ▸ cw_map_zero_mem S c.1 c.2) (h ▸ cw_map_zero_mem S c.1 c.2)

variable [T2Space X]

theorem cw_closure_open (n : ℕ) (e : S.cell n) :
    closure (S.map n e '' ball 0 1) = S.map n e '' closedBall 0 1 := by
  let _ := S
  exact RelCWComplex.closure_openCell_eq_closedCell (C := C) (D := ∅) (n := n) (j := e)

theorem cw_open_disjoint_frontier (n : ℕ) (e : S.cell n) :
    Disjoint (S.map n e '' ball 0 1) (S.map n e '' sphere 0 1) := by
  let _ := S
  exact (RelCWComplex.disjoint_skeletonLT_openCell (C := C) (D := ∅) (j := e) le_rfl).symm.mono_right
    (RelCWComplex.cellFrontier_subset_skeletonLT (C := C) (D := ∅) n e)

end Wrappers

variable {S : CWComplex C} {n : ℕ} {e : S.cell n}

/-- Cells of the refined structure: the old cells other than `e`, and the new pieces. -/
abbrev RCell (P : Pieces S n e) (m : ℕ) : Type u :=
  {i : S.cell m // (⟨m, i⟩ : Σ k, S.cell k) ≠ ⟨n, e⟩} ⊕ P.κ m

/-- Characteristic maps of the refined structure. -/
def rmap (P : Pieces S n e) (m : ℕ) : RCell P m → PartialEquiv (Fin m → ℝ) X
  | .inl i => S.map m i.1
  | .inr k => P.ψ m k

/-- The old cells other than `e`, as cells of the refined structure. -/
def oldc (P : Pieces S n e) (j : {j : Σ k, S.cell k // j ≠ ⟨n, e⟩}) : Σ k, RCell P k :=
  ⟨j.1.1, Sum.inl ⟨j.1.2, j.2⟩⟩

/-- The new pieces, as cells of the refined structure. -/
def newc (P : Pieces S n e) (c : Σ k, P.κ k) : Σ k, RCell P k := ⟨c.1, Sum.inr c.2⟩

theorem Pieces.open_subset (P : Pieces S n e) (m : ℕ) (k : P.κ m) :
    P.ψ m k '' ball 0 1 ⊆ S.map n e '' ball 0 1 :=
  P.iUnion_ball ▸ subset_iUnion (fun c : Σ m, P.κ m => P.ψ c.1 c.2 '' ball 0 1) ⟨m, k⟩

theorem image_closedBall_congr {c d : Σ k, S.cell k} (h : c = d) :
    S.map c.1 c.2 '' closedBall 0 1 = S.map d.1 d.2 '' closedBall 0 1 := by rw [h]

variable [T2Space X]

theorem Pieces.isClosed_iUnion (P : Pieces S n e) :
    IsClosed (⋃ c : Σ m, P.κ m, P.ψ c.1 c.2 '' closedBall 0 1) := by
  have := P.finite
  exact isClosed_iUnion_of_finite fun c =>
    ((isCompact_closedBall 0 1).image_of_continuousOn (P.continuousOn _ _)).isClosed

theorem Pieces.closed_subset (P : Pieces S n e) :
    S.map n e '' closedBall 0 1 ⊆ ⋃ c : Σ m, P.κ m, P.ψ c.1 c.2 '' closedBall 0 1 := by
  rw [← cw_closure_open S n e]
  refine closure_minimal ?_ P.isClosed_iUnion
  rw [← P.iUnion_ball]
  exact iUnion_mono fun c => image_mono ball_subset_closedBall

theorem Pieces.closed_eq (P : Pieces S n e) :
    S.map n e '' closedBall 0 1 = ⋃ c : Σ m, P.κ m, P.ψ c.1 c.2 '' closedBall 0 1 :=
  P.closed_subset.antisymm (iUnion_subset fun c => P.closedBall_subset c.1 c.2)

omit [T2Space X] in
theorem finite_oldc (P : Pieces S n e) {I : Set (Σ k, S.cell k)} (hI : I.Finite) :
    (oldc P '' {j | j.1 ∈ I}).Finite :=
  (hI.preimage Subtype.val_injective.injOn).image _

omit [T2Space X] in
theorem subset_oldc (P : Pieces S n e) {I : Set (Σ k, S.cell k)} {j : Σ k, S.cell k} (hj : j ∈ I)
    (hne : j ≠ ⟨n, e⟩) :
    S.map j.1 j.2 '' closedBall 0 1 ⊆ ⋃ c ∈ oldc P '' {j | j.1 ∈ I}, rmap P c.1 c.2 '' closedBall 0 1 :=
  subset_biUnion_of_mem (u := fun c : Σ k, RCell P k => rmap P c.1 c.2 '' closedBall 0 1)
    (mem_image_of_mem (oldc P) (show (⟨j, hne⟩ : {j : Σ k, S.cell k // j ≠ ⟨n, e⟩}) ∈ {j | j.1 ∈ I} from hj))

theorem refine_mapsTo (P : Pieces S n e) (m : ℕ) (c : RCell P m) : ∃ I : Π m', Finset (RCell P m'),
    MapsTo (rmap P m c) (sphere 0 1) (⋃ (m' < m) (j ∈ I m'), rmap P m' j '' closedBall 0 1) := by
  have := P.finite
  simp_rw [mapsTo_iff_image_subset]
  cases c with
  | inl i =>
    obtain ⟨I, hI⟩ := S.mapsTo' m i.1
    rw [mapsTo_iff_image_subset] at hI
    set I' : Set (Σ k, S.cell k) := {c | c.1 < m ∧ c.2 ∈ I c.1}
    refine CWCylinder.exists_finset_of_finite (fun k j => rmap P k j '' closedBall 0 1) m
      (oldc P '' {j | j.1 ∈ I'} ∪ {c | c ∈ range (newc P) ∧ n < m})
      ((finite_oldc P (finite_sigma_finset I m)).union ((finite_range (newc P)).subset
        fun c hc => hc.1)) ?_ ?_
    · rintro c (⟨j, hj, rfl⟩ | ⟨⟨d, rfl⟩, hnm⟩)
      · exact hj.1
      · exact (P.le d.1 d.2).trans_lt hnm
    · intro x hx
      obtain ⟨m', hm', j, hj, hxj⟩ := by simpa only [mem_iUnion, exists_prop] using hI hx
      by_cases hje : (⟨m', j⟩ : Σ k, S.cell k) = ⟨n, e⟩
      · have hnm : n < m := by
          have := congrArg Sigma.fst hje
          simp only at this
          omega
        rw [image_closedBall_congr hje] at hxj
        obtain ⟨d, hd⟩ := mem_iUnion.1 (P.closed_subset hxj)
        exact mem_biUnion (x := newc P d) (Or.inr ⟨⟨d, rfl⟩, hnm⟩) hd
      · exact biUnion_mono subset_union_left (fun _ _ => subset_rfl)
          (subset_oldc P (I := I') (j := ⟨m', j⟩) ⟨hm', hj⟩ hje hxj)
  | inr k =>
    obtain ⟨I, hIf, hIlt, J, hJf, hJlt, hsub⟩ := P.frontier m k
    refine CWCylinder.exists_finset_of_finite (fun k j => rmap P k j '' closedBall 0 1) m
      (oldc P '' {j | j.1 ∈ I} ∪ newc P '' J) ((finite_oldc P hIf).union (hJf.image _)) ?_ ?_
    · rintro c (⟨j, hj, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact hIlt _ hj
      · exact hJlt _ hd
    · intro x hx
      rcases hsub hx with hx | hx
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
        have hne : j ≠ ⟨n, e⟩ := by
          rintro rfl
          exact absurd (hIlt _ hj) (not_lt.2 (P.le m k))
        exact biUnion_mono subset_union_left (fun _ _ => subset_rfl)
          (subset_oldc P hj hne hxj)
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
        exact mem_biUnion (x := newc P d) (Or.inr ⟨d, hd, rfl⟩) hxd

/-- **The refined CW structure**: `e` replaced by the pieces. -/
@[instance_reducible]
def refine (P : Pieces S n e) : CWComplex C where
  cell := RCell P
  map := rmap P
  source_eq m c := by
    cases c with
    | inl i => exact S.source_eq m i.1
    | inr k => exact P.source_eq m k
  continuousOn m c := by
    cases c with
    | inl i => exact S.continuousOn m i.1
    | inr k => exact P.continuousOn m k
  continuousOn_symm m c := by
    cases c with
    | inl i => exact S.continuousOn_symm m i.1
    | inr k => exact P.continuousOn_symm m k
  pairwiseDisjoint' := by
    rintro ⟨m, c⟩ - ⟨m', c'⟩ - hne
    cases c with
    | inl i =>
      cases c' with
      | inl i' =>
        exact cw_disjoint_of_ne S (sigma_ne_of_inl (β := P.κ)
          (p := fun k i => (⟨k, i⟩ : Σ k, S.cell k) ≠ ⟨n, e⟩) hne)
      | inr k' =>
        exact (cw_disjoint_of_ne S (c := ⟨m, i.1⟩) i.2).mono_right (P.open_subset m' k')
    | inr k =>
      cases c' with
      | inl i' =>
        exact ((cw_disjoint_of_ne S (c := ⟨m', i'.1⟩) i'.2).mono_right (P.open_subset m k)).symm
      | inr k' =>
        exact P.pairwiseDisjoint (mem_univ _) (mem_univ _)
          (sigma_ne_of_inr (α := fun k => {i : S.cell k // (⟨k, i⟩ : Σ k, S.cell k) ≠ ⟨n, e⟩})
            hne)
  mapsTo' := refine_mapsTo P
  closed' A hAC h := by
    have := P.finite
    refine S.closed' A hAC fun m j => ?_
    by_cases hj : (⟨m, j⟩ : Σ k, S.cell k) = ⟨n, e⟩
    · rw [image_closedBall_congr (c := ⟨m, j⟩) hj, P.closed_eq, inter_iUnion]
      exact isClosed_iUnion_of_finite fun c => h c.1 (Sum.inr c.2)
    · exact h m (Sum.inl ⟨j, hj⟩)
  union' := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun m j => ?_
      cases j with
      | inl i => exact cw_closedCell_subset S m i.1
      | inr k => exact (P.closedBall_subset m k).trans (cw_closedCell_subset S n e)
    · intro x hx
      rw [← S.union'] at hx
      obtain ⟨m, j, hxj⟩ := mem_iUnion₂.1 hx
      by_cases hj : (⟨m, j⟩ : Σ k, S.cell k) = ⟨n, e⟩
      · rw [image_closedBall_congr (c := ⟨m, j⟩) hj] at hxj
        obtain ⟨d, hd⟩ := mem_iUnion.1 (P.closed_subset hxj)
        exact mem_iUnion₂.2 ⟨d.1, Sum.inr d.2, hd⟩
      · exact mem_iUnion₂.2 ⟨m, Sum.inl ⟨j, hj⟩, hxj⟩

theorem refine_cell (P : Pieces S n e) (m : ℕ) : (refine P).cell m = RCell P m := rfl

theorem refine_map_inl (P : Pieces S n e) (m : ℕ) (i : {i : S.cell m // (⟨m, i⟩ : Σ k, S.cell k) ≠ ⟨n, e⟩}) :
    (refine P).map m (Sum.inl i : RCell P m) = S.map m i.1 := rfl

theorem refine_map_inr (P : Pieces S n e) (m : ℕ) (k : P.κ m) :
    (refine P).map m (Sum.inr k : RCell P m) = P.ψ m k := rfl

end Refine

/-! ### The vertex, spoke and slit cell as pieces of a cell -/

section Spoke

/-- Indices of the pieces replacing an `n`-cell: a vertex, a spoke (`1`-cell) and an `n`-cell. -/
inductive Piece (n : ℕ) : ℕ → Type u
  | vertex : Piece n 0
  | spoke : Piece n 1
  | big : Piece n n

/-- The three pieces, enumerated. -/
def Piece.toFin {n : ℕ} : (Σ k, Piece.{u} n k) → Fin 3
  | ⟨_, .vertex⟩ => 0
  | ⟨_, .spoke⟩ => 1
  | ⟨_, .big⟩ => 2

instance (n : ℕ) : Finite (Σ k, Piece.{u} n k) := by
  refine Finite.of_injective Piece.toFin ?_
  rintro ⟨_, (_ | _ | _)⟩ ⟨_, (_ | _ | _)⟩ h <;> first | rfl | (simp only [Piece.toFin] at h; exact absurd h (by decide))

variable {m : ℕ}

/-- The ball maps of the pieces. -/
def pg (a : Fin (m + 1) → ℝ) : ∀ k, Piece.{u} (m + 1) k → (Fin k → ℝ) → Fin (m + 1) → ℝ
  | _, .vertex => g0 a
  | _, .spoke => g1 a
  | _, .big => gn a

theorem pg_good {a : Fin (m + 1) → ℝ} (ha : ‖a‖ < 1) : ∀ k (j : Piece.{u} (m + 1) k),
    IsGood (pg a k j)
  | _, .vertex => g0_good ha
  | _, .spoke => g1_good ha
  | _, .big => gn_good ha

theorem disjoint_g0_g1 {a : Fin (m + 1) → ℝ} (ha : ‖a‖ < 1) :
    Disjoint (g0 a '' ball 0 1) (g1 a '' ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨s, hs, h⟩
  exact g1_ne_a ha hs h

theorem disjoint_g0_gn {a : Fin (m + 1) → ℝ} (ha : ‖a‖ < 1) :
    Disjoint (g0 a '' ball 0 1) (gn a '' ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨v, hv, h⟩
  exact gn_ne_a ha hv h

theorem disjoint_g1_gn {a : Fin (m + 1) → ℝ} (ha : ‖a‖ < 1) :
    Disjoint (g1 a '' ball 0 1) (gn a '' ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨v, hv, h⟩
  exact gn_ne_g1 ha hv (ball_subset_closedBall hs) h

theorem disjoint_pg {a : Fin (m + 1) → ℝ} (ha : ‖a‖ < 1) {k k' : ℕ} {j : Piece.{u} (m + 1) k}
    {j' : Piece.{u} (m + 1) k'} (hne : (⟨k, j⟩ : Σ k, Piece.{u} (m + 1) k) ≠ ⟨k', j'⟩) :
    Disjoint (pg a k j '' ball 0 1) (pg a k' j' '' ball 0 1) := by
  cases j <;> cases j' <;> first
    | exact absurd rfl hne
    | exact disjoint_g0_g1 ha
    | exact disjoint_g0_gn ha
    | exact disjoint_g1_gn ha
    | exact (disjoint_g0_g1 ha).symm
    | exact (disjoint_g0_gn ha).symm
    | exact (disjoint_g1_gn ha).symm

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X}

/-- **The pieces of the spoke refinement** of the `(m+1)`-cell `e` at the interior point `a`,
given that the image of the north pole is a vertex. -/
def spokePieces (S : CWComplex C) (e : S.cell (m + 1)) (a : Fin (m + 1) → ℝ) (ha : ‖a‖ < 1)
    (i₀ : S.cell 0) (hi₀ : S.map 0 i₀ ![] = S.map (m + 1) e north) : Pieces S (m + 1) e where
  κ := Piece.{u} (m + 1)
  finite := inferInstance
  ψ k j := cellPE (S.map (m + 1) e ∘ pg a k j) (injOn_comp _ (S.source_eq _ _) (pg_good ha k j))
  source_eq _ _ := rfl
  continuousOn k j := continuousOn_comp _ (S.continuousOn _ _) (pg_good ha k j)
  continuousOn_symm k j := continuousOn_cellPE_symm _
    (continuousOn_comp _ (S.continuousOn _ _) (pg_good ha k j))
    (disj_comp _ (S.source_eq _ _) (cw_open_disjoint_frontier S _ e) (pg_good ha k j))
  pairwiseDisjoint := by
    rintro ⟨k, j⟩ - ⟨k', j'⟩ - hne
    show Disjoint ((S.map (m + 1) e ∘ pg a k j) '' ball 0 1)
      ((S.map (m + 1) e ∘ pg a k' j') '' ball 0 1)
    rw [image_comp, image_comp]
    exact disjoint_image_of_ball _ (S.source_eq _ _)
      (image_subset_iff.2 (pg_good ha k j).mapsTo_ball)
      (image_subset_iff.2 (pg_good ha k' j').mapsTo_ball) (disjoint_pg ha hne)
  le k j := by cases j <;> omega
  iUnion_ball := by
    apply Subset.antisymm
    · refine iUnion_subset fun c => ?_
      show (S.map (m + 1) e ∘ pg a c.1 c.2) '' ball 0 1 ⊆ _
      rw [image_comp]
      exact image_mono (image_subset_iff.2 (pg_good ha c.1 c.2).mapsTo_ball)
    · rintro _ ⟨w, hw, rfl⟩
      by_cases hwa : w = a
      · refine mem_iUnion.2 ⟨⟨0, Piece.vertex⟩, 0, mem_ball_zero_dim 0, ?_⟩
        show S.map (m + 1) e (g0 a 0) = _
        rw [hwa]; rfl
      by_cases hws : ∃ s ∈ ball (0 : Fin 1 → ℝ) 1, g1 a s = w
      · obtain ⟨s, hs, hsw⟩ := hws
        refine mem_iUnion.2 ⟨⟨1, Piece.spoke⟩, s, hs, ?_⟩
        show S.map (m + 1) e (g1 a s) = _
        rw [hsw]
      · push Not at hws
        obtain ⟨v, hv, hvw⟩ := gn_surj ha hw hwa hws
        refine mem_iUnion.2 ⟨⟨m + 1, Piece.big⟩, v, hv, ?_⟩
        show S.map (m + 1) e (gn a v) = _
        rw [hvw]
  closedBall_subset k j := by
    show (S.map (m + 1) e ∘ pg a k j) '' closedBall 0 1 ⊆ _
    rw [image_comp]
    exact image_mono (image_subset_iff.2 (pg_good ha k j).mapsTo_closedBall)
  frontier k j := by
    cases j with
    | vertex =>
      refine ⟨∅, finite_empty, by simp, ∅, finite_empty, by simp, ?_⟩
      rw [sphere_eq_empty_of_subsingleton one_ne_zero, image_empty]
      exact empty_subset _
    | spoke =>
      refine ⟨{⟨0, i₀⟩}, finite_singleton _, by simp, {⟨0, Piece.vertex⟩}, finite_singleton _,
        by simp, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      rcases g1_eq_a_or_north (a := a) hs with h | h
      · refine Or.inr (mem_iUnion₂.2 ⟨⟨0, Piece.vertex⟩, rfl, 0, mem_closedBall_self zero_le_one, ?_⟩)
        show S.map (m + 1) e (g0 a 0) = S.map (m + 1) e (g1 a s)
        rw [h]; rfl
      · refine Or.inl (mem_iUnion₂.2 ⟨⟨0, i₀⟩, rfl, ![],
          ball_subset_closedBall (mem_ball_zero_dim _), ?_⟩)
        show S.map 0 i₀ ![] = S.map (m + 1) e (g1 a s)
        rw [hi₀, h]
    | big =>
      obtain ⟨I, hI⟩ := S.mapsTo' (m + 1) e
      refine ⟨{c | c.1 < m + 1 ∧ c.2 ∈ I c.1}, finite_sigma_finset I (m + 1),
        fun c hc => hc.1, {c | c = ⟨0, Piece.vertex⟩ ∨ (c = ⟨1, Piece.spoke⟩ ∧ 1 < m + 1)},
        ((finite_singleton (⟨1, Piece.spoke⟩ : Σ k, Piece.{u} (m + 1) k)).insert
          ⟨0, Piece.vertex⟩).subset ?_, ?_, ?_⟩
      · rintro c (rfl | ⟨rfl, -⟩)
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ rfl
      · rintro c (rfl | ⟨rfl, h⟩)
        · exact Nat.succ_pos m
        · exact h
      · rintro _ ⟨v, hv, rfl⟩
        rcases gn_sphere (a := a) hv with h | h | ⟨ht, s, hs, h⟩
        · left
          obtain ⟨m', hm', j, hj, hx⟩ := by
            simpa only [mem_iUnion, exists_prop] using hI (mem_sphere_zero_iff_norm.2 h)
          exact mem_iUnion₂.2 ⟨⟨m', j⟩, ⟨hm', hj⟩, hx⟩
        · refine Or.inr (mem_iUnion₂.2 ⟨⟨0, Piece.vertex⟩, Or.inl rfl, 0,
            mem_closedBall_self zero_le_one, ?_⟩)
          show S.map (m + 1) e (g0 a 0) = S.map (m + 1) e (gn a v)
          rw [h]; rfl
        · have hm : 1 < m + 1 := by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · rw [Subsingleton.elim (Fin.tail v) 0, norm_zero] at ht
              exact absurd ht zero_ne_one
            · omega
          refine Or.inr (mem_iUnion₂.2 ⟨⟨1, Piece.spoke⟩, Or.inr ⟨rfl, hm⟩, s, hs, ?_⟩)
          show S.map (m + 1) e (g1 a s) = S.map (m + 1) e (gn a v)
          rw [h]

theorem spoke_vertex (S : CWComplex C) (e : S.cell (m + 1)) (a : Fin (m + 1) → ℝ) (ha : ‖a‖ < 1)
    (i₀ : S.cell 0) (hi₀ : S.map 0 i₀ ![] = S.map (m + 1) e north) :
    (refine (spokePieces S e a ha i₀ hi₀)).map 0 (Sum.inr Piece.vertex) ![] = S.map (m + 1) e a :=
  rfl

end Spoke

/-! ### Refinement data and the induction -/

section Induction

variable {X : Type u} [TopologicalSpace X] {C : Set X}

/-- `S'` refines `S` away from the finite set `F` of old cells: every old cell outside `F` is a
cell of `S'` with the same characteristic map, and the open cell of every old cell in `F` is the
union of finitely many open cells of `S'` of no larger dimension. -/
def Refines (S S' : CWComplex C) (F : Set (Σ n, S.cell n)) : Prop :=
  F.Finite ∧ (∀ c ∉ F, ∃ c' : S'.cell c.1, S'.map c.1 c' = S.map c.1 c.2) ∧
    ∀ c ∈ F, ∃ G : Set (Σ m, S'.cell m), G.Finite ∧ (∀ d ∈ G, d.1 ≤ c.1) ∧
      S.map c.1 c.2 '' ball 0 1 = ⋃ d ∈ G, S'.map d.1 d.2 '' ball 0 1

theorem refines_refl (S : CWComplex C) : Refines S S ∅ :=
  ⟨finite_empty, fun c _ => ⟨c.2, rfl⟩, fun _ hc => absurd hc (notMem_empty _)⟩

theorem refines_refine [T2Space X] {S : CWComplex C} {n : ℕ} {e : S.cell n}
    (P : Pieces S n e) : Refines S (refine P) {⟨n, e⟩} := by
  have := P.finite
  refine ⟨finite_singleton _, fun c hc => ⟨Sum.inl ⟨c.2, hc⟩, rfl⟩, ?_⟩
  rintro _ rfl
  refine ⟨range (newc P), finite_range _, ?_, ?_⟩
  · rintro _ ⟨d, rfl⟩; exact P.le d.1 d.2
  · rw [biUnion_range, ← P.iUnion_ball]
    rfl

theorem refines_trans_single {S S₁ S₂ : CWComplex C} {F₁ : Set (Σ n, S.cell n)} {N : ℕ}
    (h₁ : Refines S S₁ F₁) (hF₁ : ∀ c ∈ F₁, c.1 < N) {e : S.cell N} {e₁ : S₁.cell N}
    (he : S₁.map N e₁ = S.map N e) (h₂ : Refines S₁ S₂ {⟨N, e₁⟩}) :
    Refines S S₂ (insert ⟨N, e⟩ F₁) := by
  obtain ⟨hF, hsurv, hdec⟩ := h₁
  obtain ⟨-, hsurv₂, hdec₂⟩ := h₂
  refine ⟨hF.insert _, ?_, ?_⟩
  · intro c hc
    rw [mem_insert_iff, not_or] at hc
    obtain ⟨c₁, hc₁⟩ := hsurv c hc.2
    have hne : (⟨c.1, c₁⟩ : Σ k, S₁.cell k) ∉ ({⟨N, e₁⟩} : Set (Σ k, S₁.cell k)) := by
      intro h
      rw [mem_singleton_iff] at h
      apply hc.1
      apply cw_eq_of_open_eq S
      have := congrArg (fun d : Σ k, S₁.cell k => S₁.map d.1 d.2 '' ball 0 1) h
      simp only at this
      rw [hc₁, he] at this
      exact this
    obtain ⟨c₂, hc₂⟩ := hsurv₂ _ hne
    exact ⟨c₂, hc₂.trans hc₁⟩
  · intro c hc
    rcases mem_insert_iff.1 hc with rfl | hc
    · obtain ⟨G, hG, hGd, hGe⟩ := hdec₂ ⟨N, e₁⟩ rfl
      refine ⟨G, hG, hGd, ?_⟩
      rw [← hGe]
      show S.map N e '' ball 0 1 = S₁.map N e₁ '' ball 0 1
      rw [he]
    · obtain ⟨G₁, hG₁, hG₁d, hG₁e⟩ := hdec c hc
      have hsv : ∀ d ∈ G₁, ∃ d₂ : S₂.cell d.1, S₂.map d.1 d₂ = S₁.map d.1 d.2 := by
        intro d hd
        refine hsurv₂ d fun h => ?_
        rw [mem_singleton_iff] at h
        have h1 := congrArg Sigma.fst h
        have h2 := hG₁d d hd
        have h3 := hF₁ c hc
        simp only at h1
        omega
      refine ⟨{d₂ | ∃ d ∈ G₁, S₂.map d₂.1 d₂.2 '' ball 0 1 = S₁.map d.1 d.2 '' ball 0 1 ∧
        d₂.1 = d.1}, ?_, ?_, ?_⟩
      · refine (hG₁.biUnion fun d _ =>
          (show {d₂ : Σ k, S₂.cell k | S₂.map d₂.1 d₂.2 '' ball 0 1 =
            S₁.map d.1 d.2 '' ball 0 1}.Subsingleton from
              fun x hx y hy => cw_eq_of_open_eq S₂ (hx.trans hy.symm)).finite).subset ?_
        rintro d₂ ⟨d, hd, h, -⟩
        exact mem_iUnion₂.2 ⟨d, hd, h⟩
      · rintro d₂ ⟨d, hd, -, h⟩
        rw [h]; exact hG₁d d hd
      · rw [hG₁e]
        ext x
        simp only [mem_iUnion, exists_prop]
        constructor
        · rintro ⟨d, hd, hx⟩
          obtain ⟨d₂, hd₂⟩ := hsv d hd
          exact ⟨⟨d.1, d₂⟩, ⟨d, hd, by rw [hd₂], rfl⟩, by
            show x ∈ S₂.map d.1 d₂ '' ball 0 1
            rw [hd₂]; exact hx⟩
        · rintro ⟨d₂, ⟨d, hd, h, -⟩, hx⟩
          exact ⟨d, hd, h ▸ hx⟩

variable [T2Space X]

/-- **Induction on the dimension of the open cell containing `p`.** -/
theorem exists_vertex_refinement (N : ℕ) : ∀ (S : CWComplex C) (e : S.cell N) {p : X},
    p ∈ S.map N e '' ball 0 1 → ∃ S' : CWComplex C, (∃ j : S'.cell 0, S'.map 0 j ![] = p) ∧
      ∃ F : Set (Σ n, S.cell n), (∀ c ∈ F, c.1 ≤ N) ∧ Refines S S' F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S e p hp
  cases N with
  | zero =>
    obtain ⟨x, -, rfl⟩ := hp
    exact ⟨S, ⟨e, by rw [Subsingleton.elim x ![]]⟩, ∅, by simp, refines_refl S⟩
  | succ m =>
    have hy : S.map (m + 1) e north ∈ S.map (m + 1) e '' sphere 0 1 :=
      mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 norm_north)
    obtain ⟨k, hk, j, hyj⟩ : ∃ k, k < m + 1 ∧ ∃ j : S.cell k,
        S.map (m + 1) e north ∈ S.map k j '' ball 0 1 := by
      let _ := S
      have := RelCWComplex.cellFrontier_subset_skeletonLT (C := C) (D := ∅) (m + 1) e hy
      obtain ⟨k, hk, j, hj⟩ := (CWComplex.mem_skeletonLT_iff (C := C)).1 this
      exact ⟨k, by exact_mod_cast hk, j, hj⟩
    obtain ⟨S₁, ⟨j₁, hj₁⟩, F₁, hF₁, h₁⟩ := ih k hk S j hyj
    obtain ⟨e₁, he₁⟩ := h₁.2.1 ⟨m + 1, e⟩ fun h => by have := hF₁ _ h; simp at this; omega
    have he₁' : S₁.map (m + 1) e₁ = S.map (m + 1) e := he₁
    have hpt : p ∈ (S.map (m + 1) e).target := by
      rw [← (S.map (m + 1) e).image_source_eq_target, S.source_eq]; exact hp
    have ha : ‖(S.map (m + 1) e).symm p‖ < 1 :=
      mem_ball_zero_iff.1 (S.source_eq (m + 1) e ▸ (S.map (m + 1) e).map_target hpt)
    have hi₀ : S₁.map 0 j₁ ![] = S₁.map (m + 1) e₁ north := by rw [hj₁, he₁']
    refine ⟨refine (spokePieces S₁ e₁ _ ha j₁ hi₀), ⟨Sum.inr Piece.vertex, ?_⟩,
      insert ⟨m + 1, e⟩ F₁, ?_, refines_trans_single h₁ (fun c hc => (hF₁ c hc).trans_lt hk)
        he₁' (refines_refine _)⟩
    · rw [spoke_vertex, he₁']
      exact (S.map (m + 1) e).right_inv hpt
    · rintro c hc
      rcases mem_insert_iff.1 hc with rfl | hc
      · exact le_rfl
      · exact (hF₁ c hc).trans hk.le

end Induction

end ZeroCell

open ZeroCell in
/-- For every point `p` of a CW complex
`C` (classical Mathlib `CWComplex`, arbitrarily many cells) in a Hausdorff space `X`, there is a CW
structure `S'` on the same set `C` (hence the same subspace topology) having `p` as a `0`-cell.
The refinement is finite (`Refines S S' F`): `F` is a finite set of old cells, every old cell outside
`F` is a cell of `S'` with the same characteristic map, and the open cell of each old cell in `F`
is a finite union of open cells of `S'` of no larger dimension. Moreover every cell of `F` has
dimension at most that of the old open cell containing `p`. -/
theorem cw_arbitrary_point_zero_cell_refinement {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : Set X} (S : CWComplex C) {p : X} (hp : p ∈ C) :
    ∃ S' : CWComplex C, (∃ j : S'.cell 0, S'.map 0 j ![] = p) ∧
      ∃ F : Set (Σ n, S.cell n), Refines S S' F ∧
        ∀ (N : ℕ) (e : S.cell N), p ∈ S.map N e '' ball 0 1 → ∀ c ∈ F, c.1 ≤ N := by
  have hC : p ∈ ⋃ (n : ℕ) (j : S.cell n), S.map n j '' ball 0 1 := by
    let _ := S
    have h := CWComplex.iUnion_openCell_eq_complex (C := C)
    rw [← h] at hp
    exact hp
  obtain ⟨N₀, e₀, hp₀⟩ := mem_iUnion₂.1 hC
  obtain ⟨S', hv, F, hF, hR⟩ := exists_vertex_refinement N₀ S e₀ hp₀
  refine ⟨S', hv, F, hR, fun N e hpe c hc => ?_⟩
  have : (⟨N, e⟩ : Σ n, S.cell n) = ⟨N₀, e₀⟩ := by
    by_contra hne
    exact disjoint_left.1 (cw_disjoint_of_ne S hne) hpe hp₀
  rw [show N = N₀ from congrArg Sigma.fst this]
  exact hF c hc

end StableAdams.ArithmeticFractureSquare.CWHEP
