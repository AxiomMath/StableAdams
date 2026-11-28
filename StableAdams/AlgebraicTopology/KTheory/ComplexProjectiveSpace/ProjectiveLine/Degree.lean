module

public import StableAdams.Topology.Homotopy.WindingNumber.Basic
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.InfiniteOrder
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.ToProjectionFamily
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.LineBundle.NowhereZeroSection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The clutching degree of a line on `ℂP¹`

* `Dk`, the closed unit disk (compact, metric, contractible); the charts `c₀ z = ℓ(1, z)` and `c₁ z = ℓ(z, 1)`
  of `ℂP¹ = G(1, 2)`, with `c₀ w = c₁ w̄` on the unit circle (`chart_circle`);
* `Sec.raise`, **`exists_disk_sec`**: every line on `ℂP¹` has continuous nowhere-zero sections over both charts at a
  common stage (`line_eq_one_of_contractible`, `exists_section`);
* `trL` and **`HasDeg f n`**: the transition loop `t ↦ ⟨s₀(e^{2πit}), s₁(e^{-2πit})⟩` of chosen sections winds
  `n` times; **`hasDeg_exists`** and **`hasDeg_unique`**: every line has a degree, independent of the sections (two
  sections over a disk differ by a nowhere-zero scalar, whose boundary loop winds zero times);
* **`hasDeg_hopf`**: the Hopf line has degree `-1`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf Wind

/-! ### The disk and the charts -/

/-- The closed unit disk. -/
abbrev Dk := Metric.closedBall (0 : ℂ) 1

instance : CompactSpace Dk := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

instance : ContractibleSpace Dk := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

theorem vec_ne_zero_left (z : ℂ) : (![1, z] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0

theorem vec_ne_zero_right (z : ℂ) : (![z, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 1

theorem continuous_phi {X : Type} [TopologicalSpace X] {g : X → Fin 2 → ℂ} (hg : Continuous g)
    (h : ∀ x, g x ≠ 0) : Continuous fun x => (⟨phiM (g x), phi_mem (h x)⟩ : Grass 1 2) := by
  refine Continuous.subtype_mk ?_ _
  have hr : Continuous fun x => rho (g x) := by
    show Continuous fun x => ∑ i, star (g x i) * g x i
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hg).star.mul ((continuous_apply i).comp hg)
  exact (hr.inv₀ fun x => rho_ne (h x)).smul (continuous_matrix fun i j =>
    ((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg).star)

/-- The chart `z ↦ ℓ(1, z)`. -/
def c0 : C(Dk, Grass 1 2) :=
  ⟨fun z => ⟨phiM ![1, z.1], phi_mem (vec_ne_zero_left _)⟩,
    continuous_phi (g := fun z : Dk => ![1, z.1]) (by fun_prop) fun _ => vec_ne_zero_left _⟩

/-- The chart `z ↦ ℓ(z, 1)`. -/
def c1 : C(Dk, Grass 1 2) :=
  ⟨fun z => ⟨phiM ![z.1, 1], phi_mem (vec_ne_zero_right _)⟩,
    continuous_phi (g := fun z : Dk => ![z.1, 1]) (by fun_prop) fun _ => vec_ne_zero_right _⟩

/-- The circle in the disk, with both orientations. -/
def wP (t : I) : Dk := ⟨Complex.exp (tpi * (t : ℝ)), by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
  simp [tpi]⟩

def wN (t : I) : Dk := ⟨Complex.exp (-(tpi * (t : ℝ))), by
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
  simp [tpi]⟩

theorem continuous_wP : Continuous wP := Continuous.subtype_mk (by fun_prop) _
theorem continuous_wN : Continuous wN := Continuous.subtype_mk (by fun_prop) _

theorem chart_circle (t : I) : c0 (wP t) = c1 (wN t) := by
  apply Subtype.ext
  change phiM ![1, Complex.exp (tpi * (t : ℝ))] = phiM ![Complex.exp (-(tpi * (t : ℝ))), 1]
  have hc : Complex.exp (-(tpi * (t : ℝ))) ≠ 0 := Complex.exp_ne_zero _
  rw [← phiM_smul hc]
  congr 1
  ext i; fin_cases i
  · simp
  · simp [← Complex.exp_add]

/-! ### Sections at a common stage -/

variable {X : Type} [TopologicalSpace X]

/-- A continuous nowhere-zero fixed vector field of `g` at the stage `M`. -/
structure Sec (g : C(X, MS)) (M : ℕ) where
  good : Good g M
  s : X → Fin M → ℂ
  cont : Continuous s
  fix : ∀ x, matF g M x *ᵥ s x = s x
  ne : ∀ x, s x ≠ 0

theorem good_entry_zero {g : C(X, MS)} {M : ℕ} (h : Good g M) (x : X) {i j : ℕ} (hij : M ≤ i ∨ M ≤ j) :
    (g x).2.1 i j = 0 := by
  obtain ⟨Q, hQ⟩ := h x _ rfl
  rw [hQ]
  unfold padG
  rcases hij with hi | hj
  · rw [dite_eq_right (by omega)]
  · split_ifs <;> first | rfl | omega

/-- Raising a section to a larger stage. -/
def Sec.raise {g : C(X, MS)} {M : ℕ} (sc : Sec g M) {N : ℕ} (hMN : M ≤ N) : Sec g N where
  good := good_mono sc.good hMN
  s x i := if h : (i : ℕ) < M then sc.s x ⟨i, h⟩ else 0
  cont := continuous_pi fun i => by
    by_cases h : (i : ℕ) < M
    · simp only [h, ↓reduceDIte]; exact (continuous_apply _).comp sc.cont
    · simp only [h, ↓reduceDIte]; exact continuous_const
  fix x := by
    funext i
    simp only [mulVec, dotProduct, matF, Matrix.of_apply]
    have hsum : ∑ j : Fin N, (g x).2.1 i j * (if h : (j : ℕ) < M then sc.s x ⟨j, h⟩ else 0) =
        ∑ j : Fin M, (g x).2.1 i j * sc.s x j := by
      let F : ℕ → ℂ := fun j => (g x).2.1 i j * (if h : j < M then sc.s x ⟨j, h⟩ else 0)
      have hL : (∑ j : Fin N, (g x).2.1 i j * (if h : (j : ℕ) < M then sc.s x ⟨j, h⟩ else 0)) =
          ∑ j ∈ Finset.range N, F j := Fin.sum_univ_eq_sum_range F N
      have hR : (∑ j : Fin M, (g x).2.1 i j * sc.s x j) = ∑ j ∈ Finset.range M, F j := by
        rw [← Fin.sum_univ_eq_sum_range F M]
        exact Finset.sum_congr rfl fun j _ => by simp only [F, dite_eq_left j.2]
      rw [hL, hR]
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 hMN) fun j _ hj => ?_
      rw [Finset.mem_range] at hj
      simp only [F, dite_eq_right hj, mul_zero]
    rw [hsum]
    by_cases hi : (i : ℕ) < M
    · rw [dite_eq_left hi]
      have := congrFun (sc.fix x) ⟨i, hi⟩
      simpa [mulVec, dotProduct, matF] using this
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => by rw [good_entry_zero sc.good x (Or.inl (by omega)), zero_mul]
  ne x h0 := sc.ne x (funext fun i => by
    have := congrFun h0 ⟨i, by omega⟩
    simpa [i.2] using this)

/-- **Every line on `ℂP¹` has sections over both charts at a common stage.** -/
theorem exists_disk_sec (f : C(Grass 1 2, MS)) (hf1 : ∀ x, (f x).1 = 1) :
    ∃ N, Nonempty (Sec (f.comp c0) N) ∧ Nonempty (Sec (f.comp c1) N) := by
  have hsec : ∀ c : C(Dk, Grass 1 2), ∃ M, Nonempty (Sec (f.comp c) M) := fun c => by
    have hL : (⟦f.comp c⟧ : VectS Dk) = 1 := line_eq_one_of_contractible (fun x => hf1 (c x))
    obtain ⟨M, hM, s, hs, hfx⟩ := exists_section (X := Dk) (fun x => hf1 (c x)) hL
    exact ⟨M, ⟨⟨hM, s, hs, fun x => (hfx x).1, fun x => (hfx x).2⟩⟩⟩
  obtain ⟨M₀, ⟨sc₀⟩⟩ := hsec c0
  obtain ⟨M₁, ⟨sc₁⟩⟩ := hsec c1
  exact ⟨max M₀ M₁, ⟨sc₀.raise (le_max_left _ _)⟩, ⟨sc₁.raise (le_max_right _ _)⟩⟩

/-! ### Two sections of one rank-one projection -/

theorem vecMulVec_mulVec' {N : ℕ} (a b v : Fin N → ℂ) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The squared norm as a real number. -/
theorem dot_self_real {N : ℕ} (u : Fin N → ℂ) : star u ⬝ᵥ u = (((star u ⬝ᵥ u).re : ℝ) : ℂ) := by
  have h := dotProduct_star_self_nonneg u
  rw [Complex.nonneg_iff] at h
  exact Complex.ext rfl (by simp [← h.2])

theorem inner_ne_of_fix {N : ℕ} (P : Grass 1 N) {u v : Fin N → ℂ} (hu : P.1 *ᵥ u = u) (hv : P.1 *ᵥ v = v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) : star u ⬝ᵥ v ≠ 0 := by
  intro h0
  have hpos : 0 < star u ⬝ᵥ u := dotProduct_star_self_pos_iff.2 hu0
  set r : ℝ := (star u ⬝ᵥ u).re
  have hr : star u ⬝ᵥ u = (r : ℂ) := dot_self_real u
  have hr0 : 0 < r := by
    have := (Complex.lt_def.1 hpos).1; simpa using this
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hcs : star c = c := Complex.conj_ofReal _
  have hun : star (c • u) ⬝ᵥ (c • u) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hr, hcs, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne',
      Complex.ofReal_one]
  have hPu : P.1 *ᵥ (c • u) = c • u := by rw [mulVec_smul, hu]
  have hP := proj_eq_vecMulVec P hun hPu
  apply hv0
  rw [← hv, ← hP, vecMulVec_mulVec', star_smul, smul_dotProduct, h0, smul_zero, zero_smul]

/-! ### The transition loop and the degree -/

section Deg

variable {f : C(Grass 1 2, MS)}

theorem matF_grass {g : C(Dk, MS)} {N : ℕ} (h : Good g N) (hg1 : ∀ z, (g z).1 = 1) (z : Dk) :
    matF g N z ∈ Grass 1 N := by
  obtain ⟨Q, hQ⟩ := h z 1 (hg1 z)
  rw [matF_eq hQ]; exact Q.2

theorem wP_zero_one : wP 0 = wP 1 := Subtype.ext (by
  change Complex.exp (tpi * ((0 : I) : ℝ)) = Complex.exp (tpi * ((1 : I) : ℝ))
  rw [Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one,
    Complex.exp_zero]
  exact (Complex.exp_two_pi_mul_I).symm)

theorem wN_zero_one : wN 0 = wN 1 := Subtype.ext (by
  change Complex.exp (-(tpi * ((0 : I) : ℝ))) = Complex.exp (-(tpi * ((1 : I) : ℝ)))
  rw [Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, neg_zero,
    Complex.exp_zero, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one])

theorem trans_ne (hf1 : ∀ x, (f x).1 = 1) {N : ℕ} (sc0 : Sec (f.comp c0) N) (sc1 : Sec (f.comp c1) N) (t : I) :
    star (sc0.s (wP t)) ⬝ᵥ sc1.s (wN t) ≠ 0 := by
  have hP := matF_grass sc0.good (fun z => hf1 (c0 z)) (wP t)
  have e : matF (f.comp c1) N (wN t) = matF (f.comp c0) N (wP t) := by
    change matF f N (c1 (wN t)) = matF f N (c0 (wP t))
    rw [chart_circle]
  refine inner_ne_of_fix ⟨_, hP⟩ (sc0.fix _) ?_ (sc0.ne _) (sc1.ne _)
  change matF (f.comp c0) N (wP t) *ᵥ sc1.s (wN t) = sc1.s (wN t)
  rw [← e]; exact sc1.fix _

/-- **The transition loop of two chart sections.** -/
def trL (hf1 : ∀ x, (f x).1 = 1) {N : ℕ} (sc0 : Sec (f.comp c0) N) (sc1 : Sec (f.comp c1) N) : C(I, Cx) :=
  ⟨fun t => ⟨star (sc0.s (wP t)) ⬝ᵥ sc1.s (wN t), trans_ne hf1 sc0 sc1 t⟩, by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun t => ∑ i, star (sc0.s (wP t) i) * sc1.s (wN t) i
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (sc0.cont.comp continuous_wP)).star.mul
        ((continuous_apply i).comp (sc1.cont.comp continuous_wN))⟩

theorem trL_loop (hf1 : ∀ x, (f x).1 = 1) {N : ℕ} (sc0 : Sec (f.comp c0) N) (sc1 : Sec (f.comp c1) N) :
    trL hf1 sc0 sc1 0 = trL hf1 sc0 sc1 1 := by
  apply Subtype.ext
  change star (sc0.s (wP 0)) ⬝ᵥ sc1.s (wN 0) = star (sc0.s (wP 1)) ⬝ᵥ sc1.s (wN 1)
  rw [wP_zero_one, wN_zero_one]

/-- **The degree of a line on `ℂP¹`.** -/
def HasDeg (f : C(Grass 1 2, MS)) (hf1 : ∀ x, (f x).1 = 1) (n : ℤ) : Prop :=
  ∃ (N : ℕ) (sc0 : Sec (f.comp c0) N) (sc1 : Sec (f.comp c1) N), IsWind (trL hf1 sc0 sc1) n

theorem hasDeg_exists (hf1 : ∀ x, (f x).1 = 1) : ∃ n, HasDeg f hf1 n := by
  obtain ⟨N, ⟨sc0⟩, ⟨sc1⟩⟩ := exists_disk_sec f hf1
  obtain ⟨n, hn⟩ := wind_exists (trL hf1 sc0 sc1) (trL_loop hf1 sc0 sc1)
  exact ⟨n, N, sc0, sc1, hn⟩

/-! ### Independence of the sections -/

/-- A nowhere-zero scalar on the disk winds zero times along the boundary, in both orientations. -/
theorem wind_disk (g : C(Dk, Cx)) (w : I → Dk) (hw : Continuous w) (hw01 : w 0 = w 1) :
    IsWind (g.comp ⟨w, hw⟩) 0 := by
  have hm : ∀ (s : I) (t : I), ((s : ℝ) : ℂ) * (w t).1 ∈ Dk := fun s t => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg s.2.1]
    have h1 := (w t).2
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    nlinarith [s.2.2, norm_nonneg (w t).1]
  let H : C(I × I, Cx) := g.comp ⟨fun p => ⟨((p.1 : ℝ) : ℂ) * (w p.2).1, hm p.1 p.2⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (hw.comp continuous_snd))⟩
  have hloop : ∀ s, H (s, 0) = H (s, 1) := fun s => by
    show g ⟨((s : ℝ) : ℂ) * (w 0).1, hm s 0⟩ = g ⟨((s : ℝ) : ℂ) * (w 1).1, hm s 1⟩
    congr 1; exact Subtype.ext (by simp only [hw01])
  have h0 : IsWind (H.comp ⟨fun t => (0, t), by fun_prop⟩) 0 := by
    let Γ : C(I, ℂ) := ContinuousMap.const I (Complex.log (g ⟨0, by simp⟩).1)
    refine (isWind_iff_of_lift _ Γ (fun t => ?_) 0).2 (by simp [Γ])
    change Complex.exp (Complex.log (g ⟨0, _⟩).1) = (g ⟨((0 : I) : ℝ) * (w t).1, _⟩).1
    rw [Complex.exp_log (g _).2]
    congr 3
    simp
  have h1 := isWind_homotopy H hloop h0
  convert h1 using 2
  ext t
  change (g (w t)).1 = (g ⟨((1 : I) : ℝ) * (w t).1, _⟩).1
  congr 3
  simp

/-- Inner products are unchanged by raising the stage. -/
theorem dot_raise {M N : ℕ} (hMN : M ≤ N) (u v : Fin M → ℂ) :
    star (fun i : Fin N => if h : (i : ℕ) < M then u ⟨i, h⟩ else 0) ⬝ᵥ
      (fun i : Fin N => if h : (i : ℕ) < M then v ⟨i, h⟩ else 0) = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply]
  let F : ℕ → ℂ := fun i => if h : i < M then star (u ⟨i, h⟩) * v ⟨i, h⟩ else 0
  have hL : (∑ i : Fin N, star (if h : (i : ℕ) < M then u ⟨i, h⟩ else 0) *
      (if h : (i : ℕ) < M then v ⟨i, h⟩ else 0)) = ∑ i ∈ Finset.range N, F i := by
    rw [← Fin.sum_univ_eq_sum_range F N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F]; split_ifs <;> simp
  have hR : (∑ i : Fin M, star (u i) * v i) = ∑ i ∈ Finset.range M, F i := by
    rw [← Fin.sum_univ_eq_sum_range F M]
    exact Finset.sum_congr rfl fun i _ => by simp only [F, dite_eq_left i.2]
  rw [hL, hR]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hMN) fun i _ hi => ?_
  rw [Finset.mem_range] at hi
  simp only [F, dite_eq_right hi]

theorem trL_raise (hf1 : ∀ x, (f x).1 = 1) {N K : ℕ} (sc0 : Sec (f.comp c0) N) (sc1 : Sec (f.comp c1) N)
    (h : N ≤ K) : trL hf1 (sc0.raise h) (sc1.raise h) = trL hf1 sc0 sc1 :=
  ContinuousMap.ext fun t => Subtype.ext (dot_raise h _ _)

/-- The ratio of two sections of one line. -/
theorem sec_ratio {g : C(Dk, MS)} (hg1 : ∀ z, (g z).1 = 1) {N : ℕ} (a b : Sec g N) :
    ∃ μ : C(Dk, Cx), ∀ z, b.s z = (μ z).1 • a.s z := by
  have hpos : ∀ z, star (a.s z) ⬝ᵥ a.s z ≠ 0 := fun z => ne_of_gt (dotProduct_star_self_pos_iff.2 (a.ne z))
  have hne : ∀ z, (star (a.s z) ⬝ᵥ b.s z) / (star (a.s z) ⬝ᵥ a.s z) ≠ 0 := fun z =>
    div_ne_zero (inner_ne_of_fix ⟨_, matF_grass a.good hg1 z⟩ (a.fix z) (b.fix z) (a.ne z) (b.ne z)) (hpos z)
  refine ⟨⟨fun z => ⟨_, hne z⟩, ?_⟩, fun z => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hd : ∀ (u v : Dk → Fin N → ℂ), Continuous u → Continuous v →
        Continuous fun z => star (u z) ⬝ᵥ v z := fun u v hu hv => by
      show Continuous fun z => ∑ i, star (u z i) * v z i
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hu).star.mul ((continuous_apply i).comp hv)
    exact (hd _ _ a.cont b.cont).div (hd _ _ a.cont a.cont) hpos
  · -- `b` lies on the line spanned by `a`
    have hP : matF g N z ∈ Grass 1 N := matF_grass a.good hg1 z
    set r : ℝ := (star (a.s z) ⬝ᵥ a.s z).re
    have hr : star (a.s z) ⬝ᵥ a.s z = (r : ℂ) := dot_self_real _
    have hr0 : 0 < r := by
      have := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 (a.ne z))).1; simpa using this
    let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
    have hcs : star c = c := Complex.conj_ofReal _
    have hcc : c * c = (r : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, Complex.ofReal_inv]
    have hun : star (c • a.s z) ⬝ᵥ (c • a.s z) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hr, hcs, smul_eq_mul, smul_eq_mul, ← mul_assoc, hcc,
        inv_mul_cancel₀ (by exact_mod_cast hr0.ne')]
    have hPa : matF g N z *ᵥ (c • a.s z) = c • a.s z := by rw [mulVec_smul, a.fix]
    have hPm : vecMulVec (c • a.s z) (star (c • a.s z)) = matF g N z := proj_eq_vecMulVec ⟨_, hP⟩ hun hPa
    have := b.fix z
    change matF g N z *ᵥ b.s z = b.s z at this
    rw [← hPm, vecMulVec_mulVec', star_smul, smul_dotProduct, hcs, smul_smul] at this
    rw [← this]
    change _ = ((star (a.s z) ⬝ᵥ b.s z) / (star (a.s z) ⬝ᵥ a.s z)) • a.s z
    rw [hr, smul_eq_mul, mul_assoc, mul_comm (star (a.s z) ⬝ᵥ b.s z), ← mul_assoc, hcc, div_eq_inv_mul]

/-- **The winding number of the transition loop is independent of the sections at a fixed stage.** -/
theorem trL_change (hf1 : ∀ x, (f x).1 = 1) {N : ℕ} (a0 b0 : Sec (f.comp c0) N) (a1 b1 : Sec (f.comp c1) N)
    {n : ℤ} (h : IsWind (trL hf1 a0 a1) n) : IsWind (trL hf1 b0 b1) n := by
  obtain ⟨μ0, hμ0⟩ := sec_ratio (fun z => hf1 (c0 z)) a0 b0
  obtain ⟨μ1, hμ1⟩ := sec_ratio (fun z => hf1 (c1 z)) a1 b1
  let μ0c : C(Dk, Cx) := ⟨fun z => ⟨starRingEnd ℂ (μ0 z).1, (map_ne_zero _).2 (μ0 z).2⟩,
    Continuous.subtype_mk ((Complex.continuous_conj).comp (continuous_subtype_val.comp μ0.continuous)) _⟩
  have w0 := wind_disk μ0c wP continuous_wP wP_zero_one
  have w1 := wind_disk μ1 wN continuous_wN wN_zero_one
  have e : trL hf1 b0 b1 = mulP (mulP (μ0c.comp ⟨wP, continuous_wP⟩) (μ1.comp ⟨wN, continuous_wN⟩))
      (trL hf1 a0 a1) := by
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    change star (b0.s (wP t)) ⬝ᵥ b1.s (wN t) =
      starRingEnd ℂ (μ0 (wP t)).1 * (μ1 (wN t)).1 * (star (a0.s (wP t)) ⬝ᵥ a1.s (wN t))
    rw [hμ0, hμ1, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.star_def]; ring
  rw [e]
  have := isWind_mul (isWind_mul w0 w1) h
  simpa using this

/-- **The degree is well defined.** -/
theorem hasDeg_unique (hf1 : ∀ x, (f x).1 = 1) {n m : ℤ} (hn : HasDeg f hf1 n) (hm : HasDeg f hf1 m) :
    n = m := by
  obtain ⟨N, a0, a1, ha⟩ := hn
  obtain ⟨N', b0, b1, hb⟩ := hm
  let K := max N N'
  have ha' : IsWind (trL hf1 (a0.raise (le_max_left N N')) (a1.raise (le_max_left N N'))) n := by
    rw [trL_raise]; exact ha
  have hb' : IsWind (trL hf1 (b0.raise (le_max_right N N')) (b1.raise (le_max_right N N'))) m := by
    rw [trL_raise]; exact hb
  exact wind_unique (trL_change hf1 _ _ _ _ ha') hb'

end Deg

/-! ### The Hopf line -/

theorem phiM_fix (u : Fin 2 → ℂ) (hu : u ≠ 0) : phiM u *ᵥ u = u := by
  unfold phiM
  rw [show ((rho u)⁻¹ • vecMulVec u (star u)) *ᵥ u = (rho u)⁻¹ • (vecMulVec u (star u) *ᵥ u) by
    funext i; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum,
      mul_assoc], vecMulVec_mulVec', smul_smul]
  change ((rho u)⁻¹ * rho u) • u = u
  rw [inv_mul_cancel₀ (rho_ne hu), one_smul]

theorem hopf1 : ∀ x : Grass 1 2, (hopfLine x).1 = 1 := fun _ => rfl

/-- The tautological sections of the Hopf line over the two charts. -/
def hopfSec0 : Sec (hopfLine.comp c0) 2 where
  good := good_comp good_hopfLine c0
  s z := ![1, z.1]
  cont := by fun_prop
  fix z := by
    change matF hopfLine 2 (c0 z) *ᵥ _ = _
    rw [matF_hopfLine]; exact phiM_fix _ (vec_ne_zero_left _)
  ne z := vec_ne_zero_left _

def hopfSec1 : Sec (hopfLine.comp c1) 2 where
  good := good_comp good_hopfLine c1
  s z := ![z.1, 1]
  cont := by fun_prop
  fix z := by
    change matF hopfLine 2 (c1 z) *ᵥ _ = _
    rw [matF_hopfLine]; exact phiM_fix _ (vec_ne_zero_right _)
  ne z := vec_ne_zero_right _

/-- **The Hopf line has degree `-1`.** -/
theorem hasDeg_hopf : HasDeg hopfLine hopf1 (-1) := by
  refine ⟨2, hopfSec0, hopfSec1, ?_⟩
  let Γ : C(I, ℂ) := ⟨fun t => Complex.log 2 + (-1 : ℤ) * tpi * (t : ℝ), by fun_prop⟩
  refine (isWind_iff_of_lift _ Γ (fun t => ?_) (-1)).2 ?_
  · change Complex.exp (Complex.log 2 + (-1 : ℤ) * tpi * (t : ℝ)) =
      star (![1, Complex.exp (tpi * (t : ℝ))] : Fin 2 → ℂ) ⬝ᵥ ![Complex.exp (-(tpi * (t : ℝ))), 1]
    rw [Complex.exp_add, Complex.exp_log (by norm_num)]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, one_mul, mul_one]
    rw [Complex.star_def, ← Complex.exp_conj]
    have : (starRingEnd ℂ) (tpi * (t : ℝ)) = -(tpi * (t : ℝ)) := by
      simp only [tpi, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    rw [this]
    push_cast; ring_nf
  · change (Complex.log 2 + (-1 : ℤ) * tpi * ((1 : I) : ℝ)) - (Complex.log 2 + (-1 : ℤ) * tpi * ((0 : I) : ℝ)) = _
    simp

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
