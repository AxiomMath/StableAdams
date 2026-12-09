module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedComplex
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The realization map on generating simplices

For a point `t` of the lifted realization supported in a generating simplex over a chain with
top `τ'`, the realization `Psi t` is given by an explicit formula in terms of the extended
sections over `τ'`:

* graph simplices (`Psi_graph`): `Psi t = (F τ' j' (β p), g (β p))`;
* staircase simplices (`Psi_band`): the fibre coordinate is the guarded affine interpolation
  `lerpG` of the sections `j'`, `j'+1` at the PL height, which lies between the PL heights of the
  two sections.
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- Affine interpolation, guarded against a degenerate interval. -/
def lerpG (a b u v y : ℝ) : ℝ := if a < b then lerp a b u v y else u

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}

lemma Yv_strictMono (b : L.Fc) {i i' : ℕ} (hii : i < i') (hi' : i' < B.rr b.1) :
    B.F b.1 i (L.bary b.1) < B.F b.1 i' (L.bary b.1) := by
  have hb := L.bary_mem_openSimplex b.2
  rw [F_eq_secVal b.2 hb, F_eq_secVal b.2 hb]
  exact secVal_strictMono _ _ hii (by rw [numA b.2 _ hb]; exact hi')

lemma Yv_mono (b : L.Fc) {i i' : ℕ} (hii : i ≤ i') (hi' : i' < B.rr b.1) :
    B.F b.1 i (L.bary b.1) ≤ B.F b.1 i' (L.bary b.1) := by
  rcases eq_or_lt_of_le hii with rfl | h
  · exact le_rfl
  · exact (Yv_strictMono b h hi').le

lemma Yv_inj (b : L.Fc) {i i' : ℕ} (hi : i < B.rr b.1) (hi' : i' < B.rr b.1)
    (h : B.F b.1 i (L.bary b.1) = B.F b.1 i' (L.bary b.1)) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (Yv_strictMono b hlt hi').ne
  · exact heq
  · exact absurd h (Yv_strictMono b hgt hi).ne'

lemma exists_top {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) : ∃ τ, IsTop (L.sd.supp p) τ := by
  obtain ⟨τ, hτ, htop⟩ := L.chain_exists_top hp.2.2.1 hp.2.2.2
  exact ⟨τ, hτ, htop⟩

lemma beta_mem_openSimplex {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) {τ : L.Fc}
    (hτ : IsTop (L.sd.supp p) τ) : L.beta p ∈ L.openSimplex τ.1 :=
  ⟨L.beta_mem hp, L.supp_beta hp hτ.1 hτ.2⟩

lemma beta_mem_closedSimp {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) {τ τ' : L.Fc}
    (hτ : IsTop (L.sd.supp p) τ) (hττ : τ.1 ⊆ τ'.1) : L.beta p ∈ L.closedSimp τ'.1 :=
  L.closedSimp_mono hττ (L.openSimplex_subset_closedSimp _ (beta_mem_openSimplex hp hτ))

/-- PL heights over the top are strictly increasing. -/
lemma Xh_strictMono {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) {τ : L.Fc}
    (hτ : IsTop (L.sd.supp p) τ) {i i' : ℕ} (hii : i < i') (hi' : i' < B.rr τ.1) :
    B.Xh τ p i < B.Xh τ p i' := by
  classical
  simp only [Xh]
  apply Finset.sum_lt_sum
  · intro b _
    by_cases hb : b ∈ L.sd.supp p
    · refine mul_le_mul_of_nonneg_left ?_ (hp.1 b)
      have hbτ := hτ.2 b hb
      exact Yv_mono b (rest_mono (B := B) τ.2 b.2 hbτ hii.le hi')
        (rest_spec (B := B) τ.2 b.2 hbτ hi').1
    · have : p b = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
      simp [this]
  · refine ⟨τ, Finset.mem_univ _, ?_⟩
    have hpτ : 0 < p τ := lt_of_le_of_ne (hp.1 τ) (Ne.symm ((L.sd.mem_supp).1 hτ.1))
    rw [rest_self (B := B) τ.2 (hii.trans hi'), rest_self (B := B) τ.2 hi']
    exact mul_lt_mul_of_pos_left (Yv_strictMono τ hii hi') hpτ

/-- PL heights through a larger top. -/
lemma Xh_trans {p : L.Fc → ℝ} {τ τ' : L.Fc} (hτ : IsTop (L.sd.supp p) τ) (hττ : τ.1 ⊆ τ'.1)
    {j : ℕ} (hj : j < B.rr τ'.1) : B.Xh τ' p j = B.Xh τ p (B.rest τ'.1 τ.1 j) := by
  classical
  simp only [Xh]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ L.sd.supp p
  · rw [rest_trans (B := B) τ'.2 τ.2 b.2 hττ (hτ.2 b hb) hj]
  · have : p b = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
    simp [this]

/-- Actual section values through a larger top. -/
lemma Vh_trans {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) {τ τ' : L.Fc} (hτ : IsTop (L.sd.supp p) τ)
    (hττ : τ.1 ⊆ τ'.1) {j : ℕ} (hj : j < B.rr τ'.1) :
    B.Vh τ p (B.rest τ'.1 τ.1 j) = B.F τ'.1 j (L.beta p) := by
  simp only [Vh]
  rw [(rest_spec (B := B) τ'.2 τ.2 hττ hj).2 _
    (L.openSimplex_subset_closedSimp _ (beta_mem_openSimplex hp hτ))]

/-! ## Graph simplices -/

lemma coord_eq_of_GS {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ : L.Fc}
    {j : ℕ} (hsub : (B.lift K).supp t ⊆ B.GS Φ τ j) (v : B.LV) :
    t v = if (v.2 : ℕ) = B.rest τ.1 v.1.1 j then B.pt t v.1 else 0 := by
  classical
  have hzero : ∀ w : B.LV, (w.2 : ℕ) ≠ B.rest τ.1 w.1.1 j → t w = 0 := by
    intro w hw
    by_contra h
    exact hw (Finset.mem_filter.1 (hsub ((OSC.mem_supp _).2 h))).2.2
  split_ifs with hv
  · simp only [pt]
    rw [Finset.sum_eq_single v.2]
    · intro m _ hm
      exact hzero ⟨v.1, m⟩ (fun h => hm (Fin.ext (h.trans hv.symm)))
    · simp
  · exact hzero v hv

theorem yPL_graph {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ : L.Fc}
    {j : ℕ} (hsub : (B.lift K).supp t ⊆ B.GS Φ τ j) : B.yPL t = B.Xh τ (B.pt t) j := by
  classical
  simp only [yPL, Xh, Yv]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [coord_eq_of_GS ht hsub]
  by_cases hr : B.rest τ.1 b.1 j < B.rr b.1
  · rw [Finset.sum_eq_single ⟨_, hr⟩]
    · simp
    · intro m _ hm
      simp only [ite_mul, zero_mul]
      rw [ite_eq_right (fun h => hm (Fin.ext h))]
    · simp
  · have hp0 : B.pt t b = 0 := by
      refine (pt_eq_zero_iff ht.1 b).2 fun m => ?_
      rw [coord_eq_of_GS ht hsub]
      rw [ite_eq_right (fun (h : (m : ℕ) = B.rest τ.1 b.1 j) => hr (h ▸ m.2))]
    simp [hp0]

/-- **The realization on graph simplices.** -/
theorem Psi_graph {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' : L.Fc}
    (hΦ : Φ ∈ L.sd.faces) (hτ' : IsTop Φ τ') {j : ℕ} (hj : j < B.rr τ'.1)
    (hsub : (B.lift K).supp t ⊆ B.GS Φ τ' j) :
    B.Psi t = Fin.cons (B.F τ'.1 j (L.beta (B.pt t))) (B.g (L.beta (B.pt t))) := by
  classical
  have hp := pt_mem ht
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hsuppΦ : L.sd.supp (B.pt t) ⊆ Φ := by
    rw [supp_pt ht.1]
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    exact (Finset.mem_filter.1 (hsub hv)).2.1
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsuppΦ hτ.1)
  have hJ := (rest_spec (B := B) τ'.2 τ.2 hττ hj).1
  simp only [Psi]
  congr 1
  rw [omega_eq hτ, yPL_graph ht hsub, Xh_trans hτ hττ hj,
    plInterp_eq_node (fun i i' h h' => Xh_strictMono hp hτ h h') hJ, Vh_trans hp hτ hττ hj]

/-! ## Staircase simplices -/

/-- PL heights as sums over lifted vertices. -/
lemma Xh_eq_sum (t : B.LV → ℝ) (τ : L.Fc) (j : ℕ) :
    B.Xh τ (B.pt t) j = ∑ v, t v * B.F v.1.1 (B.rest τ.1 v.1.1 j) (L.bary v.1.1) := by
  simp only [Xh, pt, Finset.sum_mul]
  exact (Fintype.sum_sigma (fun v : B.LV =>
    t v * B.F v.1.1 (B.rest τ.1 v.1.1 j) (L.bary v.1.1))).symm

lemma mem_SS_cases {t : B.LV → ℝ} {Φ : Finset L.Fc} {τ μ : L.Fc} {j : ℕ}
    (hsub : (B.lift K).supp t ⊆ B.SS Φ τ j μ) {v : B.LV} (hv : t v ≠ 0) :
    v.1 ∈ Φ ∧ ((v.1.1 ⊆ μ.1 ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 j) ∨
      (μ.1 ⊆ v.1.1 ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 (j + 1))) :=
  (Finset.mem_filter.1 (hsub ((OSC.mem_supp _).2 hv))).2

/-- The PL height of a staircase point lies between its two bounding sections. -/
theorem yPL_band_bounds {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' μ : L.Fc}
    (hτ' : IsTop Φ τ') {j : ℕ} (hj : j + 1 < B.rr τ'.1) (hsub : (B.lift K).supp t ⊆ B.SS Φ τ' j μ) :
    B.Xh τ' (B.pt t) j ≤ B.yPL t ∧ B.yPL t ≤ B.Xh τ' (B.pt t) (j + 1) := by
  classical
  rw [Xh_eq_sum, Xh_eq_sum, yPL]
  have key : ∀ v : B.LV, t v ≠ 0 →
      B.F v.1.1 (B.rest τ'.1 v.1.1 j) (L.bary v.1.1) ≤ B.Yv v ∧
        B.Yv v ≤ B.F v.1.1 (B.rest τ'.1 v.1.1 (j + 1)) (L.bary v.1.1) := by
    intro v hv
    obtain ⟨hvΦ, hcase⟩ := mem_SS_cases hsub hv
    have hbτ := hτ'.2 _ hvΦ
    have hlo := rest_spec (B := B) τ'.2 v.1.2 hbτ (by omega : j < B.rr τ'.1)
    have hup := rest_spec (B := B) τ'.2 v.1.2 hbτ hj
    have hmono := rest_mono (B := B) τ'.2 v.1.2 hbτ (Nat.le_succ j) hj
    simp only [Yv]
    rcases hcase with ⟨-, he⟩ | ⟨-, he⟩
    · rw [← he]; exact ⟨le_rfl, Yv_mono v.1 (he ▸ hmono) hup.1⟩
    · rw [← he]; exact ⟨Yv_mono v.1 (he ▸ hmono) v.2.2, le_rfl⟩
  constructor
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : t v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left (key v hv).1 (ht.1 v)
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : t v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left (key v hv).2 (ht.1 v)

/-- **The realization on staircase simplices.** -/
theorem Psi_band {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' μ : L.Fc}
    (hτ' : IsTop Φ τ') {j : ℕ} (hj : j + 1 < B.rr τ'.1) (hsub : (B.lift K).supp t ⊆ B.SS Φ τ' j μ) :
    B.Psi t = Fin.cons (lerpG (B.Xh τ' (B.pt t) j) (B.Xh τ' (B.pt t) (j + 1))
      (B.F τ'.1 j (L.beta (B.pt t))) (B.F τ'.1 (j + 1) (L.beta (B.pt t))) (B.yPL t))
      (B.g (L.beta (B.pt t))) := by
  classical
  have hp := pt_mem ht
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hsuppΦ : L.sd.supp (B.pt t) ⊆ Φ := by
    rw [supp_pt ht.1]
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    exact (Finset.mem_filter.1 (hsub hv)).2.1
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsuppΦ hτ.1)
  have hj0 : j < B.rr τ'.1 := by omega
  have hlo := (rest_spec (B := B) τ'.2 τ.2 hττ hj0).1
  have hup := (rest_spec (B := B) τ'.2 τ.2 hττ hj).1
  have hmono := rest_mono (B := B) τ'.2 τ.2 hττ (Nat.le_succ j) hj
  have hskip := rest_noskip (B := B) τ'.2 τ.2 hττ hj
  obtain ⟨hy1, hy2⟩ := yPL_band_bounds ht hτ' hj hsub
  have hXs : ∀ i i', i < i' → i' < B.rr τ.1 → B.Xh τ (B.pt t) i < B.Xh τ (B.pt t) i' :=
    fun i i' h h' => Xh_strictMono hp hτ h h'
  simp only [Psi]
  congr 1
  rw [omega_eq hτ]
  rw [Xh_trans hτ hττ hj0] at hy1
  rw [Xh_trans hτ hττ hj] at hy2
  rw [Xh_trans hτ hττ hj0, Xh_trans hτ hττ hj]
  rw [← Vh_trans hp hτ hττ hj0, ← Vh_trans hp hτ hττ hj]
  generalize B.rest τ'.1 τ.1 j = Jlo at *
  generalize B.rest τ'.1 τ.1 (j + 1) = Jup at *
  simp only [lerpG]
  split_ifs with hlt
  · have hJ : Jup = Jlo + 1 := by
      rcases eq_or_lt_of_le hmono with he | h
      · rw [he] at hlt; exact absurd hlt (lt_irrefl _)
      · omega
    subst hJ
    exact plInterp_eq_of_mem hXs hup ⟨hy1, hy2⟩
  · have hJ : Jup = Jlo := by
      rcases eq_or_lt_of_le hmono with he | h
      · exact he.symm
      · exact absurd (hXs _ _ h hup) hlt
    subst hJ
    have hy : B.yPL t = B.Xh τ (B.pt t) Jup := le_antisymm hy2 hy1
    rw [hy, plInterp_eq_node hXs hlo]

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
