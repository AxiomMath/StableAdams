module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.ChainFilling
public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedComplex
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationContinuous

@[expose] public section

/-!
# Canonical points of the lifted realization

Over a base point `p` (top `τ` of its support) and a level `J`:

* `gpt τ J p`: the graph point, mass `p b` on the vertex `(b, rest τ b J)`;
* `stair τ J p λ`: the staircase point between levels `J` and `J+1`, with mass `λ` moved from the
  lower to the upper vertices, filled from the top among the members of the support on which the
  two levels differ (`Dset`).

Their base points are `p` (`pt_gpt`, `pt_stair`); their PL heights are `Xh τ p J` and
`Xh τ p J + ∑ fill · d` (`yPL_gpt`, `yPL_stair`); the latter is strictly increasing in `λ` on
`[0, ∑_{Dset} p]` (`yPL_stair_strictMonoOn`).
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}

variable (B) in
/-- Members of the support on which levels `J` and `J+1` differ. -/
def Dset (τ : L.Fc) (J : ℕ) (p : L.Fc → ℝ) : Finset L.Fc :=
  (L.sd.supp p).filter fun b => B.rest τ.1 b.1 J ≠ B.rest τ.1 b.1 (J + 1)

variable (B) in
/-- The PL jump between levels `J` and `J+1` at the barycentre of `b`. -/
def dlt (τ : L.Fc) (J : ℕ) (b : L.Fc) : ℝ :=
  B.F b.1 (B.rest τ.1 b.1 (J + 1)) (L.bary b.1) - B.F b.1 (B.rest τ.1 b.1 J) (L.bary b.1)

variable (B) in
/-- The graph point at level `J`. -/
def gpt (τ : L.Fc) (J : ℕ) (p : L.Fc → ℝ) : B.LV → ℝ := fun v =>
  if v.1 ∈ L.sd.supp p ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 J then p v.1 else 0

variable (B) in
/-- The staircase point at fill level `λ`. -/
def stair (τ : L.Fc) (J : ℕ) (p : L.Fc → ℝ) (lam : ℝ) : B.LV → ℝ := fun v =>
  if v.1 ∈ B.Dset τ J p then
    (if (v.2 : ℕ) = B.rest τ.1 v.1.1 J then p v.1 - OSC.fill (B.Dset τ J p) p lam v.1
      else if (v.2 : ℕ) = B.rest τ.1 v.1.1 (J + 1) then OSC.fill (B.Dset τ J p) p lam v.1 else 0)
  else B.gpt τ J p v

lemma Dset_subset (τ : L.Fc) (J : ℕ) (p : L.Fc → ℝ) : B.Dset τ J p ⊆ L.sd.supp p :=
  Finset.filter_subset _ _

lemma isChain_Dset {p : L.Fc → ℝ} (hp : p ∈ L.sd.real) (τ : L.Fc) (J : ℕ) :
    L.IsChain (B.Dset τ J p) :=
  fun a ha b hb => hp.2.2.2 a (Dset_subset τ J p ha) b (Dset_subset τ J p hb)

/-- Sum over the fibre over `b` of a function supported on one level. -/
lemma sum_fin_single {r : ℕ} {m : ℕ} (hm : m < r) (c : ℝ) :
    ∑ i : Fin r, (if (i : ℕ) = m then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
  · simp

lemma sum_fin_double {r : ℕ} {m m' : ℕ} (hm : m < r) (hm' : m' < r) (hne : m ≠ m') (c c' : ℝ) :
    ∑ i : Fin r, (if (i : ℕ) = m then c else if (i : ℕ) = m' then c' else 0) = c + c' := by
  have : ∀ i : Fin r, (if (i : ℕ) = m then c else if (i : ℕ) = m' then c' else 0) =
      (if (i : ℕ) = m then c else 0) + (if (i : ℕ) = m' then c' else 0) := by
    intro i
    by_cases h : (i : ℕ) = m
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (h ▸ hne)]; ring
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, sum_fin_single hm,
    sum_fin_single hm']

variable {p : L.Fc → ℝ} {τ : L.Fc} {J : ℕ}

lemma rest_lt_of_supp (hτ : IsTop (L.sd.supp p) τ) {j : ℕ} (hj : j < B.rr τ.1) {b : L.Fc}
    (hb : b ∈ L.sd.supp p) : B.rest τ.1 b.1 j < B.rr b.1 :=
  (rest_spec (B := B) τ.2 b.2 (hτ.2 b hb) hj).1

lemma pt_gpt (hτ : IsTop (L.sd.supp p) τ) (hJ : J < B.rr τ.1) : B.pt (B.gpt τ J p) = p := by
  funext b
  simp only [pt, gpt]
  by_cases hb : b ∈ L.sd.supp p
  · simp only [hb, true_and]
    exact sum_fin_single (rest_lt_of_supp hτ hJ hb) _
  · simp only [hb, false_and, ite_false, Finset.sum_const_zero]
    by_contra h; exact hb ((L.sd.mem_supp).2 (Ne.symm h))

lemma pt_stair (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) (lam : ℝ) :
    B.pt (B.stair τ J p lam) = p := by
  funext b
  simp only [pt, stair]
  by_cases hD : b ∈ B.Dset τ J p
  · simp only [hD, ite_true]
    have hb := Dset_subset τ J p hD
    rw [sum_fin_double (rest_lt_of_supp hτ (by omega) hb) (rest_lt_of_supp hτ hJ hb)
      (Finset.mem_filter.1 hD).2]
    ring
  · simp only [hD, ite_false]
    exact congrFun (pt_gpt hτ (by omega)) b

lemma yPL_gpt (hτ : IsTop (L.sd.supp p) τ) (hJ : J < B.rr τ.1) :
    B.yPL (B.gpt τ J p) = B.Xh τ p J := by
  classical
  rw [yPL, Fintype.sum_sigma, Xh]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gpt, Yv]
  by_cases hb : b ∈ L.sd.supp p
  · simp only [hb, true_and, ite_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨_, rest_lt_of_supp hτ hJ hb⟩]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
    · simp
  · have : p b = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
    simp [hb, this]

lemma inner_gpt (hτ : IsTop (L.sd.supp p) τ) (hJ : J < B.rr τ.1) (b : L.Fc) :
    ∑ i : Fin (B.rr b.1), B.gpt τ J p ⟨b, i⟩ * B.F b.1 i (L.bary b.1) =
      p b * B.F b.1 (B.rest τ.1 b.1 J) (L.bary b.1) := by
  classical
  simp only [gpt]
  by_cases hb : b ∈ L.sd.supp p
  · simp only [hb, true_and, ite_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨_, rest_lt_of_supp hτ hJ hb⟩]
    · simp
    · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
    · simp
  · have : p b = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
    simp [hb, this]

lemma inner_stair (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) (lam : ℝ) (b : L.Fc) :
    ∑ i : Fin (B.rr b.1), B.stair τ J p lam ⟨b, i⟩ * B.F b.1 i (L.bary b.1) =
      p b * B.F b.1 (B.rest τ.1 b.1 J) (L.bary b.1) +
        if b ∈ B.Dset τ J p then OSC.fill (B.Dset τ J p) p lam b * B.dlt τ J b else 0 := by
  classical
  by_cases hD : b ∈ B.Dset τ J p
  · simp only [stair, hD, ite_true]
    have hb := Dset_subset τ J p hD
    have hne := (Finset.mem_filter.1 hD).2
    have h1 := rest_lt_of_supp hτ (by omega : J < B.rr τ.1) hb
    have h2 := rest_lt_of_supp hτ hJ hb
    have : ∀ i : Fin (B.rr b.1), (if (i : ℕ) = B.rest τ.1 b.1 J then p b -
        OSC.fill (B.Dset τ J p) p lam b else if (i : ℕ) = B.rest τ.1 b.1 (J + 1) then
        OSC.fill (B.Dset τ J p) p lam b else 0) * B.F b.1 i (L.bary b.1) =
        (if (i : ℕ) = B.rest τ.1 b.1 J then (p b - OSC.fill (B.Dset τ J p) p lam b) *
          B.F b.1 (B.rest τ.1 b.1 J) (L.bary b.1) else if (i : ℕ) = B.rest τ.1 b.1 (J + 1) then
          OSC.fill (B.Dset τ J p) p lam b * B.F b.1 (B.rest τ.1 b.1 (J + 1)) (L.bary b.1)
          else 0) := by
      intro i
      by_cases ha : (i : ℕ) = B.rest τ.1 b.1 J
      · rw [ite_eq_left ha, ite_eq_left ha, show (i : ℕ) = _ from ha]
      · rw [ite_eq_right ha, ite_eq_right ha]
        by_cases hb' : (i : ℕ) = B.rest τ.1 b.1 (J + 1)
        · rw [ite_eq_left hb', ite_eq_left hb', show (i : ℕ) = _ from hb']
        · rw [ite_eq_right hb', ite_eq_right hb', zero_mul]
    rw [Finset.sum_congr rfl fun i _ => this i, sum_fin_double h1 h2 hne, dlt]
    ring
  · simp only [stair, hD, ite_false, add_zero]
    exact inner_gpt hτ (by omega) b

lemma yPL_stair (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) (lam : ℝ) :
    B.yPL (B.stair τ J p lam) =
      B.Xh τ p J + ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b * B.dlt τ J b := by
  classical
  rw [yPL, Fintype.sum_sigma]
  simp only [Yv]
  rw [Finset.sum_congr rfl fun b _ => inner_stair hτ hJ lam b, Finset.sum_add_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, Xh]

lemma dlt_pos (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) {b : L.Fc}
    (hb : b ∈ B.Dset τ J p) : 0 < B.dlt τ J b := by
  have hb' := Dset_subset τ J p hb
  have hne := (Finset.mem_filter.1 hb).2
  have hmono := rest_mono (B := B) τ.2 b.2 (hτ.2 b hb') (Nat.le_succ J) hJ
  exact sub_pos.2 (Yv_strictMono b (lt_of_le_of_ne hmono hne) (rest_lt_of_supp hτ hJ hb'))

/-- **Strict monotonicity of the staircase height.** -/
theorem yPL_stair_strictMonoOn (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ)
    (hJ : J + 1 < B.rr τ.1) :
    StrictMonoOn (fun lam => B.yPL (B.stair τ J p lam)) (Icc 0 (∑ b ∈ B.Dset τ J p, p b)) := by
  classical
  intro lam hlam lam' hlam' hlt
  simp only [yPL_stair hτ hJ]
  have hD := isChain_Dset (B := B) hp τ J
  have hw : ∀ b, 0 ≤ p b := hp.1
  have hs := OSC.sum_fill _ _ rfl hD hw hlam.1 hlam.2
  have hs' := OSC.sum_fill _ _ rfl hD hw hlam'.1 hlam'.2
  have hmono : ∀ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b ≤ OSC.fill (B.Dset τ J p) p lam' b :=
    fun b _ => OSC.fill_mono _ _ hlt.le b
  obtain ⟨b, hb, hblt⟩ : ∃ b ∈ B.Dset τ J p,
      OSC.fill (B.Dset τ J p) p lam b < OSC.fill (B.Dset τ J p) p lam' b := by
    by_contra hcon
    push Not at hcon
    have : ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam' b ≤
        ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b := Finset.sum_le_sum hcon
    linarith
  have : ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b * B.dlt τ J b <
      ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam' b * B.dlt τ J b :=
    Finset.sum_lt_sum (fun c hc => mul_le_mul_of_nonneg_right (hmono c hc) (dlt_pos hτ hJ hc).le)
      ⟨b, hb, mul_lt_mul_of_pos_right hblt (dlt_pos hτ hJ hb)⟩
  linarith

/-! ## Representation of points -/

lemma stair_zero (hp : p ∈ L.sd.real) : B.stair τ J p 0 = B.gpt τ J p := by
  funext v
  simp only [stair]
  split_ifs with hD h1 h2
  · have : OSC.fill (B.Dset τ J p) p 0 v.1 = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith [OSC.above_nonneg (B.Dset τ J p) hp.1 v.1]))
    simp only [gpt, Dset_subset τ J p hD, h1, and_self, ite_true, this, sub_zero]
  · have : OSC.fill (B.Dset τ J p) p 0 v.1 = 0 :=
      max_eq_left (le_trans (min_le_right _ _) (by linarith [OSC.above_nonneg (B.Dset τ J p) hp.1 v.1]))
    simp only [gpt, h1, and_false, ite_false, this]
  · simp only [gpt, h1, and_false, ite_false]
  · rfl

lemma fill_full (hp : p ∈ L.sd.real) {b : L.Fc} (hb : b ∈ B.Dset τ J p) :
    OSC.fill (B.Dset τ J p) p (∑ b ∈ B.Dset τ J p, p b) b = p b := by
  classical
  have hle : OSC.above (B.Dset τ J p) p b + p b ≤ ∑ b ∈ B.Dset τ J p, p b := by
    simp only [OSC.above]
    have hsub : insert b ((B.Dset τ J p).filter fun x => b.1 ⊂ x.1) ⊆ B.Dset τ J p := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact (Finset.mem_filter.1 hx).1
    have hnot : b ∉ (B.Dset τ J p).filter fun x => b.1 ⊂ x.1 := by simp
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hp.1 x
    rw [Finset.sum_insert hnot] at this
    linarith
  simp only [OSC.fill]
  rw [min_eq_left (by linarith), max_eq_right (hp.1 b)]

lemma stair_full (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) :
    B.stair τ J p (∑ b ∈ B.Dset τ J p, p b) = B.gpt τ (J + 1) p := by
  funext v
  simp only [stair]
  by_cases hD : v.1 ∈ B.Dset τ J p
  · have hne := (Finset.mem_filter.1 hD).2
    have hb := Dset_subset τ J p hD
    simp only [hD, ite_true, fill_full hp hD, sub_self]
    by_cases h1 : (v.2 : ℕ) = B.rest τ.1 v.1.1 J
    · rw [ite_eq_left h1]
      simp only [gpt, hb, true_and]
      rw [ite_eq_right (fun h => hne (h1.symm.trans h))]
    · rw [ite_eq_right h1]
      simp only [gpt, hb, true_and]
  · simp only [hD, ite_false, gpt]
    by_cases hb : v.1 ∈ L.sd.supp p
    · have : B.rest τ.1 v.1.1 J = B.rest τ.1 v.1.1 (J + 1) := by
        by_contra h; exact hD (Finset.mem_filter.2 ⟨hb, h⟩)
      simp only [hb, true_and, this]
    · simp [hb]

/-- Graph-type points are graph points. -/
lemma eq_gpt_of_GS {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' : L.Fc}
    (hτ' : IsTop Φ τ') {j : ℕ} (hj : j < B.rr τ'.1) (hsub : (B.lift K).supp t ⊆ B.GS Φ τ' j)
    (hτ : IsTop (L.sd.supp (B.pt t)) τ) :
    t = B.gpt τ (B.rest τ'.1 τ.1 j) (B.pt t) := by
  have hsuppΦ : L.sd.supp (B.pt t) ⊆ Φ := suppΦ_of_region (B := B) (K := K)
    (fun v hv => (Finset.mem_filter.1 hv).2.1) ⟨ht, hsub⟩
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsuppΦ hτ.1)
  funext v
  rw [coord_eq_of_GS ht hsub]
  simp only [gpt]
  by_cases hb : v.1 ∈ L.sd.supp (B.pt t)
  · rw [rest_trans (B := B) τ'.2 τ.2 v.1.2 hττ (hτ.2 _ hb) hj]
    simp [hb]
  · have : B.pt t v.1 = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
    simp [hb, this]

lemma coord_le_pt {t : B.LV → ℝ} (ht : ∀ v, 0 ≤ t v) (b : L.Fc) (m : Fin (B.rr b.1)) :
    t ⟨b, m⟩ ≤ B.pt t b :=
  Finset.single_le_sum (f := fun i => t ⟨b, i⟩) (fun i _ => ht _) (Finset.mem_univ m)

lemma pt_eq_one {t : B.LV → ℝ} {b : L.Fc} (m₁ : Fin (B.rr b.1))
    (h : ∀ m : Fin (B.rr b.1), m ≠ m₁ → t ⟨b, m⟩ = 0) : B.pt t b = t ⟨b, m₁⟩ := by
  simp only [pt]
  rw [Finset.sum_eq_single m₁ (fun m _ hm => h m hm) (by simp)]

lemma pt_eq_two {t : B.LV → ℝ} {b : L.Fc} (m₁ m₂ : Fin (B.rr b.1)) (hne : m₁ ≠ m₂)
    (h : ∀ m : Fin (B.rr b.1), m ≠ m₁ → m ≠ m₂ → t ⟨b, m⟩ = 0) :
    B.pt t b = t ⟨b, m₁⟩ + t ⟨b, m₂⟩ := by
  classical
  simp only [pt]
  rw [← Finset.sum_subset (Finset.subset_univ {m₁, m₂}) (fun m _ hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact h m hm.1 hm.2), Finset.sum_pair hne]

/-- **Staircase-type points are graph or staircase points.** -/
theorem eq_of_SS {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' μ : L.Fc}
    (hτ' : IsTop Φ τ') (hμ : μ ∈ Φ) (hΦ : L.IsChain Φ) {j : ℕ} (hj : j + 1 < B.rr τ'.1)
    (hsub : (B.lift K).supp t ⊆ B.SS Φ τ' j μ) (hτ : IsTop (L.sd.supp (B.pt t)) τ) :
    (B.rest τ'.1 τ.1 (j + 1) = B.rest τ'.1 τ.1 j ∧ t = B.gpt τ (B.rest τ'.1 τ.1 j) (B.pt t)) ∨
      (B.rest τ'.1 τ.1 (j + 1) = B.rest τ'.1 τ.1 j + 1 ∧
        ∃ lam ∈ Icc 0 (∑ b ∈ B.Dset τ (B.rest τ'.1 τ.1 j) (B.pt t), B.pt t b),
          t = B.stair τ (B.rest τ'.1 τ.1 j) (B.pt t) lam) := by
  classical
  set p := B.pt t with hpdef
  have hp := pt_mem ht
  have hsuppΦ : L.sd.supp p ⊆ Φ := suppΦ_of_region (B := B) (K := K)
    (fun v hv => (Finset.mem_filter.1 hv).2.1) ⟨ht, hsub⟩
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsuppΦ hτ.1)
  have hj0 : j < B.rr τ'.1 := by omega
  set J := B.rest τ'.1 τ.1 j
  have hJr : J < B.rr τ.1 := (rest_spec (B := B) τ'.2 τ.2 hττ hj0).1
  have hJr' : B.rest τ'.1 τ.1 (j + 1) < B.rr τ.1 := (rest_spec (B := B) τ'.2 τ.2 hττ hj).1
  -- levels over the support, through the top `τ`
  have hlo : ∀ b ∈ L.sd.supp p, B.rest τ'.1 b.1 j = B.rest τ.1 b.1 J := fun b hb =>
    (rest_trans (B := B) τ'.2 τ.2 b.2 hττ (hτ.2 b hb) hj0).symm
  have hup : ∀ b ∈ L.sd.supp p, B.rest τ'.1 b.1 (j + 1) =
      B.rest τ.1 b.1 (B.rest τ'.1 τ.1 (j + 1)) := fun b hb =>
    (rest_trans (B := B) τ'.2 τ.2 b.2 hττ (hτ.2 b hb) hj).symm
  -- zero coordinates off the support
  have hoff : ∀ v : B.LV, v.1 ∉ L.sd.supp p → t v = 0 := by
    intro v hv
    have : p v.1 = 0 := by by_contra h; exact hv ((L.sd.mem_supp).2 h)
    exact (pt_eq_zero_iff ht.1 v.1).1 this v.2
  -- nonzero coordinates sit on the two levels
  have hlev : ∀ v : B.LV, t v ≠ 0 → v.1 ∈ L.sd.supp p ∧
      (((v.2 : ℕ) = B.rest τ.1 v.1.1 J ∧ v.1.1 ⊆ μ.1) ∨
        ((v.2 : ℕ) = B.rest τ.1 v.1.1 (B.rest τ'.1 τ.1 (j + 1)) ∧ μ.1 ⊆ v.1.1)) := by
    intro v hv
    have hvs : v.1 ∈ L.sd.supp p := by by_contra h; exact hv (hoff v h)
    obtain ⟨-, hcase⟩ := mem_SS_cases hsub hv
    refine ⟨hvs, ?_⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2.trans (hlo _ hvs), h1⟩
    · exact Or.inr ⟨h2.trans (hup _ hvs), h1⟩
  have hmono := rest_mono (B := B) τ'.2 τ.2 hττ (Nat.le_succ j) hj
  have hskip := rest_noskip (B := B) τ'.2 τ.2 hττ hj
  rcases eq_or_lt_of_le hmono with heq | hlt
  · -- collapsed at the top: a graph point
    left
    refine ⟨heq.symm, ?_⟩
    funext v
    simp only [gpt]
    by_cases hb : v.1 ∈ L.sd.supp p
    · have hone : ∀ m : Fin (B.rr v.1.1), (m : ℕ) ≠ B.rest τ.1 v.1.1 J → t ⟨v.1, m⟩ = 0 := by
        intro m hm
        by_contra h
        obtain ⟨-, hc⟩ := hlev ⟨v.1, m⟩ h
        rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hm h1
        · rw [← heq] at h1; exact hm h1
      have hm₁ := rest_lt_of_supp hτ hJr hb
      have := pt_eq_one (t := t) ⟨_, hm₁⟩ fun m hm => hone m (fun h => hm (Fin.ext h))
      by_cases hv2 : (v.2 : ℕ) = B.rest τ.1 v.1.1 J
      · simp only [hb, hv2, and_self, ite_true]
        rw [show p v.1 = _ from this]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv2))
      · simp only [hb, hv2, and_false, ite_false, true_and]
        exact hone v.2 hv2
    · simp only [hb, false_and, ite_false]; exact hoff v hb
  · -- a genuine staircase
    right
    have hJ1 : B.rest τ'.1 τ.1 (j + 1) = J + 1 := by
      have h1 : B.rest τ'.1 τ.1 j < B.rest τ'.1 τ.1 (j + 1) := hlt
      have h2 : B.rest τ'.1 τ.1 (j + 1) ≤ B.rest τ'.1 τ.1 j + 1 := hskip
      show B.rest τ'.1 τ.1 (j + 1) = B.rest τ'.1 τ.1 j + 1
      omega
    refine ⟨hJ1, ?_⟩
    rw [hJ1] at hlev
    have hJ1r : J + 1 < B.rr τ.1 := hJ1 ▸ hJr'
    set D := B.Dset τ J p
    -- the upper mass at a member of `D`
    let β : L.Fc → ℝ := fun b => if h : B.rest τ.1 b.1 (J + 1) < B.rr b.1 then t ⟨b, ⟨_, h⟩⟩ else 0
    set lam := ∑ b ∈ D, β b
    have hβ_eq : ∀ b (hb : b ∈ L.sd.supp p), β b = t ⟨b, ⟨_, rest_lt_of_supp hτ hJ1r hb⟩⟩ := by
      intro b hb; simp only [β, dite_eq_left (rest_lt_of_supp hτ hJ1r hb)]
    have hβ0 : ∀ b ∈ L.sd.supp p, 0 ≤ β b := fun b hb => by rw [hβ_eq b hb]; exact ht.1 _
    have hβp : ∀ b ∈ L.sd.supp p, β b ≤ p b := fun b hb => by
      rw [hβ_eq b hb]; exact coord_le_pt ht.1 b _
    -- the two coordinates at a member of `D` add up to `p b`
    have hsplit : ∀ b (hbD : b ∈ D),
        p b = t ⟨b, ⟨_, rest_lt_of_supp hτ hJr (Dset_subset τ J p hbD)⟩⟩ + β b := by
      intro b hbD
      have hb := Dset_subset τ J p hbD
      have hne := (Finset.mem_filter.1 hbD).2
      rw [hβ_eq b hb]
      refine pt_eq_two _ _ (fun h => hne (congrArg Fin.val h)) fun m h1 h2 => ?_
      by_contra hm
      obtain ⟨-, hc⟩ := hlev ⟨b, m⟩ hm
      rcases hc with ⟨e, -⟩ | ⟨e, -⟩
      · exact h1 (Fin.ext e)
      · exact h2 (Fin.ext e)
    have hzero : ∀ b ∈ D, ¬ μ.1 ⊆ b.1 → β b = 0 := by
      intro b hbD hμb
      have hb := Dset_subset τ J p hbD
      have hne := (Finset.mem_filter.1 hbD).2
      rw [hβ_eq b hb]
      by_contra hv
      obtain ⟨-, hc⟩ := hlev _ hv
      rcases hc with ⟨e, -⟩ | ⟨-, e⟩
      · exact hne e.symm
      · exact hμb e
    have hfull : ∀ b ∈ D, ¬ b.1 ⊆ μ.1 → β b = p b := by
      intro b hbD hbμ
      have hb := Dset_subset τ J p hbD
      have hne := (Finset.mem_filter.1 hbD).2
      rw [hsplit b hbD]
      have : t ⟨b, ⟨_, rest_lt_of_supp hτ hJr hb⟩⟩ = 0 := by
        by_contra hv
        obtain ⟨-, hc⟩ := hlev _ hv
        rcases hc with ⟨-, e⟩ | ⟨e, -⟩
        · exact hbμ e
        · exact hne e
      rw [this, zero_add]
    have hcomp : ∀ b ∈ D, b.1 ⊆ μ.1 ∨ μ.1 ⊆ b.1 := fun b hb =>
      hΦ b (hsuppΦ (Dset_subset τ J p hb)) μ hμ
    -- the fill reproduces the upper masses
    have hfill : ∀ b ∈ D, OSC.fill D p lam b = β b := by
      intro b hbD
      have hb := Dset_subset τ J p hbD
      have habove_le : ∀ b' ∈ D, b.1 ⊂ b'.1 → β b' ≤ p b' := fun b' hb' _ =>
        hβp b' (Dset_subset τ J p hb')
      by_cases h1 : b.1 ⊆ μ.1
      · by_cases h2 : μ.1 ⊆ b.1
        · -- `b = μ`
          have hbμ : b.1 = μ.1 := Finset.Subset.antisymm h1 h2
          have hlam : lam = β b + OSC.above D p b := by
            simp only [lam, OSC.above]
            rw [← Finset.add_sum_erase D β hbD]
            congr 1
            rw [Finset.sum_filter]
            rw [← Finset.sum_erase_add D _ hbD]
            have : (if b.1 ⊂ b.1 then p b else 0) = 0 := by simp
            rw [this, add_zero]
            refine Finset.sum_congr rfl fun b' hb' => ?_
            have hb'D := Finset.mem_of_mem_erase hb'
            have hne' : b' ≠ b := Finset.ne_of_mem_erase hb'
            rcases hcomp b' hb'D with h | h
            · have hnot : ¬ b.1 ⊂ b'.1 := fun hss => hne' (Subtype.ext
                (Finset.Subset.antisymm (h.trans (hbμ ▸ subset_rfl)) hss.1))
              rw [ite_eq_right hnot]
              exact hzero b' hb'D fun h' => hne' (Subtype.ext (Finset.Subset.antisymm
                (h.trans (hbμ ▸ subset_rfl)) (hbμ ▸ h')))
            · have hss : b.1 ⊂ b'.1 := Finset.ssubset_iff_subset_ne.2 ⟨hbμ ▸ h, fun he =>
                hne' (Subtype.ext he.symm)⟩
              rw [ite_eq_left hss]
              exact hfull b' hb'D fun h' => hne' (Subtype.ext (Finset.Subset.antisymm
                (h'.trans (hbμ ▸ subset_rfl)) (hbμ ▸ h)))
          simp only [OSC.fill, hlam, add_sub_cancel_right]
          rw [min_eq_right (hβp b hb), max_eq_right (hβ0 b hb)]
        · -- `b ⊂ μ`: nothing reaches `b`
          rw [hzero b hbD h2]
          simp only [OSC.fill]
          refine max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.2 ?_))
          simp only [lam, OSC.above]
          calc ∑ b' ∈ D, β b' = ∑ b' ∈ D.filter (fun b' => b.1 ⊂ b'.1), β b' := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun b' hb' => ?_
                split_ifs with hss
                · rfl
                · refine hzero b' hb' fun hμb' => hss ?_
                  exact Finset.ssubset_iff_subset_ne.2 ⟨h1.trans hμb', fun he =>
                    h2 (he ▸ hμb')⟩
            _ ≤ _ := Finset.sum_le_sum fun b' hb' =>
                hβp b' (Dset_subset τ J p (Finset.mem_filter.1 hb').1)
      · -- `μ ⊂ b`: `b` is full
        have hμb : μ.1 ⊆ b.1 := (hcomp b hbD).resolve_left h1
        rw [hfull b hbD h1]
        simp only [OSC.fill]
        rw [min_eq_left, max_eq_right (hp.1 b)]
        simp only [lam, OSC.above]
        have hsub' : insert b (D.filter fun b' => b.1 ⊂ b'.1) ⊆ D.filter fun b' => ¬ b'.1 ⊆ μ.1 := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_filter.2 ⟨hbD, h1⟩
          · have hx' := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨hx'.1, fun hxμ => h1 (hx'.2.1.trans hxμ)⟩
        have hnot : b ∉ D.filter fun b' => b.1 ⊂ b'.1 := by simp
        have hle1 : p b + ∑ b' ∈ D.filter (fun b' => b.1 ⊂ b'.1), p b' ≤
            ∑ b' ∈ D.filter (fun b' => ¬ b'.1 ⊆ μ.1), β b' := by
          rw [← Finset.sum_insert hnot]
          calc ∑ x ∈ insert b (D.filter fun b' => b.1 ⊂ b'.1), p x
              = ∑ x ∈ insert b (D.filter fun b' => b.1 ⊂ b'.1), β x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rcases Finset.mem_insert.1 hx with rfl | hx
                · exact (hfull x hbD h1).symm
                · have hx' := Finset.mem_filter.1 hx
                  exact (hfull x hx'.1 fun hxμ => h1 (hx'.2.1.trans hxμ)).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub' fun x hx _ =>
                hβ0 x (Dset_subset τ J p (Finset.mem_filter.1 hx).1)
        have hle2 : ∑ b' ∈ D.filter (fun b' => ¬ b'.1 ⊆ μ.1), β b' ≤ ∑ b' ∈ D, β b' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ =>
            hβ0 x (Dset_subset τ J p hx)
        linarith
    refine ⟨lam, ⟨Finset.sum_nonneg fun b hb => hβ0 b (Dset_subset τ J p hb),
      Finset.sum_le_sum fun b hb => hβp b (Dset_subset τ J p hb)⟩, ?_⟩
    funext v
    simp only [stair, show B.Dset τ J p = D from rfl]
    by_cases hbD : v.1 ∈ D
    · have hb := Dset_subset τ J p hbD
      have hne := (Finset.mem_filter.1 hbD).2
      simp only [hbD, ite_true, hfill v.1 hbD]
      by_cases h1 : (v.2 : ℕ) = B.rest τ.1 v.1.1 J
      · rw [ite_eq_left h1, hsplit v.1 hbD]
        have e : t v = t ⟨v.1, ⟨_, rest_lt_of_supp hτ hJr hb⟩⟩ :=
          congrArg (fun i => t ⟨v.1, i⟩) (Fin.ext h1)
        rw [e]; ring
      · rw [ite_eq_right h1]
        by_cases h2 : (v.2 : ℕ) = B.rest τ.1 v.1.1 (J + 1)
        · rw [ite_eq_left h2, hβ_eq v.1 hb]
          congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
        · rw [ite_eq_right h2]
          by_contra hv
          obtain ⟨-, hc⟩ := hlev v hv
          rcases hc with ⟨e, -⟩ | ⟨e, -⟩
          · exact h1 e
          · exact h2 e
    · simp only [hbD, ite_false, gpt]
      by_cases hb : v.1 ∈ L.sd.supp p
      · have hcoin : B.rest τ.1 v.1.1 J = B.rest τ.1 v.1.1 (J + 1) := by
          by_contra h; exact hbD (Finset.mem_filter.2 ⟨hb, h⟩)
        have hone : ∀ m : Fin (B.rr v.1.1), (m : ℕ) ≠ B.rest τ.1 v.1.1 J → t ⟨v.1, m⟩ = 0 := by
          intro m hm
          by_contra h
          obtain ⟨-, hc⟩ := hlev ⟨v.1, m⟩ h
          rcases hc with ⟨e, -⟩ | ⟨e, -⟩
          · exact hm e
          · exact hm (e.trans hcoin.symm)
        have := pt_eq_one (t := t) ⟨_, rest_lt_of_supp hτ hJr hb⟩ fun m hm =>
          hone m (fun h => hm (Fin.ext h))
        by_cases hv2 : (v.2 : ℕ) = B.rest τ.1 v.1.1 J
        · simp only [hb, hv2, and_self, ite_true]
          rw [show p v.1 = _ from this]; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv2))
        · simp only [hb, hv2, and_false, ite_false, true_and]
          exact hone v.2 hv2
      · simp only [hb, false_and, ite_false]; exact hoff v hb

/-! ## Injectivity -/

/-- **Representation**: every point is a graph point or an interior staircase point. -/
theorem repr {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) (hτ : IsTop (L.sd.supp (B.pt t)) τ) :
    (∃ J < B.rr τ.1, t = B.gpt τ J (B.pt t)) ∨
      (∃ J, J + 1 < B.rr τ.1 ∧ ∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J (B.pt t), B.pt t b),
        t = B.stair τ J (B.pt t) lam) := by
  have hp := pt_mem ht
  obtain ⟨-, S₀, ⟨Φ, hΦ, τ', hτ', hcase⟩, hsub⟩ := ht.2.2
  have hSΦ : ∀ v ∈ S₀, v.1 ∈ Φ := by
    intro v hv
    rcases hcase with ⟨j, -, -, rfl⟩ | ⟨j, -, -, μ, -, rfl⟩
    · exact (Finset.mem_filter.1 hv).2.1
    · exact (Finset.mem_filter.1 hv).2.1
  have hsuppΦ := suppΦ_of_region (B := B) (K := K) hSΦ ⟨ht, hsub⟩
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsuppΦ hτ.1)
  rcases hcase with ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, μ, hμ, rfl⟩
  · exact Or.inl ⟨_, (rest_spec (B := B) τ'.2 τ.2 hττ hj).1, eq_gpt_of_GS ht hτ' hj hsub hτ⟩
  · rcases eq_of_SS ht hτ' hμ hΦ.2 hj hsub hτ with ⟨-, he⟩ | ⟨hJ1, lam, hlam, he⟩
    · exact Or.inl ⟨_, (rest_spec (B := B) τ'.2 τ.2 hττ (by omega)).1, he⟩
    · have hJ1r : B.rest τ'.1 τ.1 j + 1 < B.rr τ.1 := hJ1 ▸ (rest_spec (B := B) τ'.2 τ.2 hττ hj).1
      rcases eq_or_lt_of_le hlam.1 with h0 | h0
      · left
        refine ⟨B.rest τ'.1 τ.1 j, by omega, ?_⟩
        exact he.trans (by rw [← h0, stair_zero hp])
      · rcases eq_or_lt_of_le hlam.2 with hM | hM
        · left
          refine ⟨B.rest τ'.1 τ.1 j + 1, hJ1r, ?_⟩
          exact he.trans (by rw [hM, stair_full hp hτ hJ1r])
        · exact Or.inr ⟨_, hJ1r, lam, ⟨h0, hM⟩, he⟩

lemma yPL_stair_zero (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) :
    B.yPL (B.stair τ J p 0) = B.Xh τ p J := by
  rw [stair_zero hp, yPL_gpt hτ (by omega)]

lemma yPL_stair_full (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) :
    B.yPL (B.stair τ J p (∑ b ∈ B.Dset τ J p, p b)) = B.Xh τ p (J + 1) := by
  rw [stair_full hp hτ hJ, yPL_gpt hτ hJ]

/-- Interior staircase heights lie strictly between consecutive section heights. -/
lemma yPL_stair_mem (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1)
    {lam : ℝ} (hlam : lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p, p b)) :
    B.Xh τ p J < B.yPL (B.stair τ J p lam) ∧ B.yPL (B.stair τ J p lam) < B.Xh τ p (J + 1) := by
  have hmono := yPL_stair_strictMonoOn (B := B) hp hτ hJ
  have hM : (0 : ℝ) ≤ ∑ b ∈ B.Dset τ J p, p b := le_trans hlam.1.le hlam.2.le
  constructor
  · have := hmono ⟨le_rfl, hM⟩ ⟨hlam.1.le, hlam.2.le⟩ hlam.1
    simp only at this
    rwa [yPL_stair_zero hp hτ hJ] at this
  · have := hmono ⟨hlam.1.le, hlam.2.le⟩ ⟨hM, le_rfl⟩ hlam.2
    simp only at this
    rwa [yPL_stair_full hp hτ hJ] at this

lemma Xh_mono (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) {i i' : ℕ} (h : i ≤ i')
    (hi' : i' < B.rr τ.1) : B.Xh τ p i ≤ B.Xh τ p i' := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (Xh_strictMono hp hτ hlt hi').le

/-- **Base point and PL height determine the point.** -/
theorem eq_of_pt_yPL {t t' : B.LV → ℝ} (ht : t ∈ (B.lift K).real) (ht' : t' ∈ (B.lift K).real)
    (hpt : B.pt t = B.pt t') (hy : B.yPL t = B.yPL t') : t = t' := by
  have hp := pt_mem ht
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hτ' : IsTop (L.sd.supp (B.pt t')) τ := hpt ▸ hτ
  set p := B.pt t
  have hXs := fun i i' (h : i < i') (h' : i' < B.rr τ.1) => Xh_strictMono (B := B) hp hτ h h'
  rcases repr ht hτ with ⟨J, hJ, he⟩ | ⟨J, hJ, lam, hlam, he⟩ <;>
    rcases repr ht' hτ' with ⟨J', hJ', he'⟩ | ⟨J', hJ', lam', hlam', he'⟩
  · -- two graph points
    rw [← hpt] at he'
    rw [he, he'] at hy ⊢
    rw [yPL_gpt hτ hJ, yPL_gpt hτ hJ'] at hy
    have : J = J' := by
      rcases lt_trichotomy J J' with h | h | h
      · exact absurd hy (hXs _ _ h hJ').ne
      · exact h
      · exact absurd hy (hXs _ _ h hJ).ne'
    rw [this]
  · -- a graph point and an interior staircase point: impossible
    exfalso
    rw [← hpt] at he' hlam'
    rw [he, he', yPL_gpt hτ hJ] at hy
    obtain ⟨h1, h2⟩ := yPL_stair_mem hp hτ hJ' hlam'
    rcases le_or_gt J J' with h | h
    · linarith [Xh_mono (B := B) hp hτ h (by omega)]
    · linarith [Xh_mono (B := B) hp hτ (show J' + 1 ≤ J by omega) hJ]
  · exfalso
    rw [← hpt] at he'
    rw [he, he', yPL_gpt hτ hJ'] at hy
    obtain ⟨h1, h2⟩ := yPL_stair_mem hp hτ hJ hlam
    rcases le_or_gt J' J with h | h
    · linarith [Xh_mono (B := B) hp hτ h (by omega)]
    · linarith [Xh_mono (B := B) hp hτ (show J + 1 ≤ J' by omega) hJ']
  · -- two interior staircase points
    rw [← hpt] at he' hlam'
    rw [he, he'] at hy ⊢
    obtain ⟨h1, h2⟩ := yPL_stair_mem hp hτ hJ hlam
    obtain ⟨h1', h2'⟩ := yPL_stair_mem hp hτ hJ' hlam'
    have hJJ : J = J' := by
      rcases lt_trichotomy J J' with h | h | h
      · have := Xh_mono (B := B) hp hτ (show J + 1 ≤ J' by omega) (by omega)
        linarith
      · exact h
      · have := Xh_mono (B := B) hp hτ (show J' + 1 ≤ J by omega) (by omega)
        linarith
    subst hJJ
    have := (yPL_stair_strictMonoOn (B := B) hp hτ hJ).injOn ⟨hlam.1.le, hlam.2.le⟩
      ⟨hlam'.1.le, hlam'.2.le⟩ hy
    rw [this]

/-- The PL height lies in the node range of the top. -/
lemma yPL_mem_range {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) (hτ : IsTop (L.sd.supp (B.pt t)) τ) :
    B.yPL t ∈ Icc (B.Xh τ (B.pt t) 0) (B.Xh τ (B.pt t) (B.rr τ.1 - 1)) := by
  have hp := pt_mem ht
  rcases repr ht hτ with ⟨J, hJ, he⟩ | ⟨J, hJ, lam, hlam, he⟩
  · rw [he, pt_gpt hτ hJ, yPL_gpt hτ hJ]
    exact ⟨Xh_mono (B := B) hp hτ (Nat.zero_le J) hJ, Xh_mono (B := B) hp hτ (by omega) (by omega)⟩
  · rw [he, pt_stair hτ hJ]
    rw [he, pt_stair hτ hJ] at hlam
    obtain ⟨h1, h2⟩ := yPL_stair_mem hp hτ hJ hlam
    exact ⟨le_trans (Xh_mono (B := B) hp hτ (Nat.zero_le J) (by omega)) h1.le,
      le_trans h2.le (Xh_mono (B := B) hp hτ (by omega) (by omega))⟩

/-- Actual section values over the top are strictly increasing. -/
lemma Vh_strictMono (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) :
    ∀ i i', i < i' → i' < B.rr τ.1 → B.Vh τ p i < B.Vh τ p i' := by
  intro i i' h h'
  have hmem := beta_mem_openSimplex hp hτ
  simp only [Vh]
  rw [F_eq_secVal τ.2 hmem, F_eq_secVal τ.2 hmem]
  exact secVal_strictMono _ _ h (by rw [numA τ.2 _ hmem]; exact h')

/-- **The realization map is injective.** -/
theorem Psi_injOn : Set.InjOn B.Psi (B.lift K).real := by
  intro t ht t' ht' he
  have hp := pt_mem ht
  have hp' := pt_mem ht'
  have htail : B.g (L.beta (B.pt t)) = B.g (L.beta (B.pt t')) := by
    have := congrArg Fin.tail he
    simpa [Psi] using this
  have hhead : B.omega (B.pt t) (B.yPL t) = B.omega (B.pt t') (B.yPL t') := by
    have := congrFun he 0
    simpa [Psi] using this
  have hbeta := B.ginj (L.beta_mem hp) (L.beta_mem hp') htail
  have hpt : B.pt t = B.pt t' := by
    rw [← L.gamma_beta hp, ← L.gamma_beta hp', hbeta]
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hτ' : IsTop (L.sd.supp (B.pt t')) τ := hpt ▸ hτ
  rw [omega_eq hτ, omega_eq hτ', ← hpt] at hhead
  have hmono := plInterp_strictMonoOn (fun i i' h h' => Xh_strictMono (B := B) hp hτ h h')
    (Vh_strictMono hp hτ)
  have hr' := yPL_mem_range ht' hτ'
  rw [← hpt] at hr'
  have hy := hmono.injOn (yPL_mem_range ht hτ) hr' hhead
  exact eq_of_pt_yPL ht ht' hpt hy

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
