module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedCanonicalPoint
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationFormula
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationSurjective

@[expose] public section

/-!
# Open simplices of the lifted complex map into cells

`Psi_openSimplex_cell`: for every face `σ` of the lifted complex, all points of the open simplex
of `σ` are mapped by the realization into one cylinder cell over the cell of the top of the
base of `σ`. The canonical type (graph point at level `J`, or interior staircase point between
`J` and `J+1`) of a point is determined by its support, hence constant on an open simplex.
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}
variable {p : L.Fc → ℝ} {τ : L.Fc} {J : ℕ}

lemma mem_supp_gpt {v : B.LV} :
    v ∈ (B.lift K).supp (B.gpt τ J p) ↔ v.1 ∈ L.sd.supp p ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 J := by
  rw [OSC.mem_supp]
  simp only [gpt]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (L.sd.mem_supp).1 h.1⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

lemma mem_supp_stair_levels {lam : ℝ} {v : B.LV} (hv : v ∈ (B.lift K).supp (B.stair τ J p lam)) :
    v.1 ∈ L.sd.supp p ∧ ((v.2 : ℕ) = B.rest τ.1 v.1.1 J ∨ (v.2 : ℕ) = B.rest τ.1 v.1.1 (J + 1)) := by
  rw [OSC.mem_supp] at hv
  simp only [stair, gpt] at hv
  split_ifs at hv with h1 h2 h3 h4
  · exact ⟨Dset_subset τ J p h1, Or.inl h2⟩
  · exact ⟨Dset_subset τ J p h1, Or.inr h3⟩
  · exact absurd rfl hv
  · exact ⟨h4.1, Or.inl h4.2⟩
  · exact absurd rfl hv

lemma top_mem_Dset (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1) : τ ∈ B.Dset τ J p := by
  refine Finset.mem_filter.2 ⟨hτ.1, ?_⟩
  rw [rest_self (B := B) τ.2 (by omega), rest_self (B := B) τ.2 hJ]; omega

/-- An interior staircase point carries the upper vertex over the top. -/
lemma top_up_mem_supp (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1)
    {lam : ℝ} (hlam : lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p, p b)) :
    (⟨τ, ⟨J + 1, hJ⟩⟩ : B.LV) ∈ (B.lift K).supp (B.stair τ J p lam) := by
  classical
  have hτD := top_mem_Dset (B := B) hτ hJ
  have habove : OSC.above (B.Dset τ J p) p τ = 0 := by
    simp only [OSC.above]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_filter.1 hx
    exact absurd (hτ.2 x (Dset_subset τ J p hx'.1)) (not_subset_of_ssubset hx'.2)
  have hpτ : 0 < p τ := lt_of_le_of_ne (hp.1 τ) (Ne.symm ((L.sd.mem_supp).1 hτ.1))
  have hfill : 0 < OSC.fill (B.Dset τ J p) p lam τ := by
    simp only [OSC.fill, habove, sub_zero]
    exact lt_max_of_lt_right (lt_min hpτ hlam.1)
  rw [OSC.mem_supp]
  simp only [stair, hτD, ite_true]
  have hne : (J + 1 : ℕ) ≠ B.rest τ.1 τ.1 J := by rw [rest_self (B := B) τ.2 (by omega)]; omega
  rw [ite_eq_right hne, ite_eq_left (by rw [rest_self (B := B) τ.2 hJ])]
  exact hfill.ne'

/-- An interior staircase point carries a lower vertex over a member of `Dset`. -/
lemma exists_low_mem_supp (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1)
    {lam : ℝ} (hlam : lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p, p b)) :
    ∃ b ∈ B.Dset τ J p, ∃ m : Fin (B.rr b.1), (m : ℕ) = B.rest τ.1 b.1 J ∧
      (⟨b, m⟩ : B.LV) ∈ (B.lift K).supp (B.stair τ J p lam) := by
  classical
  have hsum := OSC.sum_fill _ _ rfl (isChain_Dset (B := B) hp τ J) hp.1 hlam.1.le hlam.2.le
  obtain ⟨b, hb, hlt⟩ : ∃ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b < p b := by
    by_contra hcon
    push Not at hcon
    have : ∑ b ∈ B.Dset τ J p, p b ≤ ∑ b ∈ B.Dset τ J p, OSC.fill (B.Dset τ J p) p lam b :=
      Finset.sum_le_sum hcon
    linarith [hlam.2]
  have hbs := Dset_subset τ J p hb
  refine ⟨b, hb, ⟨_, rest_lt_of_supp hτ (by omega) hbs⟩, rfl, ?_⟩
  rw [OSC.mem_supp]
  simp only [stair, hb, ite_true, ite_eq_left rfl]
  exact (sub_pos.2 hlt).ne'

/-- Canonical points with equal supports have the same canonical type. -/
theorem type_of_supp {p p' : L.Fc → ℝ} (hp : p ∈ L.sd.real) (hp' : p' ∈ L.sd.real)
    (hτ : IsTop (L.sd.supp p) τ) (hsp : L.sd.supp p = L.sd.supp p') {t t' : B.LV → ℝ}
    (hsupp : (B.lift K).supp t = (B.lift K).supp t')
    (ht : (∃ J < B.rr τ.1, t = B.gpt τ J p) ∨
      (∃ J, J + 1 < B.rr τ.1 ∧ ∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p, p b), t = B.stair τ J p lam))
    (ht' : (∃ J < B.rr τ.1, t' = B.gpt τ J p') ∨
      (∃ J, J + 1 < B.rr τ.1 ∧ ∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p', p' b), t' = B.stair τ J p' lam)) :
    (∃ J < B.rr τ.1, t = B.gpt τ J p ∧ t' = B.gpt τ J p') ∨
      (∃ J, J + 1 < B.rr τ.1 ∧
        (∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p, p b), t = B.stair τ J p lam) ∧
        (∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J p', p' b), t' = B.stair τ J p' lam)) := by
  have hτ' : IsTop (L.sd.supp p') τ := hsp ▸ hτ
  have gtop : ∀ {q : L.Fc → ℝ}, IsTop (L.sd.supp q) τ → ∀ {J} (hJ : J < B.rr τ.1),
      (⟨τ, ⟨J, hJ⟩⟩ : B.LV) ∈ (B.lift K).supp (B.gpt τ J q) := fun {q} hq {J} hJ =>
    mem_supp_gpt.2 ⟨hq.1, (rest_self (B := B) τ.2 hJ).symm⟩
  rcases ht with ⟨J, hJ, rfl⟩ | ⟨J, hJ, lam, hlam, rfl⟩ <;>
    rcases ht' with ⟨J', hJ', rfl⟩ | ⟨J', hJ', lam', hlam', rfl⟩
  · have h := mem_supp_gpt.1 (hsupp ▸ gtop hτ hJ)
    simp only at h
    rw [rest_self (B := B) τ.2 hJ'] at h
    obtain rfl := h.2
    exact Or.inl ⟨J, hJ, rfl, rfl⟩
  · exfalso
    have h1 := mem_supp_gpt.1 (hsupp.symm ▸ top_up_mem_supp (K := K) hp' hτ' hJ' hlam')
    simp only at h1
    rw [rest_self (B := B) τ.2 hJ] at h1
    obtain ⟨b, hbD, m, hm, hmem⟩ := exists_low_mem_supp (K := K) hp' hτ' hJ' hlam'
    have h2 := mem_supp_gpt.1 (hsupp.symm ▸ hmem)
    simp only at h2
    rw [← h1.2] at h2
    exact (Finset.mem_filter.1 hbD).2 (hm.symm.trans h2.2)
  · exfalso
    have h1 := mem_supp_gpt.1 (hsupp ▸ top_up_mem_supp (K := K) hp hτ hJ hlam)
    simp only at h1
    rw [rest_self (B := B) τ.2 hJ'] at h1
    obtain ⟨b, hbD, m, hm, hmem⟩ := exists_low_mem_supp (K := K) hp hτ hJ hlam
    have h2 := mem_supp_gpt.1 (hsupp ▸ hmem)
    simp only at h2
    rw [← h1.2] at h2
    exact (Finset.mem_filter.1 hbD).2 (hm.symm.trans h2.2)
  · have h1 := (mem_supp_stair_levels (hsupp ▸ top_up_mem_supp (K := K) hp hτ hJ hlam)).2
    have h2 := (mem_supp_stair_levels (hsupp.symm ▸ top_up_mem_supp (K := K) hp' hτ' hJ' hlam')).2
    simp only at h1 h2
    rw [rest_self (B := B) τ.2 (by omega), rest_self (B := B) τ.2 hJ'] at h1
    rw [rest_self (B := B) τ.2 (by omega), rest_self (B := B) τ.2 hJ] at h2
    have hJJ : J = J' := by omega
    subst hJJ
    exact Or.inr ⟨J, hJ, ⟨lam, hlam, rfl⟩, ⟨lam', hlam', rfl⟩⟩

/-- **Open simplices map into cells.** -/
theorem Psi_openSimplex_cell {σ : Finset B.LV} (hσ : σ ∈ (B.lift K).faces) :
    ∃ τ : L.Fc, τ.1 ∈ L.faces ∧ ∃ S ∈ cylCells B.G (B.cell τ.1) (B.rr τ.1),
      ∀ t ∈ (B.lift K).openSimplex σ, B.Psi t ∈ S := by
  classical
  obtain ⟨t₀, ht₀⟩ : ((B.lift K).openSimplex σ).Nonempty :=
    ⟨_, (B.lift K).bary_mem_openSimplex hσ⟩
  have hp₀ := pt_mem ht₀.1
  obtain ⟨τ, hτ₀⟩ := exists_top hp₀
  have hsuppeq : ∀ t ∈ (B.lift K).openSimplex σ, L.sd.supp (B.pt t) = L.sd.supp (B.pt t₀) := by
    intro t ht
    rw [supp_pt ht.1.1, supp_pt ht₀.1.1, ht.2, ht₀.2]
  have htop : ∀ t ∈ (B.lift K).openSimplex σ, IsTop (L.sd.supp (B.pt t)) τ := fun t ht => by
    rw [hsuppeq t ht]; exact hτ₀
  -- the type at every point agrees with the type at the reference point
  have htype : ∀ t ∈ (B.lift K).openSimplex σ,
      (∃ J < B.rr τ.1, t₀ = B.gpt τ J (B.pt t₀) ∧ t = B.gpt τ J (B.pt t)) ∨
      (∃ J, J + 1 < B.rr τ.1 ∧
        (∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J (B.pt t₀), B.pt t₀ b), t₀ = B.stair τ J (B.pt t₀) lam) ∧
        (∃ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J (B.pt t), B.pt t b), t = B.stair τ J (B.pt t) lam)) :=
    fun t ht => type_of_supp hp₀ (pt_mem ht.1) hτ₀ (hsuppeq t ht).symm (ht₀.2.trans ht.2.symm)
      (repr ht₀.1 hτ₀) (repr ht.1 (htop t ht))
  -- the cell of a graph point and of an interior staircase point
  have hcellG : ∀ t ∈ (B.lift K).openSimplex σ, ∀ J < B.rr τ.1, t = B.gpt τ J (B.pt t) →
      B.Psi t ∈ graphCell B.G (B.cell τ.1) J := by
    intro t ht J hJ he
    have hp := pt_mem ht.1
    have hτ := htop t ht
    have hmem := beta_mem_openSimplex hp hτ
    have hw := B.compat τ.1 τ.2 _ hmem
    rw [Psi_of_pt rfl, he, pt_gpt hτ hJ, yPL_gpt hτ hJ, omega_eq hτ,
      plInterp_eq_node (fun i i' h h' => Xh_strictMono (B := B) hp hτ h h') hJ]
    refine ⟨by simpa using hw, ?_⟩
    simp only [Fin.cons_zero, Fin.tail_cons, Vh]
    exact F_eq_secVal τ.2 hmem
  have hcellB : ∀ t ∈ (B.lift K).openSimplex σ, ∀ J, J + 1 < B.rr τ.1 →
      ∀ lam ∈ Ioo 0 (∑ b ∈ B.Dset τ J (B.pt t), B.pt t b), t = B.stair τ J (B.pt t) lam →
      B.Psi t ∈ bandCell B.G (B.cell τ.1) (B.rr τ.1) (J + 1) := by
    intro t ht J hJ lam hlam he
    have hp := pt_mem ht.1
    have hτ := htop t ht
    have hmem := beta_mem_openSimplex hp hτ
    have hw := B.compat τ.1 τ.2 _ hmem
    have hXs := fun i i' (h : i < i') (h' : i' < B.rr τ.1) => Xh_strictMono (B := B) hp hτ h h'
    obtain ⟨hy1, hy2⟩ := yPL_stair_mem hp hτ hJ hlam
    rw [← he] at hy1 hy2
    have hVs := Vh_strictMono (B := B) hp hτ
    rw [Psi_of_pt rfl, omega_eq hτ, plInterp_eq_of_mem hXs hJ ⟨hy1.le, hy2.le⟩]
    have hXlt := hXs _ _ (Nat.lt_succ_self J) hJ
    have hVlt := hVs _ _ (Nat.lt_succ_self J) hJ
    have hl1 := lerp_strictMono (u := B.Vh τ (B.pt t) J) (v := B.Vh τ (B.pt t) (J + 1)) hXlt hVlt hy1
    have hl2 := lerp_strictMono (u := B.Vh τ (B.pt t) J) (v := B.Vh τ (B.pt t) (J + 1)) hXlt hVlt hy2
    rw [lerp_left] at hl1
    rw [lerp_right hXlt] at hl2
    refine ⟨by simpa using hw, Or.inr ?_, Or.inr ?_⟩
    · simp only [Fin.cons_zero, Fin.tail_cons, Nat.add_sub_cancel]
      have : B.Vh τ (B.pt t) J = secVal B.G (B.g (L.beta (B.pt t))) J := F_eq_secVal τ.2 hmem
      linarith
    · simp only [Fin.cons_zero, Fin.tail_cons]
      have : B.Vh τ (B.pt t) (J + 1) = secVal B.G (B.g (L.beta (B.pt t))) (J + 1) :=
        F_eq_secVal τ.2 hmem
      linarith
  rcases htype t₀ ht₀ with ⟨J, hJ, h₀, -⟩ | ⟨J, hJ, ⟨lam₀, hlam₀, h₀⟩, -⟩
  · refine ⟨τ, τ.2, graphCell B.G (B.cell τ.1) J, Or.inl ⟨J, hJ, rfl⟩, fun t ht => ?_⟩
    rcases htype t ht with ⟨J', hJ', h₀', h'⟩ | ⟨J', hJ', ⟨lam₁, hlam₁, h₁⟩, -⟩
    · have hJJ : J = J' := by
        have := h₀.symm.trans h₀'
        have h := mem_supp_gpt.1 (this ▸ (mem_supp_gpt.2 ⟨hτ₀.1,
          (rest_self (B := B) τ.2 hJ).symm⟩ : (⟨τ, ⟨J, hJ⟩⟩ : B.LV) ∈
            (B.lift K).supp (B.gpt τ J (B.pt t₀))))
        simp only at h
        rw [rest_self (B := B) τ.2 hJ'] at h
        exact h.2
      subst hJJ
      exact hcellG t ht J hJ h'
    · exfalso
      have := h₀.symm.trans h₁
      have h := top_up_mem_supp (K := K) hp₀ hτ₀ hJ' hlam₁
      rw [← this] at h
      obtain ⟨b, hbD, m, hm, hmem⟩ := exists_low_mem_supp (K := K) hp₀ hτ₀ hJ' hlam₁
      rw [← this] at hmem
      have h1 := mem_supp_gpt.1 h
      have h2 := mem_supp_gpt.1 hmem
      simp only at h1 h2
      rw [rest_self (B := B) τ.2 hJ] at h1
      rw [← h1.2] at h2
      exact (Finset.mem_filter.1 hbD).2 (hm.symm.trans h2.2)
  · refine ⟨τ, τ.2, bandCell B.G (B.cell τ.1) (B.rr τ.1) (J + 1), Or.inr ⟨J + 1, hJ.le, rfl⟩,
      fun t ht => ?_⟩
    rcases htype t ht with ⟨J', hJ', h₀', -⟩ | ⟨J', hJ', ⟨lam₁, hlam₁, h₁⟩, ⟨lam, hlam, h⟩⟩
    · exfalso
      have := h₀.symm.trans h₀'
      have h := top_up_mem_supp (K := K) hp₀ hτ₀ hJ hlam₀
      rw [this] at h
      obtain ⟨b, hbD, m, hm, hmem⟩ := exists_low_mem_supp (K := K) hp₀ hτ₀ hJ hlam₀
      rw [this] at hmem
      have h1 := mem_supp_gpt.1 h
      have h2 := mem_supp_gpt.1 hmem
      simp only at h1 h2
      rw [rest_self (B := B) τ.2 hJ'] at h1
      rw [← h1.2] at h2
      exact (Finset.mem_filter.1 hbD).2 (hm.symm.trans h2.2)
    · have hJJ : J = J' := by
        have := h₀.symm.trans h₁
        have h1 := (mem_supp_stair_levels (this ▸ top_up_mem_supp (K := K) hp₀ hτ₀ hJ hlam₀)).2
        have h2 := (mem_supp_stair_levels (this.symm ▸ top_up_mem_supp (K := K) hp₀ hτ₀ hJ' hlam₁)).2
        simp only at h1 h2
        rw [rest_self (B := B) τ.2 (by omega), rest_self (B := B) τ.2 hJ'] at h1
        rw [rest_self (B := B) τ.2 (by omega), rest_self (B := B) τ.2 hJ] at h2
        omega
      subst hJJ
      exact hcellB t ht J hJ lam hlam h

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
