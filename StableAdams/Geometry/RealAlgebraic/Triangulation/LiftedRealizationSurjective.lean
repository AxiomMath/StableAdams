module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedCanonicalPoint
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationFormula

@[expose] public section

/-!
# Surjectivity of the realization map

* `gpt_mem`, `stair_mem`: graph and staircase points over a base point lie in the lifted
  realization when the corresponding cylinder cell lies in `K`;
* `Psi_surj`: every point of `K` that lies in the cylinder over the triangulated base is in the
  image of the realization map (graph cells directly; bounded bands by the intermediate value
  theorem in the fill level).
-/

noncomputable section

open Set Finset Filter Topology

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}
variable {p : L.Fc → ℝ} {τ : L.Fc} {J : ℕ}

lemma sum_coord_eq (t : B.LV → ℝ) : ∑ v, t v = ∑ b, B.pt t b := (sum_pt t).symm

/-- Graph points of graph cells in `K` lie in the lifted realization. -/
theorem gpt_mem (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J < B.rr τ.1)
    (hG : B.GraphIn K τ.1 J) : B.gpt τ J p ∈ (B.lift K).real := by
  classical
  have hnn : ∀ v, 0 ≤ B.gpt τ J p v := fun v => by
    simp only [gpt]; split_ifs
    · exact hp.1 _
    · exact le_rfl
  have hsum : ∑ v, B.gpt τ J p v = 1 := by rw [sum_coord_eq, pt_gpt hτ hJ, hp.2.1]
  refine ⟨hnn, hsum, (B.lift K).supp_nonempty hsum, B.GS (L.sd.supp p) τ J,
    ⟨L.sd.supp p, hp.2.2, τ, hτ, Or.inl ⟨J, hJ, hG, rfl⟩⟩, fun v hv => ?_⟩
  rw [OSC.mem_supp] at hv
  simp only [gpt] at hv
  split_ifs at hv with h
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · exact absurd rfl hv

/-- Staircase points of bands in `K` lie in the lifted realization. -/
theorem stair_mem (hp : p ∈ L.sd.real) (hτ : IsTop (L.sd.supp p) τ) (hJ : J + 1 < B.rr τ.1)
    (hBd : B.BandIn K τ.1 J) {lam : ℝ} (hlam : lam ∈ Icc 0 (∑ b ∈ B.Dset τ J p, p b)) :
    B.stair τ J p lam ∈ (B.lift K).real := by
  classical
  set D := B.Dset τ J p
  have hDc := isChain_Dset (B := B) hp τ J
  have hfle : ∀ b ∈ D, OSC.fill D p lam b ≤ p b := fun b _ => OSC.fill_le D (hp.1 b) lam
  have hnn : ∀ v, 0 ≤ B.stair τ J p lam v := fun v => by
    simp only [stair, gpt, show B.Dset τ J p = D from rfl]
    split_ifs with h1 h2 h3 h4
    · exact sub_nonneg.2 (hfle _ h1)
    · exact OSC.fill_nonneg _ _ _ _
    · exact le_rfl
    · exact hp.1 _
    · exact le_rfl
  have hsum : ∑ v, B.stair τ J p lam v = 1 := by rw [sum_coord_eq, pt_stair hτ hJ, hp.2.1]
  -- the threshold of the staircase
  obtain ⟨μ, hμ, hμdef⟩ : ∃ μ ∈ L.sd.supp p, (∀ b ∈ D, 0 < OSC.fill D p lam b → μ.1 ⊆ b.1) ∧
      (∀ b ∈ D, OSC.fill D p lam b < p b → b.1 ⊆ μ.1) := by
    by_cases hex : ∃ b ∈ D, 0 < OSC.fill D p lam b
    · obtain ⟨μ, hμD, hμmin⟩ := Finset.exists_min_image (D.filter fun b => 0 < OSC.fill D p lam b)
        (fun b => b.1.card) (by obtain ⟨b, hb, h⟩ := hex; exact ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩)
      have hμD' := Finset.mem_filter.1 hμD
      refine ⟨μ, Dset_subset τ J p hμD'.1, fun b hb hpos => ?_, fun b hb hlt => ?_⟩
      · rcases hDc μ hμD'.1 b hb with h | h
        · exact h
        · rw [Finset.eq_of_subset_of_card_le h (hμmin b (Finset.mem_filter.2 ⟨hb, hpos⟩))]
      · rcases hDc b hb μ hμD'.1 with h | h
        · exact h
        · by_contra hne
          have hss : μ.1 ⊂ b.1 := Finset.ssubset_iff_subset_ne.2 ⟨h, fun he => hne (he ▸ subset_rfl)⟩
          have := OSC.fill_eq_of_lt hDc hp.1 hb hss hμD'.2
          linarith
    · push Not at hex
      refine ⟨τ, hτ.1, fun b hb hpos => absurd (hex b hb) (not_le.2 hpos), fun b hb _ =>
        hτ.2 b (Dset_subset τ J p hb)⟩
  refine ⟨hnn, hsum, (B.lift K).supp_nonempty hsum, B.SS (L.sd.supp p) τ J μ,
    ⟨L.sd.supp p, hp.2.2, τ, hτ, Or.inr ⟨J, hJ, hBd, μ, hμ, rfl⟩⟩, fun v hv => ?_⟩
  rw [OSC.mem_supp] at hv
  have hcomp : ∀ b ∈ L.sd.supp p, b.1 ⊆ μ.1 ∨ μ.1 ⊆ b.1 := fun b hb => hp.2.2.2 b hb μ hμ
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  simp only [stair, gpt, show B.Dset τ J p = D from rfl] at hv
  split_ifs at hv with h1 h2 h3 h4
  · -- lower vertex of a member of `D`
    have hb := Dset_subset τ J p h1
    refine ⟨hb, Or.inl ⟨hμdef.2 _ h1 (lt_of_le_of_ne (hfle _ h1) fun he => hv (by rw [he]; ring)),
      h2⟩⟩
  · -- upper vertex of a member of `D`
    have hb := Dset_subset τ J p h1
    exact ⟨hb, Or.inr ⟨hμdef.1 _ h1 (lt_of_le_of_ne (OSC.fill_nonneg _ _ _ _) (Ne.symm hv)), h3⟩⟩
  · exact absurd rfl hv
  · -- a collapsed member of the support
    have hcoin : B.rest τ.1 v.1.1 J = B.rest τ.1 v.1.1 (J + 1) := by
      by_contra h; exact h1 (Finset.mem_filter.2 ⟨h4.1, h⟩)
    refine ⟨h4.1, ?_⟩
    rcases hcomp _ h4.1 with h | h
    · exact Or.inl ⟨h, h4.2⟩
    · exact Or.inr ⟨h, h4.2.trans hcoin⟩
  · exact absurd rfl hv

lemma lerp_lerp {a b u v : ℝ} (hab : a < b) (huv : u < v) (z : ℝ) :
    lerp a b u v (lerp u v a b z) = z := by
  have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h2 : v - u ≠ 0 := (sub_pos.2 huv).ne'
  simp only [lerp]; field_simp; ring

lemma continuous_fill (D : Finset L.Fc) (w : L.Fc → ℝ) (b : L.Fc) :
    Continuous fun lam => OSC.fill D w lam b :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

/-- The realization of a point with a given base point. -/
lemma Psi_of_pt {t : B.LV → ℝ} (hpt : B.pt t = p) :
    B.Psi t = Fin.cons (B.omega p (B.yPL t)) (B.g (L.beta p)) := by
  simp [Psi, hpt]

/-- **Surjectivity onto the cells of `K` over the triangulated base.** -/
theorem Psi_surj {z : Fin (n + 1) → ℝ} (hz : Fin.tail z ∈ B.g '' L.real) (hzK : z ∈ K)
    (hcells : ∀ σ ∈ L.faces, ∀ S ∈ cylCells B.G (B.cell σ) (B.rr σ), (S ∩ K).Nonempty → S ⊆ K)
    (hKb : Bornology.IsBounded K) : z ∈ B.Psi '' (B.lift K).real := by
  classical
  obtain ⟨x, hx, hxz⟩ := hz
  set p := L.gamma x
  have hp : p ∈ L.sd.real := L.gamma_mem hx
  have hbp : L.beta p = x := L.beta_gamma hx
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hmem := beta_mem_openSimplex hp hτ
  rw [hbp] at hmem
  have hw : Fin.tail z ∈ B.cell τ.1 := hxz ▸ B.compat τ.1 τ.2 x hmem
  have hnum : secNum B.G (Fin.tail z) = B.rr τ.1 := B.num τ.1 τ.2 _ hw
  obtain ⟨S, hS, hzS⟩ := mem_cyl_cover B.G (B.cell τ.1) (B.rr τ.1)
    (fun s hs => B.num τ.1 τ.2 s hs) hw
  have hSK := hcells τ.1 τ.2 S hS ⟨z, hzS, hzK⟩
  have hXs := fun i i' (h : i < i') (h' : i' < B.rr τ.1) => Xh_strictMono (B := B) hp hτ h h'
  have hVs := Vh_strictMono (B := B) hp hτ
  have hVval : ∀ j, B.Vh τ p j = secVal B.G (Fin.tail z) j := fun j => by
    simp only [Vh]; rw [hbp, F_eq_secVal τ.2 hmem, hxz]
  have hcons : z = Fin.cons (z 0) (B.g (L.beta p)) := by rw [hbp, hxz, Fin.cons_self_tail]
  rcases hS with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · -- a graph cell: the graph point
    refine ⟨B.gpt τ j p, gpt_mem hp hτ hj hSK, ?_⟩
    rw [Psi_of_pt (pt_gpt hτ hj), yPL_gpt hτ hj, omega_eq hτ, plInterp_eq_node hXs hj, hVval]
    conv_rhs => rw [hcons]
    rw [hzS.2]
  · -- a band
    obtain ⟨-, hlo, hup⟩ := hzS
    -- unbounded bands cannot lie in the bounded set `K`
    obtain ⟨R, hR⟩ := hKb.subset_closedBall 0
    have hbound : ∀ y ∈ bandCell B.G (B.cell τ.1) (B.rr τ.1) j, |y 0| ≤ R := by
      intro y hy
      have := hR (hSK hy)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_le_pi_norm y 0).trans this
    have hmk : ∀ c : ℝ, (j = 0 ∨ secVal B.G (Fin.tail z) (j - 1) < c) →
        (j = B.rr τ.1 ∨ c < secVal B.G (Fin.tail z) j) →
        (Fin.cons c (Fin.tail z) : Fin (n + 1) → ℝ) ∈ bandCell B.G (B.cell τ.1) (B.rr τ.1) j := by
      intro c h1 h2
      exact ⟨by simpa using hw, by simpa using h1, by simpa using h2⟩
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · exfalso
      subst h0
      have := hbound _ (hmk (z 0 - |R| - |z 0| - 1) (Or.inl rfl) (by
        rcases hup with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith [abs_nonneg R, le_abs_self (z 0), neg_abs_le (z 0)])))
      simp only [Fin.cons_zero] at this
      have h1 : z 0 - |R| - |z 0| - 1 ≤ -|R| - 1 := by linarith [le_abs_self (z 0)]
      have h2 : |z 0 - |R| - |z 0| - 1| ≥ |R| + 1 := by
        rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith
      linarith [le_abs_self R]
    rcases eq_or_lt_of_le hj with hjr | hjr
    · exfalso
      subst hjr
      have := hbound _ (hmk (z 0 + |R| + |z 0| + 1) (by
        rcases hlo with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith [abs_nonneg R, le_abs_self (z 0), neg_abs_le (z 0)]))
        (Or.inl rfl))
      simp only [Fin.cons_zero] at this
      have h2 : |z 0 + |R| + |z 0| + 1| ≥ |R| + 1 := by
        rw [abs_of_pos (by linarith [abs_nonneg R, neg_abs_le (z 0)])]; linarith [neg_abs_le (z 0)]
      linarith [le_abs_self R]
    · -- a bounded band between sections `J = j - 1` and `j`
      set J := j - 1
      have hJ : J + 1 < B.rr τ.1 := by omega
      have hJj : J + 1 = j := by omega
      have hlo' : secVal B.G (Fin.tail z) J < z 0 := hlo.resolve_left (by omega)
      have hup' : z 0 < secVal B.G (Fin.tail z) (J + 1) := by
        rw [hJj]; exact hup.resolve_left (by omega)
      have hBd : B.BandIn K τ.1 J := by rw [BandIn, hJj]; exact hSK
      have hVJ : B.Vh τ p J < B.Vh τ p (J + 1) := hVs _ _ (Nat.lt_succ_self J) hJ
      have hXJ : B.Xh τ p J < B.Xh τ p (J + 1) := hXs _ _ (Nat.lt_succ_self J) hJ
      set y := lerp (B.Vh τ p J) (B.Vh τ p (J + 1)) (B.Xh τ p J) (B.Xh τ p (J + 1)) (z 0)
      have hy : y ∈ Icc (B.Xh τ p J) (B.Xh τ p (J + 1)) := by
        rw [hVval, hVval] at hVJ
        have := lerp_mem (u := B.Xh τ p J) (v := B.Xh τ p (J + 1)) hVJ hXJ.le
          ⟨hlo'.le, hup'.le⟩
        simp only [y, hVval]
        exact this
      set M := ∑ b ∈ B.Dset τ J p, p b
      have hM : (0 : ℝ) ≤ M := Finset.sum_nonneg fun b _ => hp.1 b
      have hcont : ContinuousOn (fun lam => B.yPL (B.stair τ J p lam)) (Icc 0 M) := by
        simp_rw [yPL_stair hτ hJ]
        exact (continuous_const.add (continuous_finsetSum _ fun b _ =>
          (continuous_fill _ _ b).mul continuous_const)).continuousOn
      obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc hM hcont
        (by rw [yPL_stair_zero hp hτ hJ, yPL_stair_full hp hτ hJ]; exact hy)
      refine ⟨B.stair τ J p lam, stair_mem hp hτ hJ hBd hlam, ?_⟩
      simp only at hval
      rw [Psi_of_pt (pt_stair hτ hJ lam), hval, omega_eq hτ, plInterp_eq_of_mem hXs hJ hy,
        show y = lerp (B.Vh τ p J) (B.Vh τ p (J + 1)) (B.Xh τ p J) (B.Xh τ p (J + 1)) (z 0) from rfl,
        lerp_lerp hXJ hVJ]
      exact hcons.symm

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
