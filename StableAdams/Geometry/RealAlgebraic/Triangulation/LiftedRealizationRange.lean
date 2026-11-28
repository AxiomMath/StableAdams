module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedComplex
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationContinuous
import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedCanonicalPoint

@[expose] public section

/-!
# The realization lands in `K`, compatibly with cells

* `Psi_mem`: for closed `K`, the realization maps the lifted realization into `K`;
* `Psi_openSimplex_cell`: every open simplex of the lifted complex is mapped into one cylinder
  cell (a graph or a band over the cell of the top of its base).
-/

noncomputable section

open Set Finset Filter Topology

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}
variable {p : L.Fc → ℝ} {τ : L.Fc} {J : ℕ}

/-- A graph lies in the closure of the band above it. -/
lemma graph_mem_closure_band {C : Set (Fin n → ℝ)} {r j : ℕ} (hj : j + 1 < r)
    (hnum : ∀ s ∈ C, secNum B.G s = r) {s : Fin n → ℝ} (hs : s ∈ C) (k : ℕ) (hk : k = j ∨ k = j + 1) :
    (Fin.cons (secVal B.G s k) s : Fin (n + 1) → ℝ) ∈ closure (bandCell B.G C r (j + 1)) := by
  have hlt : secVal B.G s j < secVal B.G s (j + 1) :=
    secVal_strictMono _ _ (Nat.lt_succ_self j) (by rw [hnum s hs]; exact hj)
  set a := secVal B.G s j
  set b := secVal B.G s (j + 1)
  have hmem : ∀ c, a < c → c < b → (Fin.cons c s : Fin (n + 1) → ℝ) ∈ bandCell B.G C r (j + 1) := by
    intro c h1 h2
    exact ⟨by simpa using hs, Or.inr (by simpa using h1), Or.inr (by simpa using h2)⟩
  have hcont : Continuous fun c : ℝ => (Fin.cons c s : Fin (n + 1) → ℝ) :=
    continuous_cons.comp (continuous_id.prodMk continuous_const)
  rcases hk with rfl | rfl
  · have hlim : Tendsto (fun c : ℝ => (Fin.cons c s : Fin (n + 1) → ℝ)) (𝓝[>] a) (𝓝 (Fin.cons a s)) :=
      (hcont.tendsto a).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with c hc using hmem c hc.1 hc.2
  · have hlim : Tendsto (fun c : ℝ => (Fin.cons c s : Fin (n + 1) → ℝ)) (𝓝[<] b) (𝓝 (Fin.cons b s)) :=
      (hcont.tendsto b).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with c hc using hmem c hc.1 hc.2

/-- **The realization lands in `K`.** -/
theorem Psi_mem (hKc : IsClosed K) {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) : B.Psi t ∈ K := by
  classical
  obtain ⟨-, S₀, ⟨Φ, hΦ, τ', hτ', hcase⟩, hsub⟩ := ht.2.2
  have hSΦ : ∀ v ∈ S₀, v.1 ∈ Φ := by
    intro v hv
    rcases hcase with ⟨j, -, -, rfl⟩ | ⟨j, -, -, μ, -, rfl⟩
    · exact (Finset.mem_filter.1 hv).2.1
    · exact (Finset.mem_filter.1 hv).2.1
  -- a vertex of `S₀` over the top `τ'`
  obtain ⟨v₀, hv₀S, hv₀τ⟩ : ∃ v₀ ∈ S₀, v₀.1 = τ' := by
    rcases hcase with ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, μ, hμ, rfl⟩
    · refine ⟨⟨τ', ⟨j, hj⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ'.1, ?_⟩, rfl⟩
      exact (rest_self (B := B) τ'.2 hj).symm
    · refine ⟨⟨τ', ⟨j + 1, hj⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ'.1, Or.inr
        ⟨hτ'.2 μ hμ, (rest_self (B := B) τ'.2 hj).symm⟩⟩, rfl⟩
  set e : B.LV → ℝ := Pi.single v₀ 1
  have he : e ∈ region B K S₀ := by
    refine ⟨⟨fun v => by simp only [e, Pi.single_apply]; split_ifs <;> norm_num, by simp [e], ?_⟩, ?_⟩
    · refine ⟨⟨v₀, (OSC.mem_supp _).2 (by simp [e])⟩, S₀, ⟨Φ, hΦ, τ', hτ', hcase⟩, fun v hv => ?_⟩
      have : v = v₀ := by
        by_contra h; exact ((OSC.mem_supp _).1 hv) (Pi.single_eq_of_ne h 1)
      rw [this]; exact hv₀S
    · intro v hv
      have : v = v₀ := by
        by_contra h; exact ((OSC.mem_supp _).1 hv) (Pi.single_eq_of_ne h 1)
      rw [this]; exact hv₀S
  -- the segment towards the vertex stays in the region
  have hmix : ∀ a : ℝ, 0 < a → a ≤ 1 → (1 - a) • t + a • e ∈ region B K S₀ ∧
      IsTop (L.sd.supp (B.pt ((1 - a) • t + a • e))) τ' := by
    intro a ha0 ha1
    have hval : ∀ v, ((1 - a) • t + a • e) v = (1 - a) * t v + a * e v := fun v => by simp
    have hnn : ∀ v, 0 ≤ ((1 - a) • t + a • e) v := fun v => by
      rw [hval]
      exact add_nonneg (mul_nonneg (by linarith) (ht.1 v)) (mul_nonneg ha0.le (he.1.1 v))
    have hsum : ∑ v, ((1 - a) • t + a • e) v = 1 := by
      simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum, ht.2.1, he.1.2.1]; ring
    have hsupp : (B.lift K).supp ((1 - a) • t + a • e) ⊆ S₀ := by
      intro v hv
      rw [OSC.mem_supp, hval] at hv
      by_cases htv : t v = 0
      · have : e v ≠ 0 := fun h => hv (by rw [htv, h]; ring)
        exact he.2 ((OSC.mem_supp _).2 this)
      · exact hsub ((OSC.mem_supp _).2 htv)
    have hreg : (1 - a) • t + a • e ∈ region B K S₀ :=
      ⟨⟨hnn, hsum, ⟨(B.lift K).supp_nonempty hsum, S₀, ⟨Φ, hΦ, τ', hτ', hcase⟩, hsupp⟩⟩, hsupp⟩
    refine ⟨hreg, ?_, fun b hb => hτ'.2 b (suppΦ_of_region hSΦ hreg hb)⟩
    rw [OSC.mem_supp]
    have h1 : 0 < B.pt ((1 - a) • t + a • e) τ' := by
      have := coord_le_pt hnn τ' (hv₀τ ▸ v₀.2 : Fin (B.rr τ'.1))
      have h2 : 0 < ((1 - a) • t + a • e) v₀ := by
        rw [hval]
        have : e v₀ = 1 := by simp [e]
        rw [this]
        nlinarith [ht.1 v₀]
      have h3 : ((1 - a) • t + a • e) v₀ ≤ B.pt ((1 - a) • t + a • e) τ' := by
        subst hv₀τ; exact coord_le_pt hnn v₀.1 v₀.2
      linarith
    exact h1.ne'
  -- on such points the realization lies in a cell of `K` or its closure
  have hgood : ∀ a : ℝ, 0 < a → a ≤ 1 → B.Psi ((1 - a) • t + a • e) ∈ K := by
    intro a ha0 ha1
    obtain ⟨hreg, htop⟩ := hmix a ha0 ha1
    set u := (1 - a) • t + a • e
    have hp := pt_mem hreg.1
    have hmem := beta_mem_openSimplex hp htop
    have hw : B.g (L.beta (B.pt u)) ∈ B.cell τ'.1 := B.compat τ'.1 τ'.2 _ hmem
    rcases hcase with ⟨j, hj, hG, rfl⟩ | ⟨j, hj, hBd, μ, hμ, rfl⟩
    · rw [Psi_graph hreg.1 hΦ hτ' hj hreg.2, F_eq_secVal τ'.2 hmem]
      exact hG ⟨by simpa using hw, by simp⟩
    · rw [Psi_band hreg.1 hτ' hj hreg.2]
      obtain ⟨hy1, hy2⟩ := yPL_band_bounds hreg.1 hτ' hj hreg.2
      have hXlt : B.Xh τ' (B.pt u) j < B.Xh τ' (B.pt u) (j + 1) := by
        have := Xh_strictMono (B := B) hp htop (Nat.lt_succ_self j) hj
        rwa [Xh_trans htop subset_rfl (by omega : j < B.rr τ'.1), Xh_trans htop subset_rfl hj,
          rest_self (B := B) τ'.2 (by omega), rest_self (B := B) τ'.2 hj] at *
      rw [F_eq_secVal τ'.2 hmem, F_eq_secVal τ'.2 hmem]
      simp only [lerpG, ite_eq_left hXlt]
      set s := B.g (L.beta (B.pt u))
      have hnum := B.num τ'.1 τ'.2
      have hsv : secVal B.G s j < secVal B.G s (j + 1) :=
        secVal_strictMono _ _ (Nat.lt_succ_self j) (by rw [hnum s hw]; exact hj)
      have hmemv := lerp_mem (u := secVal B.G s j) (v := secVal B.G s (j + 1)) hXlt hsv.le ⟨hy1, hy2⟩
      set c := lerp (B.Xh τ' (B.pt u) j) (B.Xh τ' (B.pt u) (j + 1)) (secVal B.G s j)
        (secVal B.G s (j + 1)) (B.yPL u)
      rcases eq_or_lt_of_le hmemv.1 with h1 | h1
      · rw [← h1]
        exact hKc.closure_subset_iff.2 hBd (graph_mem_closure_band hj hnum hw j (Or.inl rfl))
      · rcases eq_or_lt_of_le hmemv.2 with h2 | h2
        · rw [h2]
          exact hKc.closure_subset_iff.2 hBd (graph_mem_closure_band hj hnum hw (j + 1) (Or.inr rfl))
        · exact hBd ⟨by simpa using hw, Or.inr (by simpa using h1), Or.inr (by simpa using h2)⟩
  -- pass to the limit
  have hcont := continuousOn_Psi_region (B := B) (K := K) ⟨Φ, hΦ, τ', hτ', hcase⟩
  have hlim : Tendsto (fun a : ℝ => (1 - a) • t + a • e) (𝓝[>] 0) (𝓝 t) := by
    have : Continuous fun a : ℝ => (1 - a) • t + a • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun a : ℝ => B.Psi ((1 - a) • t + a • e)) (𝓝[>] 0) (𝓝 (B.Psi t)) := by
    refine ((hcont t ⟨ht, hsub⟩).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with a ha
    exact (hmix a ha.1 ha.2.le).1
  exact hKc.mem_of_tendsto hlim' (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with a ha
    exact hgood a ha.1 ha.2.le)

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
