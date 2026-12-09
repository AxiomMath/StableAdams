module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.LiftedRealizationFormula
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Continuity of the realization map

* `continuousOn_lerpG`: guarded interpolation is continuous where the interpolated height stays
  between the endpoints and degenerate intervals have equal values;
* `fullness`: on a staircase region, equal PL heights of the two bounding sections force equal
  actual values (coincidence at the top of the base support);
* `continuousOn_Psi`: the realization map is continuous on the lifted realization, by pasting
  over the finitely many closed generating regions.
-/

noncomputable section

open Set Finset Filter Topology Metric

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

lemma lerp_sub (a b u v y : ℝ) : lerp a b u v y - u = (y - a) / (b - a) * (v - u) := by
  simp [lerp]

/-- **Continuity of guarded interpolation.** -/
lemma continuousOn_lerpG {α : Type*} [TopologicalSpace α] {S : Set α} {a b u v y : α → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hy : ContinuousOn y S) (hab : ∀ x ∈ S, a x ≤ y x ∧ y x ≤ b x)
    (hcoll : ∀ x ∈ S, a x = b x → u x = v x) :
    ContinuousOn (fun x => lerpG (a x) (b x) (u x) (v x) (y x)) S := by
  intro x₀ hx₀
  by_cases hlt : a x₀ < b x₀
  · have hev : ∀ᶠ x in 𝓝[S] x₀, a x < b x :=
      (ha x₀ hx₀).eventually_lt (hb x₀ hx₀) hlt
    have hcont : ContinuousWithinAt (fun x => lerp (a x) (b x) (u x) (v x) (y x)) S x₀ := by
      simp only [lerp]
      exact (hu x₀ hx₀).add ((((hy x₀ hx₀).sub (ha x₀ hx₀)).div ((hb x₀ hx₀).sub (ha x₀ hx₀))
        (sub_ne_zero.2 hlt.ne')).mul ((hv x₀ hx₀).sub (hu x₀ hx₀)))
    refine hcont.congr_of_eventuallyEq ?_ (by simp [lerpG, hlt])
    filter_upwards [hev] with x hx
    simp [lerpG, hx]
  · have heq : a x₀ = b x₀ := le_antisymm ((hab x₀ hx₀).1.trans (hab x₀ hx₀).2) (not_lt.1 hlt)
    have huv := hcoll x₀ hx₀ heq
    have hval : lerpG (a x₀) (b x₀) (u x₀) (v x₀) (y x₀) = u x₀ := by simp [lerpG, hlt]
    rw [ContinuousWithinAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ x ∈ S, ‖lerpG (a x) (b x) (u x) (v x) (y x) - u x₀‖ ≤
        |u x - u x₀| + |v x - u x| := by
      intro x hx
      simp only [lerpG, Real.norm_eq_abs]
      split_ifs with h
      · rw [show lerp (a x) (b x) (u x) (v x) (y x) - u x₀ =
          (lerp (a x) (b x) (u x) (v x) (y x) - u x) + (u x - u x₀) by ring, lerp_sub]
        have hθ0 : 0 ≤ (y x - a x) / (b x - a x) := div_nonneg (by linarith [(hab x hx).1])
          (by linarith)
        have hθ1 : (y x - a x) / (b x - a x) ≤ 1 := (div_le_one (by linarith)).2
          (by linarith [(hab x hx).2])
        calc |(y x - a x) / (b x - a x) * (v x - u x) + (u x - u x₀)|
            ≤ |(y x - a x) / (b x - a x) * (v x - u x)| + |u x - u x₀| := abs_add_le _ _
          _ = (y x - a x) / (b x - a x) * |v x - u x| + |u x - u x₀| := by
              rw [abs_mul, abs_of_nonneg hθ0]
          _ ≤ 1 * |v x - u x| + |u x - u x₀| := by gcongr
          _ = |u x - u x₀| + |v x - u x| := by ring
      · linarith [abs_nonneg (v x - u x)]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall hbound) ?_
    have h1 : Tendsto (fun x => |u x - u x₀|) (𝓝[S] x₀) (𝓝 0) := by
      have := ((hu x₀ hx₀).tendsto.sub_const (u x₀)).abs
      simpa using this
    have h2 : Tendsto (fun x => |v x - u x|) (𝓝[S] x₀) (𝓝 0) := by
      have := ((hv x₀ hx₀).tendsto.sub (hu x₀ hx₀).tendsto).abs
      simpa [huv] using this
    simpa using h1.add h2

namespace BaseData

variable {L : OSC} {n : ℕ} {B : BaseData L n} {K : Set (Fin (n + 1) → ℝ)}

variable (B K) in
/-- The closed region of a generating simplex. -/
def region (S : Finset B.LV) : Set (B.LV → ℝ) :=
  {t | t ∈ (B.lift K).real ∧ (B.lift K).supp t ⊆ S}

lemma isClosed_region (S : Finset B.LV) : IsClosed (region B K S) := by
  have : region B K S = (B.lift K).real ∩ {t | ∀ v, v ∉ S → t v = 0} := by
    ext t
    simp only [region, mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · by_contra hne; exact hv (h ((OSC.mem_supp _).2 hne))
    · by_contra hvS; exact ((OSC.mem_supp _).1 hv) (h v hvS)
  rw [this]
  refine (B.lift K).isCompact_real.isClosed.inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const

lemma continuous_pt : Continuous (B.pt : (B.LV → ℝ) → (L.Fc → ℝ)) :=
  continuous_pi fun b => continuous_finsetSum _ fun m _ => continuous_apply _

lemma continuous_yPL : Continuous (B.yPL : (B.LV → ℝ) → ℝ) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const

lemma continuous_Xh (τ : L.Fc) (j : ℕ) : Continuous fun t : B.LV → ℝ => B.Xh τ (B.pt t) j :=
  continuous_finsetSum _ fun b _ => ((continuous_apply b).comp continuous_pt).mul continuous_const

lemma suppΦ_of_region {S : Finset B.LV} {Φ : Finset L.Fc} (hS : ∀ v ∈ S, v.1 ∈ Φ)
    {t : B.LV → ℝ} (ht : t ∈ region B K S) : L.sd.supp (B.pt t) ⊆ Φ := by
  rw [supp_pt ht.1.1]
  intro b hb
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
  exact hS v (ht.2 hv)

/-- Base points of a region lie in the closed simplex of the top. -/
lemma beta_mem_of_region {S : Finset B.LV} {Φ : Finset L.Fc} {τ' : L.Fc} (hτ' : IsTop Φ τ')
    (hS : ∀ v ∈ S, v.1 ∈ Φ) {t : B.LV → ℝ} (ht : t ∈ region B K S) :
    L.beta (B.pt t) ∈ L.closedSimp τ'.1 := by
  have hp := pt_mem ht.1
  obtain ⟨τ, hτ⟩ := exists_top hp
  exact beta_mem_closedSimp hp hτ (hτ'.2 τ (suppΦ_of_region hS ht hτ.1))

lemma continuousOn_F_beta {S : Finset B.LV} {Φ : Finset L.Fc} {τ' : L.Fc} (hτ' : IsTop Φ τ')
    (hS : ∀ v ∈ S, v.1 ∈ Φ) {j : ℕ} (hj : j < B.rr τ'.1) :
    ContinuousOn (fun t => B.F τ'.1 j (L.beta (B.pt t))) (region B K S) :=
  (continuousOn_F (B := B) τ'.2 hj).comp (L.continuous_beta.comp continuous_pt).continuousOn
    fun t ht => beta_mem_of_region hτ' hS ht

lemma continuousOn_g_beta {S : Finset B.LV} :
    ContinuousOn (fun t => B.g (L.beta (B.pt t))) (region B K S) :=
  B.gcont.comp (L.continuous_beta.comp continuous_pt).continuousOn
    fun t ht => L.beta_mem (pt_mem ht.1)

/-- **Fullness**: coinciding PL heights force coinciding sections. -/
lemma fullness {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) {Φ : Finset L.Fc} {τ' : L.Fc}
    (hτ' : IsTop Φ τ') (hsupp : L.sd.supp (B.pt t) ⊆ Φ) {j : ℕ} (hj : j + 1 < B.rr τ'.1)
    (heq : B.Xh τ' (B.pt t) j = B.Xh τ' (B.pt t) (j + 1)) :
    B.F τ'.1 j (L.beta (B.pt t)) = B.F τ'.1 (j + 1) (L.beta (B.pt t)) := by
  classical
  have hp := pt_mem ht
  obtain ⟨τ, hτ⟩ := exists_top hp
  have hττ : τ.1 ⊆ τ'.1 := hτ'.2 τ (hsupp hτ.1)
  have hj0 : j < B.rr τ'.1 := by omega
  -- every term of the difference is nonnegative, so the top term vanishes
  have hterm : ∀ b ∈ L.sd.supp (B.pt t), 0 ≤ B.pt t b *
      (B.F b.1 (B.rest τ'.1 b.1 (j + 1)) (L.bary b.1) - B.F b.1 (B.rest τ'.1 b.1 j) (L.bary b.1)) := by
    intro b hb
    have hbτ := hτ'.2 b (hsupp hb)
    refine mul_nonneg (hp.1 b) (sub_nonneg.2 (Yv_mono b ?_ (rest_spec (B := B) τ'.2 b.2 hbτ hj).1))
    exact rest_mono (B := B) τ'.2 b.2 hbτ (Nat.le_succ j) hj
  have hsum : ∑ b ∈ L.sd.supp (B.pt t), B.pt t b *
      (B.F b.1 (B.rest τ'.1 b.1 (j + 1)) (L.bary b.1) - B.F b.1 (B.rest τ'.1 b.1 j) (L.bary b.1)) = 0 := by
    have : B.Xh τ' (B.pt t) (j + 1) - B.Xh τ' (B.pt t) j = ∑ b ∈ L.sd.supp (B.pt t), B.pt t b *
        (B.F b.1 (B.rest τ'.1 b.1 (j + 1)) (L.bary b.1) - B.F b.1 (B.rest τ'.1 b.1 j) (L.bary b.1)) := by
      simp only [Xh, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [← Finset.sum_subset (Finset.subset_univ (L.sd.supp (B.pt t)))]
      intro b _ hb
      have : B.pt t b = 0 := by by_contra h; exact hb ((L.sd.mem_supp).2 h)
      simp [this]
    rw [← this, heq, sub_self]
  have hτterm := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum τ hτ.1
  have hpτ : B.pt t τ ≠ 0 := (L.sd.mem_supp).1 hτ.1
  have hY : B.F τ.1 (B.rest τ'.1 τ.1 (j + 1)) (L.bary τ.1) = B.F τ.1 (B.rest τ'.1 τ.1 j) (L.bary τ.1) := by
    have := (mul_eq_zero.1 hτterm).resolve_left hpτ
    linarith
  have hidx := Yv_inj τ (rest_spec (B := B) τ'.2 τ.2 hττ hj).1
    (rest_spec (B := B) τ'.2 τ.2 hττ hj0).1 hY
  have hmem := L.openSimplex_subset_closedSimp _ (beta_mem_openSimplex hp hτ)
  rw [(rest_spec (B := B) τ'.2 τ.2 hττ hj0).2 _ hmem, (rest_spec (B := B) τ'.2 τ.2 hττ hj).2 _ hmem,
    hidx]

/-- The generating simplices of the lifted complex. -/
def gens : Set (Finset B.LV) := {S | B.IsGen K S}

lemma gens_finite : (gens (B := B) (K := K)).Finite := Set.toFinite _

lemma real_subset_union_regions :
    (B.lift K).real ⊆ ⋃ S ∈ gens (B := B) (K := K), region B K S := by
  intro t ht
  obtain ⟨-, S₀, hS₀, hsub⟩ := ht.2.2
  exact mem_biUnion hS₀ ⟨ht, hsub⟩

/-- Continuity on one generating region. -/
lemma continuousOn_Psi_region {S : Finset B.LV} (hS : B.IsGen K S) :
    ContinuousOn B.Psi (region B K S) := by
  classical
  obtain ⟨Φ, hΦ, τ', hτ', hcase⟩ := hS
  have hcons : ∀ {f : (B.LV → ℝ) → ℝ}, ContinuousOn f (region B K S) →
      ContinuousOn (fun t => (Fin.cons (f t) (B.g (L.beta (B.pt t))) : Fin (n + 1) → ℝ))
        (region B K S) := fun hf => continuous_cons.comp_continuousOn (hf.prodMk continuousOn_g_beta)
  rcases hcase with ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, μ, -, rfl⟩
  · have hSΦ : ∀ v ∈ B.GS Φ τ' j, v.1 ∈ Φ := fun v hv => (Finset.mem_filter.1 hv).2.1
    refine (hcons (continuousOn_F_beta hτ' hSΦ hj)).congr fun t ht => ?_
    exact Psi_graph ht.1 hΦ hτ' hj ht.2
  · have hSΦ : ∀ v ∈ B.SS Φ τ' j μ, v.1 ∈ Φ := fun v hv => (Finset.mem_filter.1 hv).2.1
    refine (hcons (continuousOn_lerpG (continuous_Xh τ' j).continuousOn
      (continuous_Xh τ' (j + 1)).continuousOn (continuousOn_F_beta hτ' hSΦ (by omega))
      (continuousOn_F_beta hτ' hSΦ hj) continuous_yPL.continuousOn
      (fun t ht => yPL_band_bounds ht.1 hτ' hj ht.2)
      (fun t ht heq => fullness ht.1 hτ' (suppΦ_of_region hSΦ ht) hj heq))).congr fun t ht => ?_
    exact Psi_band ht.1 hτ' hj ht.2

/-- **The realization map is continuous on the lifted realization.** -/
theorem continuousOn_Psi : ContinuousOn B.Psi (B.lift K).real := by
  classical
  have hfin := gens_finite (B := B) (K := K)
  have key : ∀ s : Finset (Finset B.LV), (∀ S ∈ s, B.IsGen K S) →
      ContinuousOn B.Psi (⋃ S ∈ s, region B K S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      rw [Finset.set_biUnion_insert]
      exact (continuousOn_Psi_region (h a (Finset.mem_insert_self _ _))).union_of_isClosed
        (ih fun S hS => h S (Finset.mem_insert_of_mem hS)) (isClosed_region a)
        (isClosed_biUnion_finset fun S _ => isClosed_region S)
  have hT := key hfin.toFinset fun S hS => (Set.Finite.mem_toFinset hfin).1 hS
  refine hT.mono (real_subset_union_regions.trans ?_)
  intro t ht
  simp only [mem_iUnion] at ht ⊢
  obtain ⟨S, hS, htS⟩ := ht
  exact ⟨S, (Set.Finite.mem_toFinset hfin).2 hS, htS⟩

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
