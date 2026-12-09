module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.BarycentricSubdivision
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.DerivativeClosure
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.SectionExtension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.LocallyConstant.Basic
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.SectionExtensionRoot

@[expose] public section

/-!
# Base data for the lifting step

A triangulated base: a complex `L`, a continuous injective map `g` of its realization into `ℝⁿ`,
every open simplex mapped into a CAD cell over which a quasi-monic `G` with simple root witnesses
is delineable with a constant number `rr σ` of sections.

* `F σ j`: the `j`-th section over the open simplex `σ`, continuously extended to the closed
  simplex (`continuousOn_F`), with root values (`isRoot_F`);
* `rest σ ρ j`: for a face `ρ ⊆ σ`, the `σ`-section `j` restricts on the closed simplex `ρ` to the
  `ρ`-section `rest σ ρ j` (`rest_spec`); restriction is the identity on `σ`, transitive,
  monotone, and — by the absence of extra sections — surjective (`rest_surj`).
-/

noncomputable section

open MvPolynomial Polynomial Topology Set Filter Metric

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace OSC

variable (L : OSC)

lemma bary_mem_openSimplex {σ : Finset L.V} (hσ : σ ∈ L.faces) : L.bary σ ∈ L.openSimplex σ := by
  have hne := L.ne σ hσ
  refine ⟨⟨fun v => L.bary_nonneg σ v, L.sum_bary hne, ?_⟩, ?_⟩
  · convert hσ using 1
    ext v; rw [mem_supp]; simp only [bary]; split_ifs with h <;> simp [h, (Finset.card_pos.2 hne).ne']
  · ext v; rw [mem_supp]; simp only [bary]; split_ifs with h <;> simp [h, (Finset.card_pos.2 hne).ne']

lemma openSimplex_subset_closedSimp (σ : Finset L.V) : L.openSimplex σ ⊆ L.closedSimp σ := by
  rintro t ⟨⟨h0, h1, -⟩, hs⟩
  refine ⟨h0, h1, fun v hv => ?_⟩
  by_contra h
  exact hv (hs ▸ (L.mem_supp).2 h)

lemma closedSimp_subset_real {σ : Finset L.V} (hσ : σ ∈ L.faces) : L.closedSimp σ ⊆ L.real := by
  rw [real_eq_iUnion]; exact fun t ht => mem_biUnion hσ ht

lemma closedSimp_mono {ρ σ : Finset L.V} (h : ρ ⊆ σ) : L.closedSimp ρ ⊆ L.closedSimp σ :=
  fun t ⟨h0, h1, hz⟩ => ⟨h0, h1, fun v hv => hz v fun hvρ => hv (h hvρ)⟩

lemma isClosed_closedSimp (σ : Finset L.V) : IsClosed (L.closedSimp σ) :=
  (L.isCompact_closedSimp σ).isClosed

/-- The segment from a point of the closed simplex towards the barycentre lies in the open
simplex (except its far end). -/
lemma mix_mem_openSimplex {σ : Finset L.V} (hσ : σ ∈ L.faces) {t : L.V → ℝ}
    (ht : t ∈ L.closedSimp σ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 - a) • t + a • L.bary σ ∈ L.openSimplex σ := by
  have hb := L.bary_mem_openSimplex hσ
  have hval : ∀ v, ((1 - a) • t + a • L.bary σ) v = (1 - a) * t v + a * L.bary σ v := by
    intro v; simp
  have hsupp : L.supp ((1 - a) • t + a • L.bary σ) = σ := by
    ext v
    rw [mem_supp, hval]
    constructor
    · intro h; by_contra hv
      apply h
      have := ht.2.2 v hv
      simp [this, bary, hv]
    · intro hv
      have h1 : 0 < a * L.bary σ v := mul_pos ha0 (L.bary_pos hv)
      have h2 : 0 ≤ (1 - a) * t v := mul_nonneg (by linarith) (ht.1 v)
      linarith
  have hnn : ∀ v, 0 ≤ ((1 - a) • t + a • L.bary σ) v := fun v => by
    rw [hval]
    exact add_nonneg (mul_nonneg (by linarith) (ht.1 v)) (mul_nonneg ha0.le (L.bary_nonneg σ v))
  refine ⟨⟨hnn, ?_, by rw [hsupp]; exact hσ⟩, hsupp⟩
  simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum, ht.2.1, L.sum_bary (L.ne σ hσ)]
  ring

lemma closure_openSimplex {σ : Finset L.V} (hσ : σ ∈ L.faces) :
    closure (L.openSimplex σ) = L.closedSimp σ := by
  apply le_antisymm
  · exact closure_minimal (L.openSimplex_subset_closedSimp σ) (L.isClosed_closedSimp σ)
  · intro t ht
    have hlim : Tendsto (fun a : ℝ => (1 - a) • t + a • L.bary σ) (𝓝[>] 0) (𝓝 t) := by
      have : Continuous fun a : ℝ => (1 - a) • t + a • L.bary σ := by fun_prop
      have h := this.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with a ha
    exact L.mix_mem_openSimplex hσ ht ha.1 ha.2.le

lemma convex_openSimplex (σ : Finset L.V) : Convex ℝ (L.openSimplex σ) := by
  intro t ⟨⟨h0, h1, hf⟩, hs⟩ u ⟨⟨k0, k1, kf⟩, ks⟩ a b ha hb hab
  have hval : ∀ v, (a • t + b • u) v = a * t v + b * u v := fun v => by simp
  have hsupp : L.supp (a • t + b • u) = σ := by
    ext v
    rw [mem_supp, hval]
    constructor
    · intro hv; by_contra hvσ
      have ht0 : t v = 0 := by by_contra h; exact hvσ (hs ▸ (L.mem_supp).2 h)
      have hu0 : u v = 0 := by by_contra h; exact hvσ (ks ▸ (L.mem_supp).2 h)
      exact hv (by simp [ht0, hu0])
    · intro hv
      have htv : 0 < t v := lt_of_le_of_ne (h0 v) (Ne.symm ((L.mem_supp).1 (hs ▸ hv)))
      have huv : 0 < u v := lt_of_le_of_ne (k0 v) (Ne.symm ((L.mem_supp).1 (ks ▸ hv)))
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simp; exact huv.ne'
      · exact (add_pos_of_pos_of_nonneg (mul_pos ha' htv) (mul_nonneg hb huv.le)).ne'
  refine ⟨⟨fun v => by rw [hval]; exact add_nonneg (mul_nonneg ha (h0 v)) (mul_nonneg hb (k0 v)),
    ?_, by rw [hsupp]; exact hs ▸ hf⟩, hsupp⟩
  simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum, h1, k1, mul_one, hab]

lemma locPreconn_openSimplex (σ : Finset L.V) : LocPreconn (L.openSimplex σ) := by
  intro q _ U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ball q ε, ball_mem_nhds q hε, hball, ?_⟩
  exact ((convex_ball q ε).inter (L.convex_openSimplex σ)).isPreconnected

end OSC

/-- **Base data** for the lifting step. -/
structure BaseData (L : OSC) (n : ℕ) where
  g : (L.V → ℝ) → (Fin n → ℝ)
  gcont : ContinuousOn g L.real
  ginj : Set.InjOn g L.real
  G : MvPolynomial (Fin (n + 1)) ℝ
  hG : QuasiMonic G
  hSW : SimpleWit G
  cell : Finset L.V → Set (Fin n → ℝ)
  delin : ∀ σ ∈ L.faces, Delin G (cell σ)
  rr : Finset L.V → ℕ
  num : ∀ σ ∈ L.faces, ∀ s ∈ cell σ, secNum G s = rr σ
  compat : ∀ σ ∈ L.faces, ∀ x ∈ L.openSimplex σ, g x ∈ cell σ

namespace BaseData

variable {L : OSC} {n : ℕ} (B : BaseData L n)

/-- The `j`-th section over the open simplex `σ`, extended to the closed simplex. -/
def F (σ : Finset L.V) (j : ℕ) : (L.V → ℝ) → ℝ := secExt (L.openSimplex σ) B.g B.G j

variable {B}

lemma gcont_closed {σ : Finset L.V} (hσ : σ ∈ L.faces) :
    ContinuousOn B.g (closure (L.openSimplex σ)) := by
  rw [L.closure_openSimplex hσ]; exact B.gcont.mono (L.closedSimp_subset_real hσ)

lemma numA {σ : Finset L.V} (hσ : σ ∈ L.faces) :
    ∀ x ∈ L.openSimplex σ, secNum B.G (B.g x) = B.rr σ := fun x hx =>
  B.num σ hσ _ (B.compat σ hσ x hx)

lemma continuousOn_F {σ : Finset L.V} (hσ : σ ∈ L.faces) {j : ℕ} (hj : j < B.rr σ) :
    ContinuousOn (B.F σ j) (L.closedSimp σ) := by
  rw [← L.closure_openSimplex hσ]
  exact continuousOn_secExt (gcont_closed hσ) B.hG (B.delin σ hσ) (B.compat σ hσ)
    (L.locPreconn_openSimplex σ) fun x hx => by rw [numA hσ x hx]; exact hj

lemma F_eq_secVal {σ : Finset L.V} (hσ : σ ∈ L.faces) {j : ℕ} {x : L.V → ℝ}
    (hx : x ∈ L.openSimplex σ) : B.F σ j x = secVal B.G (B.g x) j :=
  secExt_eq (gcont_closed hσ) (B.delin σ hσ) (B.compat σ hσ) hx

lemma isRoot_F {σ : Finset L.V} (hσ : σ ∈ L.faces) {j : ℕ} (hj : j < B.rr σ) {x : L.V → ℝ}
    (hx : x ∈ L.closedSimp σ) : (fiber B.G (B.g x)).IsRoot (B.F σ j x) := by
  rw [← L.closure_openSimplex hσ] at hx
  exact isRoot_secExt (gcont_closed hσ) B.hG (B.delin σ hσ) (B.compat σ hσ)
    (L.locPreconn_openSimplex σ) (fun x hx => by rw [numA hσ x hx]; exact hj) hx

/-- **Restriction of sections to faces.** -/
theorem exists_rest {σ ρ : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hρσ : ρ ⊆ σ)
    {j : ℕ} (hj : j < B.rr σ) :
    ∃ i < B.rr ρ, ∀ x ∈ L.closedSimp ρ, B.F σ j x = B.F ρ i x := by
  classical
  have hsub : L.closedSimp ρ ⊆ L.closedSimp σ := L.closedSimp_mono hρσ
  have hFσ := continuousOn_F (B := B) hσ hj
  -- at each point of the open simplex `ρ`, the value is a `ρ`-section
  have hpt : ∀ x ∈ L.openSimplex ρ, ∃ i < B.rr ρ, B.F σ j x = B.F ρ i x := by
    intro x hx
    have hroot := isRoot_F (B := B) hσ hj (hsub (L.openSimplex_subset_closedSimp ρ hx))
    obtain ⟨i, hi, hiv⟩ := exists_secVal_of_isRoot B.G (B.g x) (B.hG.fiber_ne_zero _) hroot
    rw [numA hρ x hx] at hi
    exact ⟨i, hi, by rw [F_eq_secVal hρ hx, hiv]⟩
  -- the index is locally constant on the open simplex
  obtain ⟨i₀, hi₀, h₀⟩ := hpt _ (L.bary_mem_openSimplex hρ)
  have hopen : ∀ i < B.rr ρ, ∀ x₀ ∈ L.openSimplex ρ, B.F σ j x₀ = B.F ρ i x₀ →
      ∀ᶠ x in 𝓝[L.openSimplex ρ] x₀, B.F σ j x = B.F ρ i x := by
    intro i hi x₀ hx₀ he
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_le ((Finset.range (B.rr ρ)).filter (· ≠ i))
      (fun k => |B.F ρ k x₀ - B.F ρ i x₀|) (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine abs_pos.2 (sub_ne_zero.2 ?_)
        rw [F_eq_secVal hρ hx₀, F_eq_secVal hρ hx₀]
        rcases lt_trichotomy k i with h | h | h
        · exact (secVal_strictMono _ _ h (by rw [numA hρ x₀ hx₀]; exact hi)).ne
        · exact absurd h hk.2
        · exact (secVal_strictMono _ _ h (by rw [numA hρ x₀ hx₀]; exact hk.1)).ne')
    have hcρ : ∀ k < B.rr ρ, ContinuousWithinAt (B.F ρ k) (L.openSimplex ρ) x₀ := fun k hk =>
      ((continuousOn_F (B := B) hρ hk).mono (L.openSimplex_subset_closedSimp ρ)) x₀ hx₀
    have hcσ : ContinuousWithinAt (B.F σ j) (L.openSimplex ρ) x₀ :=
      (hFσ.mono ((L.openSimplex_subset_closedSimp ρ).trans hsub)) x₀ hx₀
    have hev : ∀ᶠ x in 𝓝[L.openSimplex ρ] x₀, |B.F σ j x - B.F σ j x₀| < δ / 3 ∧
        ∀ k ∈ Finset.range (B.rr ρ), |B.F ρ k x - B.F ρ k x₀| < δ / 3 := by
      refine Eventually.and ?_ ?_
      · have := hcσ.tendsto; rw [Metric.tendsto_nhds] at this
        filter_upwards [this (δ / 3) (by positivity)] with x hx; rwa [Real.dist_eq] at hx
      · rw [eventually_all_finset]
        intro k hk
        have := (hcρ k (Finset.mem_range.1 hk)).tendsto; rw [Metric.tendsto_nhds] at this
        filter_upwards [this (δ / 3) (by positivity)] with x hx; rwa [Real.dist_eq] at hx
    filter_upwards [hev, self_mem_nhdsWithin] with x ⟨h1, h2⟩ hx
    obtain ⟨k, hk, hkv⟩ := hpt x hx
    by_cases hki : k = i
    · rw [hkv, hki]
    · exfalso
      have hs := hsep k (by simp [hk, hki])
      have h3 := h2 k (Finset.mem_range.2 hk)
      rw [← hkv] at h3
      rw [he] at h1
      have := abs_sub_le (B.F ρ k x₀) (B.F σ j x) (B.F ρ i x₀)
      rw [abs_sub_comm (B.F ρ k x₀) (B.F σ j x)] at this
      linarith
  haveI : PreconnectedSpace (L.openSimplex ρ) :=
    Subtype.preconnectedSpace (L.convex_openSimplex ρ).isPreconnected
  have hlc : IsLocallyConstant fun x : L.openSimplex ρ => B.F σ j x.1 = B.F ρ i₀ x.1 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    by_cases ha : B.F σ j a.1 = B.F ρ i₀ a.1
    · refine (eventually_nhds_subtype_iff _ a (fun y => (B.F σ j y = B.F ρ i₀ y) =
        (B.F σ j a.1 = B.F ρ i₀ a.1))).2 ?_
      filter_upwards [hopen i₀ hi₀ a.1 a.2 ha] with b hb
      simp [hb, ha]
    · have hc : ContinuousAt (fun b : L.openSimplex ρ => B.F σ j b.1 - B.F ρ i₀ b.1) a := by
        have h1 := (continuousOn_iff_continuous_domRestrict.1 (hFσ.mono
          ((L.openSimplex_subset_closedSimp ρ).trans hsub))).continuousAt (x := a)
        have h2 := (continuousOn_iff_continuous_domRestrict.1 ((continuousOn_F (B := B) hρ hi₀).mono
          (L.openSimplex_subset_closedSimp ρ))).continuousAt (x := a)
        exact h1.sub h2
      filter_upwards [hc.eventually_ne (sub_ne_zero.2 ha)] with b hb
      simp [sub_ne_zero.1 hb, ha]
  have hall : ∀ x ∈ L.openSimplex ρ, B.F σ j x = B.F ρ i₀ x := by
    intro x hx
    have := hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨_, L.bary_mem_openSimplex hρ⟩
    rw [this]; exact h₀
  refine ⟨i₀, hi₀, ?_⟩
  have := Set.EqOn.of_subset_closure (s := L.openSimplex ρ) (t := L.closedSimp ρ) hall
    (hFσ.mono hsub) (continuousOn_F (B := B) hρ hi₀) (L.openSimplex_subset_closedSimp ρ)
    (by rw [L.closure_openSimplex hρ])
  exact fun x hx => this hx

variable (B) in
/-- The restriction index of `σ`-section `j` to the face `ρ`. -/
def rest (σ ρ : Finset L.V) (j : ℕ) : ℕ := by
  classical
  exact if h : σ ∈ L.faces ∧ ρ ∈ L.faces ∧ ρ ⊆ σ ∧ j < B.rr σ then
    (exists_rest (B := B) h.1 h.2.1 h.2.2.1 h.2.2.2).choose else 0

lemma rest_spec {σ ρ : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hρσ : ρ ⊆ σ)
    {j : ℕ} (hj : j < B.rr σ) :
    B.rest σ ρ j < B.rr ρ ∧ ∀ x ∈ L.closedSimp ρ, B.F σ j x = B.F ρ (B.rest σ ρ j) x := by
  classical
  have h : σ ∈ L.faces ∧ ρ ∈ L.faces ∧ ρ ⊆ σ ∧ j < B.rr σ := ⟨hσ, hρ, hρσ, hj⟩
  simp only [rest, dite_eq_left h]
  exact (exists_rest (B := B) h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec

/-- Section indices over a face are determined by one value. -/
lemma idx_unique {ρ : Finset L.V} (hρ : ρ ∈ L.faces) {i i' : ℕ} (hi : i < B.rr ρ) (hi' : i' < B.rr ρ)
    {x : L.V → ℝ} (hx : x ∈ L.openSimplex ρ) (h : B.F ρ i x = B.F ρ i' x) : i = i' := by
  rw [F_eq_secVal hρ hx, F_eq_secVal hρ hx] at h
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (secVal_strictMono _ _ hlt (by rw [numA hρ x hx]; exact hi')).ne
  · exact heq
  · exact absurd h (secVal_strictMono _ _ hgt (by rw [numA hρ x hx]; exact hi)).ne'

lemma rest_self {σ : Finset L.V} (hσ : σ ∈ L.faces) {j : ℕ} (hj : j < B.rr σ) :
    B.rest σ σ j = j := by
  obtain ⟨h1, h2⟩ := rest_spec (B := B) hσ hσ subset_rfl hj
  have hb := L.bary_mem_openSimplex hσ
  exact (idx_unique hσ hj h1 hb (h2 _ (L.openSimplex_subset_closedSimp σ hb))).symm

lemma rest_trans {σ ρ π : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hπ : π ∈ L.faces)
    (hρσ : ρ ⊆ σ) (hπρ : π ⊆ ρ) {j : ℕ} (hj : j < B.rr σ) :
    B.rest ρ π (B.rest σ ρ j) = B.rest σ π j := by
  obtain ⟨h1, h2⟩ := rest_spec (B := B) hσ hρ hρσ hj
  obtain ⟨k1, k2⟩ := rest_spec (B := B) hρ hπ hπρ h1
  obtain ⟨l1, l2⟩ := rest_spec (B := B) hσ hπ (hπρ.trans hρσ) hj
  have hb := L.bary_mem_openSimplex hπ
  have hbc := L.openSimplex_subset_closedSimp π hb
  refine idx_unique hπ k1 l1 hb ?_
  rw [← k2 _ hbc, ← h2 _ (L.closedSimp_mono hπρ hbc), l2 _ hbc]

/-- Sections stay weakly ordered on the closed simplex. -/
lemma F_mono {σ : Finset L.V} (hσ : σ ∈ L.faces) {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < B.rr σ)
    {x : L.V → ℝ} (hx : x ∈ L.closedSimp σ) : B.F σ j x ≤ B.F σ j' x := by
  have hj : j < B.rr σ := lt_of_le_of_lt hjj hj'
  have hf : ContinuousOn (fun x => B.F σ j' x - B.F σ j x) (L.closedSimp σ) :=
    (continuousOn_F (B := B) hσ hj').sub (continuousOn_F (B := B) hσ hj)
  have hS : IsClosed (L.closedSimp σ ∩ (fun x => B.F σ j' x - B.F σ j x) ⁻¹' Ici 0) :=
    hf.preimage_isClosed_of_isClosed (L.isClosed_closedSimp σ) isClosed_Ici
  have hsub : L.openSimplex σ ⊆ L.closedSimp σ ∩ (fun x => B.F σ j' x - B.F σ j x) ⁻¹' Ici 0 := by
    intro y hy
    refine ⟨L.openSimplex_subset_closedSimp σ hy, ?_⟩
    simp only [mem_preimage, mem_Ici, sub_nonneg]
    rw [F_eq_secVal hσ hy, F_eq_secVal hσ hy]
    rcases eq_or_lt_of_le hjj with rfl | hlt
    · exact le_rfl
    · exact (secVal_strictMono _ _ hlt (by rw [numA hσ y hy]; exact hj')).le
  have hx' : x ∈ closure (L.openSimplex σ) := by rw [L.closure_openSimplex hσ]; exact hx
  have := closure_minimal hsub hS hx'
  simpa [sub_nonneg] using this.2

lemma rest_mono {σ ρ : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hρσ : ρ ⊆ σ)
    {j j' : ℕ} (hjj : j ≤ j') (hj' : j' < B.rr σ) : B.rest σ ρ j ≤ B.rest σ ρ j' := by
  have hj : j < B.rr σ := lt_of_le_of_lt hjj hj'
  obtain ⟨h1, h2⟩ := rest_spec (B := B) hσ hρ hρσ hj
  obtain ⟨k1, k2⟩ := rest_spec (B := B) hσ hρ hρσ hj'
  have hb := L.bary_mem_openSimplex hρ
  have hbc := L.openSimplex_subset_closedSimp ρ hb
  have hle := F_mono (B := B) hσ hjj hj' (L.closedSimp_mono hρσ hbc)
  rw [h2 _ hbc, k2 _ hbc, F_eq_secVal hρ hb, F_eq_secVal hρ hb] at hle
  by_contra hlt
  push Not at hlt
  have := secVal_strictMono _ _ hlt (by rw [numA hρ _ hb]; exact h1)
  linarith

/-- **No extra sections**: restriction to a face is surjective. -/
lemma rest_surj {σ ρ : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hρσ : ρ ⊆ σ)
    {i : ℕ} (hi : i < B.rr ρ) : ∃ j < B.rr σ, B.rest σ ρ j = i := by
  have hb := L.bary_mem_openSimplex hρ
  have hbc := L.openSimplex_subset_closedSimp ρ hb
  have hq : L.bary ρ ∈ closure (L.openSimplex σ) := by
    rw [L.closure_openSimplex hσ]; exact L.closedSimp_mono hρσ hbc
  have hroot : (fiber B.G (B.g (L.bary ρ))).IsRoot (B.F ρ i (L.bary ρ)) := by
    rw [F_eq_secVal hρ hb]
    exact secVal_isRoot _ _ (B.hG.fiber_ne_zero _) (by rw [numA hρ _ hb]; exact hi)
  obtain ⟨j, hj, hjv⟩ := exists_secExt_eq_root (gcont_closed hσ) B.hG B.hSW (B.delin σ hσ)
    (B.compat σ hσ) (L.locPreconn_openSimplex σ) (numA hσ) hq hroot
  obtain ⟨h1, h2⟩ := rest_spec (B := B) hσ hρ hρσ hj
  refine ⟨j, hj, idx_unique hρ h1 hi hb ?_⟩
  rw [← h2 _ hbc]; exact hjv

/-- Restriction never skips a section. -/
lemma rest_noskip {σ ρ : Finset L.V} (hσ : σ ∈ L.faces) (hρ : ρ ∈ L.faces) (hρσ : ρ ⊆ σ)
    {j : ℕ} (hj : j + 1 < B.rr σ) : B.rest σ ρ (j + 1) ≤ B.rest σ ρ j + 1 := by
  by_contra hcon
  push Not at hcon
  have hi : B.rest σ ρ j + 1 < B.rr ρ :=
    lt_trans hcon (rest_spec (B := B) hσ hρ hρσ hj).1
  obtain ⟨j'', hj'', hv⟩ := rest_surj (B := B) hσ hρ hρσ hi
  rcases le_or_gt j'' j with h | h
  · have := rest_mono (B := B) hσ hρ hρσ h (by omega); omega
  · have := rest_mono (B := B) hσ hρ hρσ (show j + 1 ≤ j'' by omega) hj''; omega

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
