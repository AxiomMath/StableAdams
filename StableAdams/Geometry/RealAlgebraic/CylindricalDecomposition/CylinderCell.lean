module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.FiberPolynomial
public import Mathlib.Basic.Sign.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Cylinder cells over a base cell

For a quasi-monic `G` delineable over a preconnected base set `C` with `r` sections:

* `graphCell G C j` (`j < r`) and `bandCell G C r j` (`j ≤ r`) cover the cylinder over `C`
  (`mem_cyl_cover`);
* every graph and band is preconnected (`isPreconnected_graphCell`, `isPreconnected_bandCell`);
* every factor `Q` of `G` that is itself delineable over `C` has constant sign on every graph and
  band (`signInv_graphCell`, `signInv_bandCell`).
-/

noncomputable section

open MvPolynomial Polynomial Topology Set Filter

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable {n : ℕ}

/-- Constant sign of a polynomial on a set. -/
def SignInv {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (S : Set (Fin m → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, SignType.sign (MvPolynomial.eval x P) = SignType.sign (MvPolynomial.eval y P)

/-- The `j`-th graph over `C`. -/
def graphCell (G : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) (j : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  {x | Fin.tail x ∈ C ∧ x 0 = secVal G (Fin.tail x) j}

/-- The `j`-th band over `C` (below section `j`, above section `j - 1`). -/
def bandCell (G : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) (r j : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  {x | Fin.tail x ∈ C ∧ (j = 0 ∨ secVal G (Fin.tail x) (j - 1) < x 0) ∧
    (j = r ∨ x 0 < secVal G (Fin.tail x) j)}

/-- The cells of the cylinder over `C`. -/
def cylCells (G : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) (r : ℕ) :
    Set (Set (Fin (n + 1) → ℝ)) :=
  {S | (∃ j < r, S = graphCell G C j) ∨ (∃ j ≤ r, S = bandCell G C r j)}

lemma cylCells_finite (G : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) (r : ℕ) :
    (cylCells G C r).Finite := by
  refine ((Set.finite_lt_nat r).image (graphCell G C)).union
    ((Set.finite_le_nat r).image (bandCell G C r)) |>.subset ?_
  rintro S (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact Or.inl ⟨j, hj, rfl⟩
  · exact Or.inr ⟨j, hj, rfl⟩

lemma continuous_cons : Continuous fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd

/-- A point not among strictly increasing values lies in a gap. -/
lemma exists_gap (a : ℕ → ℝ) (r : ℕ) (ha : ∀ i j, i < j → j < r → a i < a j) (y : ℝ)
    (hy : ∀ i < r, a i ≠ y) :
    ∃ j ≤ r, (j = 0 ∨ a (j - 1) < y) ∧ (j = r ∨ y < a j) := by
  classical
  by_cases h : ∃ i, i < r ∧ y < a i
  · set j := Nat.find h
    have hj := Nat.find_spec h
    refine ⟨j, hj.1.le, ?_, Or.inr hj.2⟩
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact Or.inl h0
    · right
      have hmin := Nat.find_min h (show j - 1 < j by omega)
      push Not at hmin
      have hle := hmin (by omega)
      exact lt_of_le_of_ne hle (hy _ (by omega))
  · push Not at h
    refine ⟨r, le_rfl, ?_, Or.inl rfl⟩
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_ne (h _ (by omega)) (hy _ (by omega)))

/-- **The graphs and bands cover the cylinder.** -/
theorem mem_cyl_cover (G : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) (r : ℕ)
    (hr : ∀ s ∈ C, secNum G s = r) {x : Fin (n + 1) → ℝ} (hx : Fin.tail x ∈ C) :
    ∃ S ∈ cylCells G C r, x ∈ S := by
  by_cases h : ∃ j < r, secVal G (Fin.tail x) j = x 0
  · obtain ⟨j, hj, he⟩ := h
    exact ⟨_, Or.inl ⟨j, hj, rfl⟩, hx, he.symm⟩
  · push Not at h
    obtain ⟨j, hj, h1, h2⟩ := exists_gap (secVal G (Fin.tail x)) r
      (fun i j hij hj => secVal_strictMono G _ hij (by rw [hr _ hx]; exact hj)) (x 0) h
    exact ⟨_, Or.inr ⟨j, hj, rfl⟩, hx, h1, h2⟩

/-! ## Preconnectedness -/

variable {G : MvPolynomial (Fin (n + 1)) ℝ} {C : Set (Fin n → ℝ)} {r : ℕ}

lemma isPreconnected_graphCell (hC : IsPreconnected C) (hD : Delin G C) (j : ℕ) :
    IsPreconnected (graphCell G C j) := by
  have himg : graphCell G C j = (fun s => (Fin.cons (secVal G s j) s : Fin (n + 1) → ℝ)) '' C := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨Fin.tail x, hx, ?_⟩
      show Fin.cons (secVal G (Fin.tail x) j) (Fin.tail x) = x
      rw [← he]; exact Fin.cons_self_tail x
    · rintro ⟨s, hs, rfl⟩
      simp [graphCell, hs]
  rw [himg]
  refine hC.image _ ?_
  exact continuous_cons.comp_continuousOn ((hD.cont j).prodMk continuousOn_id)

lemma isPreconnected_bandCell (hC : IsPreconnected C) (hD : Delin G C)
    (hr : ∀ s ∈ C, secNum G s = r) (j : ℕ) (hj : j ≤ r) :
    IsPreconnected (bandCell G C r j) := by
  have hcons : ∀ (f : (Fin n → ℝ) × ℝ → ℝ), ContinuousOn f (C ×ˢ univ) →
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ => (Fin.cons (f p) p.1 : Fin (n + 1) → ℝ)) (C ×ˢ univ) :=
    fun f hf => continuous_cons.comp_continuousOn (hf.prodMk continuousOn_fst)
  have hsec : ∀ i, ContinuousOn (fun p : (Fin n → ℝ) × ℝ => secVal G p.1 i) (C ×ˢ univ) :=
    fun i => (hD.cont i).comp continuousOn_fst (fun p hp => hp.1)
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- no sections: the whole cylinder
    subst hr0
    have hj0 : j = 0 := by omega
    subst hj0
    have : bandCell G C 0 0 = (fun p : (Fin n → ℝ) × ℝ => (Fin.cons p.2 p.1 : Fin (n + 1) → ℝ)) ''
        (C ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨hx, -, -⟩
        exact ⟨(Fin.tail x, x 0), ⟨hx, trivial⟩, Fin.cons_self_tail x⟩
      · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
        exact ⟨by simpa using hs, Or.inl rfl, Or.inl rfl⟩
    rw [this]
    exact (hC.prod isPreconnected_univ).image _ (hcons _ continuousOn_snd)
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · -- below the first section
    subst hj0
    have : bandCell G C r 0 = (fun p : (Fin n → ℝ) × ℝ =>
        (Fin.cons (secVal G p.1 0 - p.2) p.1 : Fin (n + 1) → ℝ)) '' (C ×ˢ Ioi 0) := by
      ext x
      constructor
      · rintro ⟨hx, -, h2⟩
        have h2 : x 0 < secVal G (Fin.tail x) 0 := h2.resolve_left (by omega)
        refine ⟨(Fin.tail x, secVal G (Fin.tail x) 0 - x 0), ⟨hx, sub_pos.2 h2⟩, ?_⟩
        simp only [sub_sub_cancel]
        exact Fin.cons_self_tail x
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        refine ⟨by simpa using hs, Or.inl rfl, Or.inr ?_⟩
        simp only [Fin.cons_zero, Fin.tail_cons]
        linarith [mem_Ioi.1 hu]
    rw [this]
    refine (hC.prod isPreconnected_Ioi).image _ ?_
    exact (hcons _ ((hsec 0).sub continuousOn_snd)).mono (prod_mono subset_rfl (subset_univ _))
  by_cases hjr : j = r
  · -- above the last section
    subst hjr
    have : bandCell G C j j = (fun p : (Fin n → ℝ) × ℝ =>
        (Fin.cons (secVal G p.1 (j - 1) + p.2) p.1 : Fin (n + 1) → ℝ)) '' (C ×ˢ Ioi 0) := by
      ext x
      constructor
      · rintro ⟨hx, h1, -⟩
        have h1 : secVal G (Fin.tail x) (j - 1) < x 0 := h1.resolve_left (by omega)
        refine ⟨(Fin.tail x, x 0 - secVal G (Fin.tail x) (j - 1)), ⟨hx, sub_pos.2 h1⟩, ?_⟩
        simp only [add_sub_cancel]
        exact Fin.cons_self_tail x
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        refine ⟨by simpa using hs, Or.inr ?_, Or.inl rfl⟩
        simp only [Fin.cons_zero, Fin.tail_cons]
        linarith [mem_Ioi.1 hu]
    rw [this]
    refine (hC.prod isPreconnected_Ioi).image _ ?_
    exact (hcons _ ((hsec _).add continuousOn_snd)).mono (prod_mono subset_rfl (subset_univ _))
  · -- between two sections
    have hjr' : j < r := lt_of_le_of_ne hj hjr
    have hlt : ∀ s ∈ C, secVal G s (j - 1) < secVal G s j := fun s hs =>
      secVal_strictMono G s (by omega) (by rw [hr s hs]; exact hjr')
    have : bandCell G C r j = (fun p : (Fin n → ℝ) × ℝ =>
        (Fin.cons ((1 - p.2) * secVal G p.1 (j - 1) + p.2 * secVal G p.1 j) p.1 :
          Fin (n + 1) → ℝ)) '' (C ×ˢ Ioo 0 1) := by
      ext x
      constructor
      · rintro ⟨hx, h1, h2⟩
        have h1 : secVal G (Fin.tail x) (j - 1) < x 0 := h1.resolve_left (by omega)
        have h2 : x 0 < secVal G (Fin.tail x) j := h2.resolve_left hjr
        generalize ha : secVal G (Fin.tail x) (j - 1) = a at h1 ⊢
        generalize hb : secVal G (Fin.tail x) j = b at h2 ⊢
        have hab : 0 < b - a := by linarith
        refine ⟨(Fin.tail x, (x 0 - a) / (b - a)), ⟨hx, div_pos (by linarith) hab,
          (div_lt_one hab).2 (by linarith)⟩, ?_⟩
        have : (1 - (x 0 - a) / (b - a)) * a + (x 0 - a) / (b - a) * b = x 0 := by
          field_simp; ring
        beta_reduce
        rw [ha, hb, this]
        exact Fin.cons_self_tail x
      · rintro ⟨⟨s, t⟩, ⟨hs, ht0, ht1⟩, rfl⟩
        have := hlt s hs
        refine ⟨by simpa using hs, Or.inr ?_, Or.inr ?_⟩ <;>
        · simp only [Fin.cons_zero, Fin.tail_cons]; nlinarith
    rw [this]
    refine (hC.prod isPreconnected_Ioo).image _ ?_
    exact (hcons _ (((continuousOn_const.sub continuousOn_snd).mul (hsec _)).add
      (continuousOn_snd.mul (hsec _)))).mono (prod_mono subset_rfl (subset_univ _))

/-! ## Sign invariance -/

/-- A continuous nowhere-vanishing function on a preconnected set has constant sign. -/
lemma sign_const_of_ne_zero {α : Type*} [TopologicalSpace α] {S : Set α} {g : α → ℝ}
    (hS : IsPreconnected S) (hg : ContinuousOn g S) (hne : ∀ x ∈ S, g x ≠ 0) :
    ∀ x ∈ S, ∀ y ∈ S, SignType.sign (g x) = SignType.sign (g y) := by
  have key : ∀ x ∈ S, ∀ y ∈ S, g x < 0 → ¬ 0 < g y := by
    intro x hx y hy hx0 hy0
    obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hg ⟨hx0.le, hy0.le⟩
    exact hne z hz hz0
  intro x hx y hy
  rcases lt_trichotomy (g x) 0 with h1 | h1 | h1
  · rcases lt_trichotomy (g y) 0 with h2 | h2 | h2
    · rw [sign_neg h1, sign_neg h2]
    · exact absurd h2 (hne y hy)
    · exact absurd h2 (key x hx y hy h1)
  · exact absurd h1 (hne x hx)
  · rcases lt_trichotomy (g y) 0 with h2 | h2 | h2
    · exact absurd h1 (key y hy x hx h2)
    · exact absurd h2 (hne y hy)
    · rw [sign_pos h1, sign_pos h2]

lemma fiber_mul (P Q : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) :
    fiber (P * Q) s = fiber P s * fiber Q s := by
  simp [fiber, Polynomial.map_mul]

lemma continuous_eval_mv {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous fun x => MvPolynomial.eval x P := MvPolynomial.continuous_eval P

/-- **Factors have constant sign on bands.** -/
theorem signInv_bandCell (hC : IsPreconnected C) (hD : Delin G C) (hG : QuasiMonic G)
    (hr : ∀ s ∈ C, secNum G s = r) {Q R : MvPolynomial (Fin (n + 1)) ℝ} (hQR : G = Q * R)
    (j : ℕ) (hj : j ≤ r) : SignInv Q (bandCell G C r j) := by
  refine sign_const_of_ne_zero (isPreconnected_bandCell hC hD hr j hj)
    (continuous_eval_mv Q).continuousOn fun x hx h0 => ?_
  obtain ⟨hxC, h1, h2⟩ := hx
  have hroot : (fiber G (Fin.tail x)).IsRoot (x 0) := by
    rw [IsRoot, hQR, fiber_mul, Polynomial.eval_mul, ← eval_eq_fiber, h0, zero_mul]
  obtain ⟨i, hi, hiv⟩ := exists_secVal_of_isRoot G _ (hG.fiber_ne_zero _) hroot
  rw [hr _ hxC] at hi
  -- `x 0` is a section value strictly inside a gap: impossible
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases h1 with rfl | h1
    · omega
    · have : secVal G (Fin.tail x) i ≤ secVal G (Fin.tail x) (j - 1) := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hij) with he | hlt
        · rw [he]
        · exact (secVal_strictMono G _ hlt (by rw [hr _ hxC]; omega)).le
      linarith
  · rcases h2 with rfl | h2
    · omega
    · linarith
  · rcases h2 with rfl | h2
    · omega
    · have := secVal_strictMono G _ hij (by rw [hr _ hxC]; exact hi)
      linarith

/-- **Factors have constant sign on graphs.** -/
theorem signInv_graphCell (hC : IsPreconnected C) (hD : Delin G C) (hG : QuasiMonic G)
    (hr : ∀ s ∈ C, secNum G s = r) {Q R : MvPolynomial (Fin (n + 1)) ℝ} (hQR : G = Q * R)
    (hQ : QuasiMonic Q) (hDQ : Delin Q C) {j : ℕ} (hj : j < r) : SignInv Q (graphCell G C j) := by
  classical
  -- the value of `Q` along the `j`-th section
  set g : (Fin n → ℝ) → ℝ := fun s => (fiber Q s).eval (secVal G s j)
  have hgc : ContinuousOn g C := by
    have : g = fun s => MvPolynomial.eval (Fin.cons (secVal G s j) s) Q := by
      funext s; exact (eval_cons Q _ s).symm
    rw [this]
    exact (continuous_eval_mv Q).comp_continuousOn
      (continuous_cons.comp_continuousOn ((hD.cont j).prodMk continuousOn_id))
  obtain ⟨rQ, hrQ⟩ := hDQ.num_const
  -- the zero set of `g` in `C` is relatively open
  have hopen : ∀ s₀ ∈ C, g s₀ = 0 → ∀ᶠ s in 𝓝[C] s₀, g s = 0 := by
    intro s₀ hs₀ hg0
    obtain ⟨i, hi, hiv⟩ := exists_secVal_of_isRoot Q s₀ (hQ.fiber_ne_zero s₀) hg0
    -- separation of the `G`-sections at `s₀`
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_le ((Finset.range r).filter (· ≠ j))
      (fun k => |secVal G s₀ k - secVal G s₀ j|) (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine abs_pos.2 (sub_ne_zero.2 fun he => hk.2 ?_)
        rcases lt_trichotomy k j with h | h | h
        · exact absurd he (secVal_strictMono G s₀ h (by rw [hr _ hs₀]; exact hj)).ne
        · exact h
        · exact absurd he (secVal_strictMono G s₀ h (by rw [hr _ hs₀]; exact hk.1)).ne')
    have hev : ∀ᶠ s in 𝓝[C] s₀, |secVal Q s i - secVal Q s₀ i| < δ / 3 ∧
        ∀ k ∈ Finset.range r, |secVal G s k - secVal G s₀ k| < δ / 3 := by
      refine Eventually.and ?_ ?_
      · have := (hDQ.cont i s₀ hs₀).tendsto
        rw [Metric.tendsto_nhds] at this
        filter_upwards [this (δ / 3) (by positivity)] with s hs
        rwa [Real.dist_eq] at hs
      · rw [eventually_all_finset]
        intro k _
        have := (hD.cont k s₀ hs₀).tendsto
        rw [Metric.tendsto_nhds] at this
        filter_upwards [this (δ / 3) (by positivity)] with s hs
        rwa [Real.dist_eq] at hs
    filter_upwards [hev, self_mem_nhdsWithin] with s ⟨h1, h2⟩ hs
    have hiQ : i < secNum Q s := by rw [hrQ s hs, ← hrQ s₀ hs₀]; exact hi
    have hroot : (fiber G s).IsRoot (secVal Q s i) := by
      have := secVal_isRoot Q s (hQ.fiber_ne_zero s) hiQ
      rw [IsRoot, hQR, fiber_mul, Polynomial.eval_mul, this.eq_zero, zero_mul]
    obtain ⟨k, hk, hkv⟩ := exists_secVal_of_isRoot G s (hG.fiber_ne_zero s) hroot
    rw [hr s hs] at hk
    have hkj : k = j := by
      by_contra hkj
      have hsepk := hsep k (by simp [hk, hkj])
      have h3 := h2 k (Finset.mem_range.2 hk)
      rw [hkv] at h3
      rw [hiv] at h1
      have := abs_sub_le (secVal G s₀ k) (secVal Q s i) (secVal G s₀ j)
      rw [abs_sub_comm] at h3
      linarith
    change (fiber Q s).eval (secVal G s j) = 0
    rw [← hkj, hkv]
    exact secVal_isRoot Q s (hQ.fiber_ne_zero s) hiQ
  -- hence the zero set is all of `C` or empty
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  have hlc : IsLocallyConstant fun a : C => g a.1 = 0 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    by_cases ha : g a.1 = 0
    · have := hopen a.1 a.2 ha
      refine (eventually_nhds_subtype_iff C a (fun y => (g y = 0) = (g a.1 = 0))).2 ?_
      filter_upwards [this] with b hb
      simp [hb, ha]
    · have : ∀ᶠ b in 𝓝 a, g b.1 ≠ 0 := by
        have hc : ContinuousAt (fun b : C => g b.1) a :=
          (continuousOn_iff_continuous_domRestrict.1 hgc).continuousAt
        exact hc.eventually_ne ha
      filter_upwards [this] with b hb
      simp [hb, ha]
  have himg : graphCell G C j = (fun s => (Fin.cons (secVal G s j) s : Fin (n + 1) → ℝ)) '' C := by
    ext x
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨Fin.tail x, hx, ?_⟩
      show Fin.cons (secVal G (Fin.tail x) j) (Fin.tail x) = x
      rw [← he]; exact Fin.cons_self_tail x
    · rintro ⟨s, hs, rfl⟩
      simp [graphCell, hs]
  have hval : ∀ s, MvPolynomial.eval (Fin.cons (secVal G s j) s) Q = g s := fun s => eval_cons Q _ s
  by_cases hall : ∃ a : C, g a.1 = 0
  · obtain ⟨a, ha⟩ := hall
    have hz : ∀ b : C, g b.1 = 0 := fun b => by
      have := hlc.apply_eq_of_preconnectedSpace b a
      rw [this]; exact ha
    rw [himg]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hval, hval, hz ⟨s, hs⟩, hz ⟨t, ht⟩]
  · push Not at hall
    rw [himg]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hval, hval]
    exact sign_const_of_ne_zero hC hgc (fun u hu => hall ⟨u, hu⟩) s hs t ht

end StableAdams.ConnectiveComplexKTheory.SingularLocal
