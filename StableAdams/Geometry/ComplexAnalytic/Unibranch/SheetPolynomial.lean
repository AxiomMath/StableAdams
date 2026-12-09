module

public import StableAdams.Geometry.ComplexAnalytic.FiniteMap.HypersurfaceComplement
public import StableAdams.Analysis.Complex.Germ.AtPoint
public import StableAdams.Geometry.ComplexAnalytic.FiniteMap.SheetPolynomial
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.LocalSheets

@[expose] public section

/-!
# Sheet polynomials over the ring of analytic functions

* `natDegree_eventually_eq`: a family of monic polynomials of bounded degree whose coefficients
  are continuous at `y₁` has locally constant degree near `y₁`.
* **`exists_sheet_anFun_poly`**: in the sheet setting, for an open part `A` of the fibres over
  `W ∖ Z` (`W` open, `W ∖ Z` preconnected), there is a monic `Q̃` over the functions analytic at
  `y₀` with coefficients continuous on `W`. Its evaluation at every `y ∈ W ∖ Z` is the sheet
  polynomial of `A`. The coefficients are the analytic extensions of the sheet coefficients
  (Riemann extension and Osgood, through `SeriesAnalytic`).
-/

noncomputable section

open Filter Topology Polynomial Set Function

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

open SCV

variable {n : ℕ}

/-- **Degrees of monic families with continuous coefficients are locally constant.** -/
theorem natDegree_eventually_eq {X' : Type*} [TopologicalSpace X'] {q : X' → ℂ[X]} {d : ℕ}
    (hmon : ∀ y, (q y).Monic) (hdeg : ∀ y, (q y).natDegree ≤ d) {y₁ : X'}
    (hc : ∀ k, ContinuousAt (fun y => (q y).coeff k) y₁) :
    ∀ᶠ y in 𝓝 y₁, (q y).natDegree = (q y₁).natDegree := by
  set m := (q y₁).natDegree
  have hm1 : (q y₁).coeff m = 1 := hmon y₁
  have hge : ∀ᶠ y in 𝓝 y₁, (q y).coeff m ≠ 0 := by
    have := (hc m).eventually (isOpen_ne.mem_nhds (show (q y₁).coeff m ≠ 0 by rw [hm1]; exact one_ne_zero))
    exact this
  have hlt : ∀ᶠ y in 𝓝 y₁, ∀ k ∈ Finset.Ioc m d, ‖(q y).coeff k‖ < 1 := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    have h0 : (q y₁).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (Finset.mem_Ioc.1 hk).1
    have := (hc k).eventually (Metric.isOpen_ball.mem_nhds (show (q y₁).coeff k ∈ Metric.ball 0 1 by
      rw [h0]; exact Metric.mem_ball_self one_pos))
    filter_upwards [this] with y hy
    simpa using hy
  filter_upwards [hge, hlt] with y h1 h2
  refine le_antisymm ?_ (le_natDegree_of_ne_zero h1)
  by_contra hcon
  push Not at hcon
  have hk : (q y).natDegree ∈ Finset.Ioc m d := Finset.mem_Ioc.2 ⟨hcon, hdeg y⟩
  have := h2 _ hk
  rw [(hmon y).coeff_natDegree, norm_one] at this
  exact lt_irrefl _ this

variable {E : Type*} [TopologicalSpace E] {π : E → Fin (n + 1) → ℂ} {c : E → ℂ}
  {p : (Fin (n + 1) → ℂ) → ℂ[X]} {Z : Set (Fin (n + 1) → ℂ)}

omit [TopologicalSpace E] in
open Classical in
lemma sheetPoly_monic (hfin : ∀ y, (π ⁻¹' {y}).Finite) (A : Set E) (y : Fin (n + 1) → ℂ) :
    (sheetPoly hfin c A y).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

omit [TopologicalSpace E] in
open Classical in
lemma sheetPoly_natDegree_le (hfin : ∀ y, (π ⁻¹' {y}).Finite) (A : Set E) (y : Fin (n + 1) → ℂ) :
    (sheetPoly hfin c A y).natDegree ≤ (hfin y).toFinset.card := by
  unfold sheetPoly
  rw [natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_filter_le _ _

open Classical in
/-- **Sheet polynomials over the ring of analytic functions.** -/
theorem exists_sheet_anFun_poly (hSA : SeriesAnalytic) [T2Space E] (hπ : IsClosedMap π)
    (hπp : IsProperMap π) (hcc : Continuous c) (hfin : ∀ y, (π ⁻¹' {y}).Finite)
    (hmon : ∀ y, (p y).Monic) {d : ℕ} (hdeg : ∀ y, (p y).natDegree = d)
    (hF : ∀ q : (Fin (n + 1) → ℂ) × ℂ,
      AnalyticAt ℂ (fun q : (Fin (n + 1) → ℂ) × ℂ => (p q.1).eval q.2) q)
    (hZ : IsClosed Z) (hsep : ∀ y ∉ Z, (p y).Separable)
    (hroot : ∀ y ∉ Z, ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t)
    (hinj : ∀ y ∉ Z, Set.InjOn c (π ⁻¹' {y}))
    (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (hsl : LinSlices Φ Z)
    {W : Set (Fin (n + 1) → ℂ)} (hW : IsOpen W) {y₀ : Fin (n + 1) → ℂ} (hy₀ : y₀ ∈ W)
    (hY : IsPreconnected (W \ Z)) {A A' : Set E} (hA : IsOpen A) (hA' : IsOpen A')
    (hAA' : Disjoint A A') (hcov : ∀ y ∈ W \ Z, π ⁻¹' {y} ⊆ A ∪ A') :
    ∃ Q : (anFun y₀)[X], Q.Monic ∧
      (∀ k, ContinuousOn (fun y => (Q.coeff k : (Fin (n + 1) → ℂ) → ℂ) y) W) ∧
      ∀ y ∈ W \ Z, Q.map (evalFun y₀ y) = sheetPoly hfin c A y := by
  set g : ℕ → (Fin (n + 1) → ℂ) → ℂ := fun k y => (sheetPoly hfin c A y).coeff k
  have hd : ∀ k, ∀ y ∈ W \ Z, DifferentiableAt ℂ (g k) y := fun k y hy =>
    differentiableAt_sheetPoly_coeff hπ hcc hfin hmon hdeg hF hZ hsep hroot hinj hA hA' hAA'
      hy.2 (hcov y hy) k
  have hcardZ : ∀ y ∉ Z, (hfin y).toFinset.card = d := fun y hy => by
    rw [card_fibre_eq hfin hmon (hsep y hy) (hinj y hy) (hroot y hy), hdeg]
  have hb : ∀ k, ∀ q ∈ W, ∃ V ∈ 𝓝 q, BddAbove ((norm ∘ g k) '' (V \ Z)) := by
    intro k q _
    have hK : IsCompact (π ⁻¹' Metric.closedBall q 1) :=
      hπp.isCompact_preimage (isCompact_closedBall q 1)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcc.continuousOn
    refine ⟨Metric.ball q 1, Metric.ball_mem_nhds q one_pos, (1 + |M|) ^ d, ?_⟩
    rintro _ ⟨y, ⟨hyV, hyZ⟩, rfl⟩
    refine norm_sheetPoly_coeff_le hfin (fun z hz => hM z ?_) (hcardZ y hyZ).le k
    change π z ∈ Metric.closedBall q 1
    rw [hz]; exact Metric.ball_subset_closedBall hyV
  choose G hGa hGg using fun k => exists_analytic_extension_lin hSA Φ hW hZ hsl (hd k) (hb k)
  -- the degree is constant on `W ∖ Z`
  obtain ⟨y₁, hy₁⟩ := (nhdsWithin_diff_neBot_lin Φ hW hsl hy₀).nonempty_of_mem self_mem_nhdsWithin
  set m := (sheetPoly hfin c A y₁).natDegree
  have hconst : ∀ y ∈ W \ Z, (sheetPoly hfin c A y).natDegree = m := by
    have : PreconnectedSpace (W \ Z : Set (Fin (n + 1) → ℂ)) := Subtype.preconnectedSpace hY
    have hlc : IsLocallyConstant fun y : (W \ Z : Set (Fin (n + 1) → ℂ)) =>
        (sheetPoly hfin c A y).natDegree := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      refine natDegree_eventually_eq (q := fun y : (W \ Z : Set (Fin (n + 1) → ℂ)) =>
        sheetPoly hfin c A y) (d := d) (fun _ => sheetPoly_monic hfin A _)
        (fun y => (sheetPoly_natDegree_le hfin A y).trans (hcardZ y y.2.2).le) fun k => ?_
      exact ((hd k y y.2).continuousAt).comp continuous_subtype_val.continuousAt
    intro y hy
    exact hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₁, hy₁⟩
  -- the polynomial
  set a : ℕ → anFun y₀ := fun k => ⟨G k, hGa k y₀ hy₀⟩
  set Q : (anFun y₀)[X] := X ^ m + ∑ k ∈ Finset.range m, C (a k) * X ^ k
  have hlow : (∑ k ∈ Finset.range m, C (a k) * X ^ k).degree < (m : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Finset.mem_range.1 hk
    omega
  have hQcoeff : ∀ j, Q.coeff j = if j = m then 1 else if j < m then a j else 0 := by
    intro j
    simp only [Q, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range m)]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Finset.mem_range]
  refine ⟨Q, monic_X_pow_add hlow, fun k => ?_, fun y hy => ?_⟩
  · rw [hQcoeff]
    split_ifs
    · exact continuousOn_const
    · exact (hGa k).continuousOn
    · exact continuousOn_const
  · ext j
    rw [coeff_map, hQcoeff]
    have hmy := hconst y hy
    by_cases hjm : j = m
    · subst hjm
      rw [ite_eq_left rfl, map_one, ← hmy]
      exact ((sheetPoly_monic hfin A y).coeff_natDegree).symm
    · rw [ite_eq_right hjm]
      split_ifs with hjl
      · exact hGg j hy
      · rw [map_zero]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- **Analytic functions vanishing off `Z` have zero germ.** -/
theorem germHom_eq_zero_of_vanish (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    (hsl : LinSlices Φ Z) {W : Set (Fin (n + 1) → ℂ)} (hW : IsOpen W) {y₀ : Fin (n + 1) → ℂ}
    (hy₀ : y₀ ∈ W) (f : anFun y₀) (hf : ∀ y ∈ W \ Z, (f : (Fin (n + 1) → ℂ) → ℂ) y = 0) :
    germHom y₀ f = 0 := by
  rw [germHom_eq_zero_iff]
  obtain ⟨N, hN, hNo, hy₀N⟩ := mem_nhds_iff.1 ((f.2 : AnalyticAt ℂ _ y₀).eventually_analyticAt)
  have hO : IsOpen (N ∩ W) := hNo.inter hW
  have hc : ContinuousOn (f : (Fin (n + 1) → ℂ) → ℂ) (N ∩ W) := fun y hy =>
    (hN hy.1).continuousAt.continuousWithinAt
  have heq := eqOn_of_eqOn_diff_lin Φ hO hsl hc continuousOn_const (fun y hy => hf y ⟨hy.1.2, hy.2⟩)
  filter_upwards [hO.mem_nhds ⟨hy₀N, hy₀⟩] with y hy using heq hy

open Classical in
/-- **The fibre partition.** -/
theorem sheetPoly_mul_mul (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hmon : ∀ y, (p y).Monic)
    {y : Fin (n + 1) → ℂ} (hsep : (p y).Separable) (hinj : Set.InjOn c (π ⁻¹' {y}))
    (hroot : ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t) {A₁ A₂ A₃ : Set E}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃)
    (hcov : π ⁻¹' {y} ⊆ A₁ ∪ A₂ ∪ A₃) :
    sheetPoly hfin c A₁ y * sheetPoly hfin c A₂ y * sheetPoly hfin c A₃ y = p y := by
  rw [eq_prod_fibre hmon hsep (hfin y) hinj hroot]
  unfold sheetPoly
  set S := (hfin y).toFinset
  have hmem : ∀ z ∈ S, z ∈ A₁ ∪ A₂ ∪ A₃ := fun z hz => hcov ((Set.Finite.mem_toFinset _).1 hz)
  rw [← Finset.prod_union (Finset.disjoint_filter.2 fun z _ h1 h2 =>
      Set.disjoint_left.1 h12 h1 h2),
    ← Finset.prod_union (Finset.disjoint_left.2 fun z hz h3 => by
      rcases Finset.mem_union.1 hz with h | h
      · exact Set.disjoint_left.1 h13 (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h3).2
      · exact Set.disjoint_left.1 h23 (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h3).2)]
  congr 1
  ext z
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  · intro hz
    rcases hmem z hz with (h | h) | h
    · exact Or.inl (Or.inl ⟨hz, h⟩)
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩

end AnalyticLocal

end StableAdams.EtaleHomotopyType
