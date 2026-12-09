module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.LocalSheets

@[expose] public section

/-!
# Sheet polynomials

Let `π : E → ℂⁿ` be a closed map with finite fibres, `c : E → ℂ` continuous, and `p y` monic
polynomials of constant degree with `(y, t) ↦ (p y)(t)` analytic, such that for `y` off a closed
set `Z` the polynomial `p y` is separable, its roots are the values of `c` on the fibre `π⁻¹ y`,
and `c` is injective on that fibre. For `A ⊆ E` the **sheet polynomial**

  `sheetPoly A y = ∏_{z ∈ π⁻¹ y ∩ A} (T - c z)`

has holomorphic coefficients near every `y₁ ∉ Z` whose fibre lies in `A ∪ A'`, with `A` and `A'`
disjoint and open (`differentiableAt_sheetPoly_coeff`). Near `y₁`, the points over `y` are near the
fibre over `y₁` (`π` is a closed map). The fibre points near `z_i` are the points where `c` takes
the value `r_i y` of the local root function through `c z_i`.
-/

noncomputable section

open Filter Topology Polynomial Set

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ}

/-- **Coefficients of products of linear factors with holomorphic roots are holomorphic.** -/
theorem differentiableAt_coeff_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → (Fin n → ℂ) → ℂ) {y : Fin n → ℂ} (hr : ∀ i ∈ s, DifferentiableAt ℂ (r i) y) :
    ∀ k : ℕ, DifferentiableAt ℂ (fun y => (∏ i ∈ s, (X - C (r i y))).coeff k) y := by
  induction s using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
    have ih' := ih fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have hra := hr a (Finset.mem_insert_self _ _)
    intro k
    have heq : (fun y => (∏ i ∈ insert a s, (X - C (r i y))).coeff k) =
        fun y => ((∏ i ∈ s, (X - C (r i y))) * (X - C (r a y))).coeff k := by
      funext y; rw [Finset.prod_insert ha, mul_comm]
    rw [heq]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
      exact (ih' 0).mul hra.neg
    · simp only [coeff_mul_X_sub_C]
      exact (ih' k).sub ((ih' (k + 1)).mul hra)

variable {E : Type*} [TopologicalSpace E] {π : E → Fin n → ℂ} {c : E → ℂ}
  {p : (Fin n → ℂ) → ℂ[X]} {Z : Set (Fin n → ℂ)}

open Classical in
/-- The sheet polynomial of `A`. -/
def sheetPoly (hfin : ∀ y, (π ⁻¹' {y}).Finite) (c : E → ℂ) (A : Set E) (y : Fin n → ℂ) : ℂ[X] :=
  ∏ z ∈ (hfin y).toFinset.filter (· ∈ A), (X - C (c z))

/-- **Fibres off `Z` have `deg p` points.** -/
theorem card_fibre_eq (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hmon : ∀ y, (p y).Monic)
    {y : Fin n → ℂ} (hsep : (p y).Separable) (hinj : Set.InjOn c (π ⁻¹' {y}))
    (hroot : ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t) :
    (hfin y).toFinset.card = (p y).natDegree := by
  rw [eq_prod_fibre hmon hsep (hfin y) hinj hroot, natDegree_prod_of_monic _ _
    (fun z _ => monic_X_sub_C _)]
  simp

open Classical in
/-- **Sheet polynomials have holomorphic coefficients off `Z`.** -/
theorem differentiableAt_sheetPoly_coeff [T2Space E] (hπ : IsClosedMap π) (hcc : Continuous c)
    (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hmon : ∀ y, (p y).Monic) {d : ℕ}
    (hdeg : ∀ y, (p y).natDegree = d)
    (hF : ∀ q : (Fin n → ℂ) × ℂ, AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ => (p q.1).eval q.2) q)
    (hZ : IsClosed Z) (hsep : ∀ y ∉ Z, (p y).Separable)
    (hroot : ∀ y ∉ Z, ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t)
    (hinj : ∀ y ∉ Z, Set.InjOn c (π ⁻¹' {y}))
    {A A' : Set E} (hA : IsOpen A) (hA' : IsOpen A') (hAA' : Disjoint A A')
    {y₁ : Fin n → ℂ} (hy₁ : y₁ ∉ Z) (hcov : π ⁻¹' {y₁} ⊆ A ∪ A') (k : ℕ) :
    DifferentiableAt ℂ (fun y => (sheetPoly hfin c A y).coeff k) y₁ := by
  set S := (hfin y₁).toFinset
  have hmemS : ∀ z, z ∈ S ↔ π z = y₁ := fun z => by simp [S]
  -- local root functions through the fibre points
  have hR : ∀ z ∈ S, ∃ r : (Fin n → ℂ) → ℂ, r y₁ = c z ∧ (∀ᶠ y in 𝓝 y₁, ContinuousAt r y) ∧
      (∀ᶠ y in 𝓝 y₁, (p y).IsRoot (r y)) ∧ (∀ᶠ y in 𝓝 y₁, y ∉ Z → DifferentiableAt ℂ r y) := by
    intro z hz
    have hzr : (p y₁).IsRoot (c z) := (hroot y₁ hy₁ _).2 ⟨z, (hmemS z).1 hz, rfl⟩
    have hder : (p y₁).derivative.eval (c z) ≠ 0 := by
      have := (hsep y₁ hy₁).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := c z) (by
        simpa [eval₂_id] using hzr)
      simpa [eval₂_id] using this
    exact exists_local_root_fun hF hsep hzr hder
  choose! R hR0 hRc hRroot hRd using hR
  -- separation of the fibre points
  obtain ⟨N, hN, hNdisj⟩ := (hfin y₁).t2_separation
  have hcinj : Set.InjOn c (π ⁻¹' {y₁}) := hinj y₁ hy₁
  obtain ⟨ε, hε, hεsep⟩ : ∃ ε > 0, ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → 2 * ε ≤ ‖c z - c z'‖ := by
    set D := (S ×ˢ S).filter (fun q : E × E => q.1 ≠ q.2)
    by_cases hD : D.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := D.exists_min_image (fun q => ‖c q.1 - c q.2‖) hD
      have hq₀' := Finset.mem_filter.1 hq₀
      have hne : c q₀.1 ≠ c q₀.2 := fun h => hq₀'.2 (hcinj ((hmemS _).1 (Finset.mem_product.1
        hq₀'.1).1) ((hmemS _).1 (Finset.mem_product.1 hq₀'.1).2) h)
      refine ⟨‖c q₀.1 - c q₀.2‖ / 2, div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) two_pos,
        fun z hz z' hz' hzz' => ?_⟩
      have := hmin (z, z') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hzz'⟩)
      linarith
    · refine ⟨1, one_pos, fun z hz z' hz' hzz' => absurd ⟨(z, z'), ?_⟩ hD⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz, hz'⟩, hzz'⟩
  set M : E → Set E := fun z => N z ∩ (if z ∈ A then A else A') ∩ c ⁻¹' Metric.ball (c z) ε
  have hMo : ∀ z ∈ S, IsOpen (M z) ∧ z ∈ M z := by
    intro z hz
    have hzAA := hcov ((hmemS z).1 hz)
    refine ⟨((hN z).2.inter (by split_ifs <;> assumption)).inter
      (Metric.isOpen_ball.preimage hcc), ⟨⟨(hN z).1, ?_⟩, Set.mem_preimage.2 (Metric.mem_ball_self hε)⟩⟩
    split_ifs with h
    · exact h
    · exact hzAA.resolve_left h
  set O := ⋃ z ∈ S, M z
  have hO : IsOpen O := isOpen_biUnion fun z hz => (hMo z hz).1
  have hfibO : π ⁻¹' {y₁} ⊆ O := fun z hz => mem_biUnion ((hmemS z).2 hz) (hMo z ((hmemS z).2 hz)).2
  -- points over nearby `y` lie near the fibre
  have hnear : ∀ᶠ y in 𝓝 y₁, π ⁻¹' {y} ⊆ O := by
    have hcl : IsClosed (π '' Oᶜ) := hπ _ hO.isClosed_compl
    have hy₁' : y₁ ∉ π '' Oᶜ := by
      rintro ⟨z, hz, hzy⟩; exact hz (hfibO hzy)
    filter_upwards [hcl.isOpen_compl.mem_nhds hy₁'] with y hy z hz
    by_contra hzO
    exact hy ⟨z, hzO, hz⟩
  have hball : ∀ᶠ y in 𝓝 y₁, ∀ z ∈ S, R z y ∈ Metric.ball (c z) ε := by
    refine (Filter.eventually_all_finset S).2 fun z hz => ?_
    have hc : ContinuousAt (R z) y₁ := (hRc z hz).self_of_nhds
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (R z y₁) hε)
    rw [hR0 z hz] at this
    exact this
  have hroots : ∀ᶠ y in 𝓝 y₁, ∀ z ∈ S, (p y).IsRoot (R z y) :=
    (Filter.eventually_all_finset S).2 fun z hz => hRroot z hz
  have hnZ : ∀ᶠ y in 𝓝 y₁, y ∉ Z := hZ.isOpen_compl.mem_nhds hy₁
  -- the local product formula
  have hloc : ∀ᶠ y in 𝓝 y₁, sheetPoly hfin c A y = ∏ z ∈ S.filter (· ∈ A), (X - C (R z y)) := by
    filter_upwards [hnear, hball, hroots, hnZ] with y hyO hyb hyr hyZ
    set Fy := (hfin y).toFinset
    have hφ : ∀ z ∈ S, ∃ w, π w = y ∧ c w = R z y := fun z hz =>
      (hroot y hyZ _).1 (hyr z hz)
    choose! φ hφπ hφc using hφ
    have hφM : ∀ z ∈ S, φ z ∈ M z := by
      intro z hz
      have hw : φ z ∈ O := hyO (hφπ z hz)
      obtain ⟨z', hz', hwM⟩ := mem_iUnion₂.1 hw
      by_cases hzz : z = z'
      · rwa [← hzz] at hwM
      · exfalso
        have h1 : ‖c (φ z) - c z'‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hwM.2
        have h2 : ‖R z y - c z‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hyb z hz
        have h3 := hεsep z hz z' hz' hzz
        rw [hφc z hz] at h1
        have : ‖c z - c z'‖ ≤ ‖R z y - c z‖ + ‖R z y - c z'‖ := by
          calc ‖c z - c z'‖ = ‖(R z y - c z') - (R z y - c z)‖ := by congr 1; ring
            _ ≤ ‖R z y - c z'‖ + ‖R z y - c z‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        linarith
    have hφinj : ∀ z ∈ S, ∀ z' ∈ S, φ z = φ z' → z = z' := by
      intro z hz z' hz' h
      by_contra hne
      have hd := hNdisj ((hmemS z).1 hz) ((hmemS z').1 hz') hne
      exact Set.disjoint_left.1 hd (hφM z hz).1.1 (h ▸ (hφM z' hz').1.1)
    have hφF : ∀ z ∈ S, φ z ∈ Fy := fun z hz => by simp [Fy, hφπ z hz]
    have hcard : Fy.card ≤ S.card := by
      rw [card_fibre_eq hfin hmon (hsep y hyZ) (hinj y hyZ) (hroot y hyZ),
        card_fibre_eq hfin hmon (hsep y₁ hy₁) (hinj y₁ hy₁) (hroot y₁ hy₁), hdeg, hdeg]
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun z _ => φ z) hφF
      (fun a₁ a₂ h₁ h₂ h => hφinj a₁ h₁ a₂ h₂ h) hcard
    have hAiff : ∀ z ∈ S, (φ z ∈ A ↔ z ∈ A) := by
      intro z hz
      have hmem := (hφM z hz).1.2
      constructor
      · intro hw
        by_contra hzA
        rw [ite_eq_right hzA] at hmem
        exact Set.disjoint_left.1 hAA' hw hmem
      · intro hzA
        rw [ite_eq_left hzA] at hmem
        exact hmem
    unfold sheetPoly
    symm
    refine Finset.prod_bij (fun z _ => φ z) ?_ ?_ ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hφF z hz'.1, (hAiff z hz'.1).2 hz'.2⟩
    · intro z hz z' hz' h
      exact hφinj z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1 h
    · intro w hw
      have hw' := Finset.mem_filter.1 hw
      obtain ⟨z, hz, rfl⟩ := hsurj w hw'.1
      exact ⟨z, Finset.mem_filter.2 ⟨hz, (hAiff z hz).1 hw'.2⟩, rfl⟩
    · intro z hz
      rw [hφc z (Finset.mem_filter.1 hz).1]
  have hdiff : ∀ z ∈ S.filter (· ∈ A), DifferentiableAt ℂ (R z) y₁ := fun z hz =>
    (hRd z (Finset.mem_filter.1 hz).1).self_of_nhds hy₁
  refine (differentiableAt_coeff_prod _ R hdiff k).congr_of_eventuallyEq ?_
  filter_upwards [hloc] with y hy
  rw [hy]

/-- **Coefficients of products of linear factors are bounded by `∏ (1 + ‖aᵢ‖)`.** -/
theorem norm_coeff_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    ∀ k : ℕ, ‖(∏ i ∈ s, (X - C (a i))).coeff k‖ ≤ ∏ i ∈ s, (1 + ‖a i‖) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert b s hb ih =>
    intro k
    rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_comm (X - C (a b))]
    have hP : 0 ≤ ∏ i ∈ s, (1 + ‖a i‖) := Finset.prod_nonneg fun i _ => by positivity
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul,
        norm_neg]
      calc ‖(∏ i ∈ s, (X - C (a i))).coeff 0‖ * ‖a b‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) * ‖a b‖ :=
            mul_le_mul_of_nonneg_right (ih 0) (norm_nonneg _)
        _ ≤ (1 + ‖a b‖) * ∏ i ∈ s, (1 + ‖a i‖) := by nlinarith [norm_nonneg (a b)]
    · rw [coeff_mul_X_sub_C]
      calc ‖(∏ i ∈ s, (X - C (a i)) : ℂ[X]).coeff k - (∏ i ∈ s, (X - C (a i)) : ℂ[X]).coeff (k + 1) * a b‖
          ≤ ‖(∏ i ∈ s, (X - C (a i))).coeff k‖ +
              ‖(∏ i ∈ s, (X - C (a i))).coeff (k + 1)‖ * ‖a b‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        _ ≤ (∏ i ∈ s, (1 + ‖a i‖)) + (∏ i ∈ s, (1 + ‖a i‖)) * ‖a b‖ :=
            add_le_add (ih k) (mul_le_mul_of_nonneg_right (ih (k + 1)) (norm_nonneg _))
        _ = (1 + ‖a b‖) * ∏ i ∈ s, (1 + ‖a i‖) := by ring

open Classical in
/-- **Sheet polynomial coefficients are bounded where `c` is bounded.** -/
theorem norm_sheetPoly_coeff_le (hfin : ∀ y, (π ⁻¹' {y}).Finite) {A : Set E} {y : Fin n → ℂ}
    {M : ℝ} (hM : ∀ z, π z = y → ‖c z‖ ≤ M) {d : ℕ} (hcard : (hfin y).toFinset.card ≤ d)
    (k : ℕ) : ‖(sheetPoly hfin c A y).coeff k‖ ≤ (1 + |M|) ^ d := by
  refine (norm_coeff_prod_le _ c k).trans ?_
  have h1 : ∀ z ∈ (hfin y).toFinset.filter (· ∈ A), 1 + ‖c z‖ ≤ 1 + |M| := by
    intro z hz
    have := hM z (by simpa using (Finset.mem_filter.1 hz).1)
    linarith [le_abs_self M]
  calc ∏ z ∈ (hfin y).toFinset.filter (· ∈ A), (1 + ‖c z‖)
      ≤ ∏ z ∈ (hfin y).toFinset.filter (· ∈ A), (1 + |M|) :=
        Finset.prod_le_prod₀ (fun z _ => by positivity) h1
    _ = (1 + |M|) ^ ((hfin y).toFinset.filter (· ∈ A)).card := Finset.prod_const _
    _ ≤ (1 + |M|) ^ d := pow_le_pow_right₀ (by linarith [abs_nonneg M])
        ((Finset.card_filter_le _ _).trans hcard)

end AnalyticLocal

end StableAdams.EtaleHomotopyType
