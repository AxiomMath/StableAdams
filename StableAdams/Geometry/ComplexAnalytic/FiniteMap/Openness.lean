module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.LocalSheets

@[expose] public section

/-!
# Openness of finite maps off the discriminant

Let `π : E → ℂⁿ` be a closed map with finite fibres, `c : E → ℂ` continuous, and `p y` polynomials
with `(y, t) ↦ (p y)(t)` analytic, such that for `y` off a closed set `Z` the polynomial `p y` is
separable, its roots are the values of `c` on the fibre `π⁻¹ y`, and `c` is injective on that
fibre. Then `π` is open at every point `z₁` with `π z₁ ∉ Z`: every
neighbourhood of `z₁` maps onto a neighbourhood of `π z₁` (`eventually_exists_mem_preimage`). The
point over `y` near `z₁` is the one where `c` takes the value of the local root function through
`c z₁`.
-/

noncomputable section

open Filter Topology Polynomial Set

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ} {E : Type*} [TopologicalSpace E] {π : E → Fin n → ℂ} {c : E → ℂ}
  {p : (Fin n → ℂ) → ℂ[X]} {Z : Set (Fin n → ℂ)}

/-- **`π` is open off `Z`.** -/
theorem eventually_exists_mem_preimage [T2Space E] (hπ : IsClosedMap π) (hcc : Continuous c)
    (hfin : ∀ y, (π ⁻¹' {y}).Finite)
    (hF : ∀ q : (Fin n → ℂ) × ℂ, AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ => (p q.1).eval q.2) q)
    (hZ : IsClosed Z) (hsep : ∀ y ∉ Z, (p y).Separable)
    (hroot : ∀ y ∉ Z, ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t)
    (hinj : ∀ y ∉ Z, Set.InjOn c (π ⁻¹' {y}))
    {z₁ : E} (hz₁ : π z₁ ∉ Z) {N : Set E} (hN : N ∈ 𝓝 z₁) :
    ∀ᶠ y in 𝓝 (π z₁), ∃ w ∈ N, π w = y := by
  classical
  set y₁ := π z₁
  set S := (hfin y₁).toFinset
  have hmemS : ∀ z, z ∈ S ↔ π z = y₁ := fun z => by simp [S]
  have hR : ∀ z ∈ S, ∃ r : (Fin n → ℂ) → ℂ, r y₁ = c z ∧ (∀ᶠ y in 𝓝 y₁, ContinuousAt r y) ∧
      (∀ᶠ y in 𝓝 y₁, (p y).IsRoot (r y)) ∧ (∀ᶠ y in 𝓝 y₁, y ∉ Z → DifferentiableAt ℂ r y) := by
    intro z hz
    have hzr : (p y₁).IsRoot (c z) := (hroot y₁ hz₁ _).2 ⟨z, (hmemS z).1 hz, rfl⟩
    have hder : (p y₁).derivative.eval (c z) ≠ 0 := by
      have := (hsep y₁ hz₁).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := c z) (by
        simpa [eval₂_id] using hzr)
      simpa [eval₂_id] using this
    exact exists_local_root_fun hF hsep hzr hder
  choose! R hR0 hRc hRroot hRd using hR
  obtain ⟨Nz, hNz, hNdisj⟩ := (hfin y₁).t2_separation
  have hcinj : Set.InjOn c (π ⁻¹' {y₁}) := hinj y₁ hz₁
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
  -- the neighbourhoods; at `z₁` also inside `N`
  set M : E → Set E := fun z => Nz z ∩ (if z = z₁ then interior N else univ) ∩
    c ⁻¹' Metric.ball (c z) ε
  have hMo : ∀ z ∈ S, IsOpen (M z) ∧ z ∈ M z := by
    intro z hz
    refine ⟨((hNz z).2.inter (by split_ifs <;> simp [isOpen_interior])).inter
      (Metric.isOpen_ball.preimage hcc), ⟨⟨(hNz z).1, ?_⟩,
        Set.mem_preimage.2 (Metric.mem_ball_self hε)⟩⟩
    split_ifs with h
    · subst h; exact mem_interior_iff_mem_nhds.2 hN
    · trivial
  set O := ⋃ z ∈ S, M z
  have hO : IsOpen O := isOpen_biUnion fun z hz => (hMo z hz).1
  have hfibO : π ⁻¹' {y₁} ⊆ O := fun z hz => mem_biUnion ((hmemS z).2 hz) (hMo z ((hmemS z).2 hz)).2
  have hnear : ∀ᶠ y in 𝓝 y₁, π ⁻¹' {y} ⊆ O := by
    have hcl : IsClosed (π '' Oᶜ) := hπ _ hO.isClosed_compl
    have hy₁' : y₁ ∉ π '' Oᶜ := by
      rintro ⟨z, hz, hzy⟩; exact hz (hfibO hzy)
    filter_upwards [hcl.isOpen_compl.mem_nhds hy₁'] with y hy z hz
    by_contra hzO
    exact hy ⟨z, hzO, hz⟩
  have hz₁S : z₁ ∈ S := (hmemS z₁).2 rfl
  have hball : ∀ᶠ y in 𝓝 y₁, R z₁ y ∈ Metric.ball (c z₁) ε := by
    have hc : ContinuousAt (R z₁) y₁ := (hRc z₁ hz₁S).self_of_nhds
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (R z₁ y₁) hε)
    rw [hR0 z₁ hz₁S] at this
    exact this
  have hnZ : ∀ᶠ y in 𝓝 y₁, y ∉ Z := hZ.isOpen_compl.mem_nhds hz₁
  filter_upwards [hnear, hball, hRroot z₁ hz₁S, hnZ] with y hyO hyb hyr hyZ
  obtain ⟨w, hwπ, hwc⟩ := (hroot y hyZ _).1 hyr
  have hw : w ∈ O := hyO hwπ
  obtain ⟨z', hz', hwM⟩ := mem_iUnion₂.1 hw
  have hzz : z₁ = z' := by
    by_contra hzz
    have h1 : ‖c w - c z'‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hwM.2
    have h2 : ‖R z₁ y - c z₁‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hyb
    have h3 := hεsep z₁ hz₁S z' hz' hzz
    rw [hwc] at h1
    have : ‖c z₁ - c z'‖ ≤ ‖R z₁ y - c z₁‖ + ‖R z₁ y - c z'‖ := by
      calc ‖c z₁ - c z'‖ = ‖(R z₁ y - c z') - (R z₁ y - c z₁)‖ := by congr 1; ring
        _ ≤ ‖R z₁ y - c z'‖ + ‖R z₁ y - c z₁‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith
  subst hzz
  have hwN : w ∈ interior N := by
    have := hwM.1.2
    simpa using this
  exact ⟨w, interior_subset hwN, hwπ⟩

end AnalyticLocal

end StableAdams.EtaleHomotopyType
