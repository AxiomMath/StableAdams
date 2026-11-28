module

public import StableAdams.Analysis.Complex.Polydisc.Osgood
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.Analysis.Complex.Germ.OfBoundedOffHypersurface
import StableAdams.Analysis.Complex.Polydisc.ConnectedComplement
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.RiemannExtension

@[expose] public section

/-!
# Extension, agreement and connectivity in generic linear coordinates

Let `Φ : ℂⁿ⁺¹ ≃ₗ ℂⁿ⁺¹` be such that `Φ⁻¹ Z` has finite axis slices (`exists_linear_coords`).
Transporting through `Φ`:

* `exists_analytic_extension_lin`: bounded functions holomorphic off `Z` extend analytically;
* `eqOn_of_eqOn_diff_lin`: continuous functions agreeing off `Z` agree;
* `nhdsWithin_diff_neBot_lin`: points are limits of points off `Z`;
* `isPreconnected_image_opoly_diff`: `Φ (polydisc) ∖ Z` is preconnected.
-/

noncomputable section

open Filter Topology Set Function

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

open SCV

variable {n : ℕ}

/-- The continuous version of a linear automorphism of `ℂⁿ`. -/
def toCLE (Φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  Φ.toContinuousLinearEquiv

/-- Slices in generic coordinates. -/
def LinSlices (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) (Z : Set (Fin (n + 1) → ℂ)) : Prop :=
  ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | Φ (update w j t) ∈ Z}.Finite

/-- **Analytic extension in generic coordinates.** -/
theorem exists_analytic_extension_lin (hSA : SeriesAnalytic)
    (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) {W Z : Set (Fin (n + 1) → ℂ)}
    (hW : IsOpen W) (hZ : IsClosed Z) (hsl : LinSlices Φ Z)
    {g : (Fin (n + 1) → ℂ) → ℂ} (hd : ∀ y ∈ W \ Z, DifferentiableAt ℂ g y)
    (hb : ∀ p ∈ W, ∃ V ∈ 𝓝 p, BddAbove ((norm ∘ g) '' (V \ Z))) :
    ∃ G : (Fin (n + 1) → ℂ) → ℂ, AnalyticOnNhd ℂ G W ∧ EqOn G g (W \ Z) := by
  set L := toCLE Φ
  have hL : ∀ y, L y = Φ y := fun _ => rfl
  set W' := L ⁻¹' W
  set Z' := L ⁻¹' Z
  have hW' : IsOpen W' := hW.preimage L.continuous
  have hZ' : IsClosed Z' := hZ.preimage L.continuous
  have hsl' : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z'}.Finite :=
    fun w j => hsl w j
  have hd' : ∀ y ∈ W' \ Z', DifferentiableAt ℂ (g ∘ L) y := fun y hy =>
    (hd (L y) hy).comp y L.differentiableAt
  have hb' : ∀ p ∈ W', ∃ V ∈ 𝓝 p, BddAbove ((norm ∘ (g ∘ L)) '' (V \ Z')) := by
    intro p hp
    obtain ⟨V, hV, C, hC⟩ := hb (L p) hp
    refine ⟨L ⁻¹' V, L.continuous.continuousAt.preimage_mem_nhds hV, C, ?_⟩
    rintro _ ⟨y, ⟨hyV, hyZ⟩, rfl⟩
    exact hC ⟨L y, ⟨hyV, hyZ⟩, rfl⟩
  obtain ⟨G', hG'a, hG'g⟩ := exists_analytic_extension hSA hW' hZ' hsl' hd' hb'
  refine ⟨G' ∘ L.symm, fun y hy => ?_, fun y hy => ?_⟩
  · have : L.symm y ∈ W' := by simpa [W'] using hy
    exact (hG'a _ this).comp_of_eq (L.symm.analyticAt y) rfl
  · have : L.symm y ∈ W' \ Z' := by simpa [W', Z'] using hy
    simpa using hG'g this

/-- **Points are limits of points off `Z`** (generic coordinates). -/
theorem nhdsWithin_diff_neBot_lin (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    {W Z : Set (Fin (n + 1) → ℂ)} (hW : IsOpen W) (hsl : LinSlices Φ Z) {z : Fin (n + 1) → ℂ}
    (hz : z ∈ W) : (𝓝[W \ Z] z).NeBot := by
  set L := toCLE Φ
  have h := nhdsWithin_diff_neBot (U := L ⁻¹' W) (Z := L ⁻¹' Z) (hW.preimage L.continuous)
    (fun w j => hsl w j) (z := L.symm z) (by simpa using hz)
  have hT : Tendsto L (𝓝[L ⁻¹' W \ L ⁻¹' Z] (L.symm z)) (𝓝[W \ Z] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy => hy⟩
    have := L.continuous.continuousAt (x := L.symm z)
    rw [ContinuousAt, L.apply_symm_apply] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact hT.neBot

/-- **Continuous functions agreeing off `Z` agree** (generic coordinates). -/
theorem eqOn_of_eqOn_diff_lin (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    {W Z : Set (Fin (n + 1) → ℂ)} (hW : IsOpen W) (hsl : LinSlices Φ Z)
    {G₁ G₂ : (Fin (n + 1) → ℂ) → ℂ} (h₁ : ContinuousOn G₁ W) (h₂ : ContinuousOn G₂ W)
    (h : EqOn G₁ G₂ (W \ Z)) : EqOn G₁ G₂ W := by
  intro z hz
  have := nhdsWithin_diff_neBot_lin Φ hW hsl hz
  have t1 : Tendsto G₁ (𝓝[W \ Z] z) (𝓝 (G₁ z)) :=
    ((h₁ z hz).continuousAt (hW.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto G₂ (𝓝[W \ Z] z) (𝓝 (G₂ z)) :=
    ((h₂ z hz).continuousAt (hW.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : G₁ =ᶠ[𝓝[W \ Z] z] G₂ := eventually_nhdsWithin_of_forall fun y hy => h hy
  exact tendsto_nhds_unique (t1.congr' hev) t2

/-- **Images of polydiscs minus `Z` are preconnected.** -/
theorem isPreconnected_image_opoly_diff (Φ : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ))
    {Z : Set (Fin (n + 1) → ℂ)} (hZ : IsClosed Z) (hsl : LinSlices Φ Z)
    (a : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i) :
    IsPreconnected (toCLE Φ '' opoly a r \ Z) := by
  set L := toCLE Φ
  have h := isPreconnected_opoly_diff a r hr (Z := L ⁻¹' Z) (hZ.preimage L.continuous)
    (fun w => hsl w 0)
  have himg : L '' (opoly a r \ L ⁻¹' Z) = L '' opoly a r \ Z := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxZ⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxZ⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxZ⟩; exact ⟨x, ⟨hx, hxZ⟩, rfl⟩
  rw [← himg]
  exact h.image _ L.continuous.continuousOn

end AnalyticLocal

end StableAdams.EtaleHomotopyType
