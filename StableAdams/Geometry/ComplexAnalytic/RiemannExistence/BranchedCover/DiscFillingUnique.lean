module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.DiscFilling
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The punctured part of the filled model is open and dense

`cenD` is the centre of the open unit disc `Dd`, `subDp ε` is the punctured sub-disc of radius
`ε`, and `cenFib` is the fibre `q⁻¹ {cenD}` of a map `q : X → Dd` over the centre. The punctured
part `puncSet` of the filled model `Σ k, Dd` is open (`isOpen_puncSet`) and dense
(`dense_puncSet`), and `puncIncl : (Σ k, D*) → Σ k, Dd` is an open embedding
(`isOpenEmbedding_puncIncl`).
-/

noncomputable section

open Topology Set Filter

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The centre of the disc. -/
def cenD : Dd := ⟨0, by simp⟩

/-- The punctured sub-disc of radius `ε`. -/
abbrev subDp (ε : ℝ) : Set Dp := {z | ‖z.1‖ < ε}

section unique

variable {K : Type} (m : K → ℕ) (hm : ∀ k, 0 < m k)
  {X : Type} [TopologicalSpace X] (q : X → Dd) (hq : IsProperMap q)
  (j : (Σ _ : K, Dp) → X) (hj : IsOpenEmbedding j)
  (hqj : ∀ p, q (j p) = inclDp (powD (hm p.1) p.2))

/-- The centre fibre. -/
abbrev cenFib : Set X := q ⁻¹' {cenD}

end unique

lemma isOpen_puncSet {K : Type} : IsOpen (puncSet : Set (Σ _ : K, Dd)) :=
  isOpen_sigma_iff.2 fun _ => isOpen_ne.preimage continuous_subtype_val

lemma isOpenEmbedding_puncIncl {K : Type} : IsOpenEmbedding (puncIncl (K := K)) :=
  ⟨isEmbedding_puncIncl, by rw [range_puncIncl]; exact isOpen_puncSet⟩

lemma dense_puncSet {K : Type} : Dense (puncSet : Set (Σ _ : K, Dd)) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨k, z⟩, hz⟩
  by_cases h0 : z.1 = 0
  · have hU' : IsOpen (Sigma.mk k ⁻¹' U) := hU.preimage continuous_sigmaMk
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU' z hz
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    let w : Dd := ⟨r, by rw [hnr]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    refine ⟨⟨k, w⟩, hball ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, h0]
      change dist (r : ℂ) 0 < δ
      rw [dist_zero_right, hnr]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    · change (r : ℂ) ≠ 0
      exact_mod_cast hr.ne'
  · exact ⟨⟨k, z⟩, hz, h0⟩

end Artin

end StableAdams.EtaleHomotopyType
