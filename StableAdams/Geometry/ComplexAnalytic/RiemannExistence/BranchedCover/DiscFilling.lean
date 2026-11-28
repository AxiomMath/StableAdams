module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.PuncturedDisc
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The filled branched model over the disc

`Dd = {z : ℂ // ‖z‖ < 1}`. For a type `K` and `m : K → ℕ` with `0 < m k`, the **filled model**
is `Σ k : K, Dd` with the map `fill (k, z) = z ^ m k` (`fillMap`).

* `continuous_fillMap`, and `isProperMap_fillMap`: for finite `K` the filled map is proper over
  the open disc;
* `puncIncl : (Σ k, D*) → Σ k, Dd`: the inclusion of the punctured sheets, an embedding
  (`isEmbedding_puncIncl`) onto the punctured part `puncSet = {p | p.2 ≠ 0}` (`range_puncIncl`),
  along which the filled map restricts to the power maps (`fillMap_puncIncl`);
* `DpAt c r`: the punctured disc `{z | 0 < ‖z - c‖ < r}`.
-/

noncomputable section

open Topology Set Filter

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The open unit disc. -/
abbrev Dd : Type := {z : ℂ // ‖z‖ < 1}

/-- The power maps of the disc. -/
def powDd (m : ℕ) (hm : 0 < m) (z : Dd) : Dd :=
  ⟨z.1 ^ m, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) z.2 hm.ne'⟩

lemma continuous_powDd (m : ℕ) (hm : 0 < m) : Continuous (powDd m hm) :=
  (continuous_subtype_val.pow m).subtype_mk _

section model

variable {K : Type} (m : K → ℕ) (hm : ∀ k, 0 < m k)

/-- **The filled branched map** `(k, z) ↦ z ^ m k`. -/
def fillMap (p : Σ _ : K, Dd) : Dd := powDd (m p.1) (hm p.1) p.2

lemma fillMap_val (p : Σ _ : K, Dd) : (fillMap m hm p).1 = p.2.1 ^ m p.1 := rfl

lemma continuous_fillMap : Continuous (fillMap m hm) :=
  continuous_sigma fun k => continuous_powDd (m k) (hm k)

include hm in
lemma isCompact_powDd_preimage (k : K) {C : Set Dd} (hC : IsCompact C) :
    IsCompact (powDd (m k) (hm k) ⁻¹' C) := by
  have hCv : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  let S : Set ℂ := (fun z : ℂ => z ^ m k) ⁻¹' (Subtype.val '' C)
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hCv.isClosed.preimage (continuous_pow _)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
    obtain ⟨c, _, hc⟩ := hz
    have hc' : c.1 = z ^ m k := hc
    rw [mem_closedBall_zero_iff]
    by_contra h
    push Not at h
    have : 1 ≤ ‖z‖ ^ m k := one_le_pow₀ h.le
    rw [← norm_pow, ← hc'] at this
    exact absurd c.2 (not_lt.2 this)
  have hSsub : S ⊆ range (Subtype.val : Dd → ℂ) := fun z hz => by
    obtain ⟨c, _, hc⟩ := hz
    have hc' : c.1 = z ^ m k := hc
    refine ⟨⟨z, ?_⟩, rfl⟩
    by_contra h
    push Not at h
    have : 1 ≤ ‖z‖ ^ m k := one_le_pow₀ h
    rw [← norm_pow, ← hc'] at this
    exact absurd c.2 (not_lt.2 this)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have : Subtype.val '' (powDd (m k) (hm k) ⁻¹' C) = S := by
    ext z
    constructor
    · rintro ⟨z', hz', rfl⟩
      exact ⟨_, hz', rfl⟩
    · intro hz
      obtain ⟨z', rfl⟩ := hSsub hz
      obtain ⟨c, hcC, hc⟩ := hz
      refine ⟨z', ?_, rfl⟩
      have : powDd (m k) (hm k) z' = c := Subtype.ext hc.symm
      rw [mem_preimage, this]
      exact hcC
  rw [this]
  exact hS

/-- **The filled map is proper over the open disc.** -/
theorem isProperMap_fillMap [Finite K] : IsProperMap (fillMap m hm) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_fillMap m hm, fun C hC => ?_⟩
  have : fillMap m hm ⁻¹' C = ⋃ k, Sigma.mk k '' (powDd (m k) (hm k) ⁻¹' C) := by
    ext ⟨k, z⟩
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h; exact ⟨k, z, h, rfl⟩
    · rintro ⟨k', z', h, he⟩
      cases he
      exact h
  rw [this]
  exact isCompact_iUnion fun k => (isCompact_powDd_preimage m hm k hC).image continuous_sigmaMk

/-! ### The punctured part -/

/-- The punctured part of the filled model. -/
abbrev puncSet : Set (Σ _ : K, Dd) := {p | p.2.1 ≠ 0}

/-- The inclusion `D* ⊆ D`. -/
def inclDp (z : Dp) : Dd := ⟨z.1, z.2.2⟩

lemma isEmbedding_inclDp : IsEmbedding inclDp :=
  IsEmbedding.of_comp ((continuous_subtype_val).subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal

/-- The inclusion of the punctured sheets. -/
def puncIncl : (Σ _ : K, Dp) → Σ _ : K, Dd := Sigma.map id fun _ => inclDp

lemma isEmbedding_puncIncl : IsEmbedding (puncIncl (K := K)) :=
  (isEmbedding_sigmaMap Function.injective_id).2 fun _ => isEmbedding_inclDp

lemma range_puncIncl : range (puncIncl (K := K)) = puncSet := by
  ext ⟨k, z⟩
  constructor
  · rintro ⟨⟨k', z'⟩, h⟩
    cases h
    change z'.1 ≠ 0
    intro h0
    have := z'.2.1
    rw [h0, norm_zero] at this
    exact lt_irrefl _ this
  · intro h
    exact ⟨⟨k, ⟨z.1, norm_pos_iff.2 h, z.2⟩⟩, rfl⟩

lemma fillMap_puncIncl (q : Σ _ : K, Dp) :
    (fillMap m hm (puncIncl q)).1 = (powD (hm q.1) q.2).1 := rfl

end model

/-! ### Translated and scaled discs -/

/-- The punctured disc `0 < ‖z - c‖ < r`. -/
abbrev DpAt (c : ℂ) (r : ℝ) : Type := {z : ℂ // 0 < ‖z - c‖ ∧ ‖z - c‖ < r}

end Artin

end StableAdams.EtaleHomotopyType
