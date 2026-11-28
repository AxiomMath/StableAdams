module

public import StableAdams.Analysis.Complex.RiemannSurface.RiemannSphere
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Topology.Covering.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Analysis.Complex.RiemannSurface.DiscChartsAroundFiniteSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compact models of finite coverings of `ℂ ∖ S`

For `S ⊆ ℂ` finite let `BS S = S ∪ {∞} ⊆ RS`; `ℂ ∖ S ≃ₜ RS ∖ BS S` (`complHomeo`).

**`exists_compact_model`**: a finite-fibre covering `p : E → ℂ ∖ S` is an open dense subset `ι : E ↪ X`
of a compact Hausdorff one-dimensional complex manifold `X` with a proper holomorphic `q : X → RS` with
finite fibres, `q ∘ ι = p`, `range ι = q⁻¹(RS ∖ BS S)`, and such that at every point of `E` the chart
of `X` is `chart0 ∘ q` (so `q` is a holomorphic coordinate there).
-/

noncomputable section

open Set Topology Filter OnePoint
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma chartAt_RS_coe (z : ℂ) : chartAt ℂ ((z : ℂ) : RS) = chart0 := by
  show (haveI := Classical.propDecidable ((z : RS) = (OnePoint.infty : RS))
    if (z : RS) = (OnePoint.infty : RS) then chartI else chart0) = chart0
  simp only [coe_ne_infty, ite_false]

/-- The branch set `S ∪ {∞}` in the Riemann sphere. -/
def BS (S : Finset ℂ) : Set RS := ((↑) : ℂ → RS) '' (↑S : Set ℂ) ∪ {(OnePoint.infty : RS)}

lemma finite_BS (S : Finset ℂ) : (BS S).Finite :=
  (S.finite_toSet.image _).union (finite_singleton _)

lemma mem_BS_compl {S : Finset ℂ} {y : RS} : y ∈ (BS S)ᶜ ↔ ∃ z : ℂ, z ∉ S ∧ y = z := by
  constructor
  · intro hy
    induction y using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hy
    | coe z => exact ⟨z, fun hz => hy (Or.inl ⟨z, hz, rfl⟩), rfl⟩
  · rintro ⟨z, hz, rfl⟩ (⟨w, hw, hwz⟩ | h)
    · exact hz (coe_injective hwz ▸ hw)
    · exact coe_ne_infty z h

/-- `ℂ ∖ S ≃ₜ RS ∖ (S ∪ {∞})`. -/
def complHomeo (S : Finset ℂ) : ((↑S : Set ℂ)ᶜ : Set ℂ) ≃ₜ ((BS S)ᶜ : Set RS) := by
  let e₁ : ((↑S : Set ℂ)ᶜ : Set ℂ) → RS := fun z => ((z.1 : ℂ) : RS)
  have he₁ : IsEmbedding e₁ := isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range e₁ = (BS S)ᶜ := by
    ext y
    rw [mem_BS_compl]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  exact he₁.toHomeomorph.trans (Homeomorph.setCongr hr)

@[simp] lemma complHomeo_apply (S : Finset ℂ) (z : ((↑S : Set ℂ)ᶜ : Set ℂ)) :
    ((complHomeo S z : RS)) = ((z.1 : ℂ) : RS) := rfl

/-- **Compact models of finite coverings of `ℂ ∖ S`.** -/
theorem exists_compact_model (S : Finset ℂ) {E : Type} [TopologicalSpace E]
    {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)} (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X), T2Space X ∧ CompactSpace X ∧
      IsManifold 𝓘(ℂ) ω X ∧ ∃ (q : X → RS) (ι : E → X), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q ∧
        IsProperMap q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧ IsOpenEmbedding ι ∧ Dense (range ι) ∧
        range ι = q ⁻¹' (BS S)ᶜ ∧ (∀ e, q (ι e) = (((p e : ℂ)) : RS)) ∧
        ∀ e y, y ∈ (chartAt ℂ (ι e)).source → q y ∈ range ((↑) : ℂ → RS) ∧
          chartAt ℂ (ι e) y = chart0 (q y) := by
  let f : E → ((BS S)ᶜ : Set RS) := complHomeo S ∘ p
  have hf : IsCoveringMap f := hp.homeomorph_comp (complHomeo S)
  have hffin : ∀ y, (f ⁻¹' {y}).Finite := fun y => by
    have : f ⁻¹' {y} = p ⁻¹' {(complHomeo S).symm y} := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, f, Function.comp_apply]
      constructor
      · rintro rfl; simp
      · rintro h; rw [h]; simp
    rw [this]; exact hfin _
  obtain ⟨C, hH⟩ := exists_holoDiscCharts (BS S) (finite_BS S)
  haveI : Fact (IsClosed (BS S)) := ⟨(finite_BS S).isClosed⟩
  have hprop := isProperMap_qG C hf hffin (finite_BS S).isClosed
  have hcpt : CompactSpace (GX C hf hffin) := by
    refine ⟨?_⟩
    have := hprop.isCompact_preimage (isCompact_univ (X := RS))
    rwa [preimage_univ] at this
  refine ⟨GX C hf hffin, topGX C hf hffin, chartedSpaceGX C hf hffin, t2Space_GX C hf hffin, hcpt,
    isManifold_GX C hH hf hffin, qG C hf hffin, ιG C hf hffin, mdifferentiable_qG C hH hf hffin, hprop,
    finite_qG_fibre C hf hffin, isOpenEmbedding_ιG C hf hffin, dense_range_ιG C hf hffin,
    range_ιG C hf hffin, fun e => rfl, fun e y hy => ?_⟩
  have hy' : y ∈ (chartA C hf hffin e).source := hy
  have hch : chartAt ℂ ((f e : RS)) = chart0 := by
    change chartAt ℂ ((((p e : ℂ)) : RS)) = chart0
    exact chartAt_RS_coe _
  refine ⟨?_, ?_⟩
  · have := qG_mem_of_chartA C hf hffin e hy'
    rw [hch, chart0_source] at this
    exact this
  · change chartA C hf hffin e y = _
    rw [chartA_apply_qG C hf hffin e hy', hch]

end Artin

end StableAdams.EtaleHomotopyType
