module

public import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.CechH1
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The sheaf of holomorphic functions on a one-dimensional complex manifold

Let `X` be a one-dimensional complex manifold (`ChartedSpace ℂ X`, `IsManifold 𝓘(ℂ) 1 X`).

* `holoSheafM X`: the local subsheaf `P W f := MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W`.
* `mdiffOn_iff_chart`: for `e` in the maximal atlas and `s ⊆ e.source`, `f` is holomorphic on `s`
  iff `f ∘ e.symm` is holomorphic on `e '' s`.
* **`h1Zero_chart_disc`**: if `e` maps an open `Ω ⊆ e.source` onto a disc `ball 0 R`, then the
  holomorphic `H¹` of `Ω` vanishes for every finite open cover of `Ω` (`cech_disc` pulled back through
  the chart).
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The sheaf of holomorphic functions** on a one-dimensional complex manifold. -/
def holoSheafM : LocalSubsheaf X where
  P W f := MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W
  mono hf hW := hf.mono hW
  congr hf h := hf.congr fun x hx => (h x hx).symm
  zero _ := mdifferentiableOn_const
  add hf hg := hf.add hg
  neg hf := hf.neg
  glue {κ W f} hWo hf := fun x hx => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact ((hf a x ha).mdifferentiableAt ((hWo a).mem_nhds ha)).mdifferentiableWithinAt

variable {X} [IsManifold 𝓘(ℂ) 1 X]

lemma mdiffOn_iff_chart {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {s : Set X} (hs : s ⊆ e.source) {f : X → ℂ} :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f s ↔ DifferentiableOn ℂ (f ∘ e.symm) (e '' s) := by
  have href : (OpenPartialHomeomorph.refl ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (0 : ℂ)
    rwa [chartAt_self_eq] at this
  rw [mdifferentiableOn_iff_of_mem_maximalAtlas' he href hs (mapsTo_univ _ _)]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  rfl

/-- **Holomorphic `H¹` of a chart disc vanishes for finite open covers.** -/
theorem h1Zero_chart_disc {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {Ω : Set X} (hΩ : Ω ⊆ e.source) {R : ℝ}
    (hR : 0 < R) (himg : e '' Ω = Metric.ball (0 : ℂ) R) {ι : Type} [Fintype ι] (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Ω) : (holoSheafM X).H1Zero U := by
  intro c hc
  have hUΩ : ∀ i, U i ⊆ Ω := fun i => hcov ▸ subset_iUnion U i
  have hUs : ∀ i, U i ⊆ e.source := fun i => (hUΩ i).trans hΩ
  let U' : ι → Set ℂ := fun i => e '' U i
  have hU'o : ∀ i, IsOpen (U' i) := fun i => e.isOpen_image_of_subset_source (hUo i) (hUs i)
  have hU'cov : ⋃ i, U' i = Metric.ball (0 : ℂ) R := by
    rw [← himg, ← hcov, image_iUnion]
  have hinter : ∀ i j, e '' (U i ∩ U j) = U' i ∩ U' j := fun i j =>
    e.injOn.image_inter (hUs i) (hUs j)
  let c' : ι → ι → ℂ → ℂ := fun i j => c i j ∘ e.symm
  have hc'P : ∀ i j, DifferentiableOn ℂ (c' i j) (U' i ∩ U' j) := fun i j => by
    rw [← hinter]
    exact (mdiffOn_iff_chart he (inter_subset_left.trans (hUs i))).1 (hc.1 i j)
  have hc'co : ∀ i j k, ∀ w ∈ U' i ∩ U' j ∩ U' k, c' i k w = c' i j w + c' j k w := by
    rintro i j k w ⟨⟨⟨x, hxi, rfl⟩, ⟨y, hyj, hyx⟩⟩, ⟨z, hzk, hzx⟩⟩
    have hy : y = x := e.injOn (hUs j hyj) (hUs i hxi) hyx
    have hz : z = x := e.injOn (hUs k hzk) (hUs i hxi) hzx
    subst hy; subst hz
    simp only [c', Function.comp_apply, e.left_inv (hUs i hxi)]
    exact hc.2 i j k _ ⟨⟨hxi, hyj⟩, hzk⟩
  obtain ⟨G', hG'd, hG'⟩ := h1Zero_disc hR U' hU'o hU'cov c' ⟨hc'P, hc'co⟩
  refine ⟨fun i => G' i ∘ e, fun i => ?_, fun i j x hx => ?_⟩
  · change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G' i ∘ e) (U i)
    rw [mdiffOn_iff_chart he (hUs i)]
    refine (hG'd i).congr fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := hw
    simp only [Function.comp_apply, e.left_inv (hUs i hx)]
  · have := hG' i j (e x) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    simp only [c', Function.comp_apply, e.left_inv (hUs i hx.1)] at this
    exact this

end Artin

end StableAdams.EtaleHomotopyType
